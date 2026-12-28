/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.IntegerRounding
public import Solutions.Proofs.TableRealization

/-! # Forced return trajectories and deterministic contraction at the next decision -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {σ : Selector d}
  {r q R L : ℝ} {h k : ℕ} {π : Policy d b} {T : Table d}

namespace Cut

theorem Singular.strong_return (H : C.Singular D) (hS : D.Standard) (hq : 0 < q) :
    ∃ h, C.ReturnBlock D h ∧ ∀ x ∈ tangent d, ‖(C.returnDrift D)^[h] x‖ ≤ q*‖x‖ := by
  obtain ⟨G,L,P⟩ := H.potential hS
  obtain ⟨v,_,hv,he⟩ := P.decay H hS.1
  have hL := P.pos
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < min q (1/2)/L by positivity) hv
  rw [lt_div_iff₀ hL,lt_min_iff] at hn
  have hp : 0 < n := Nat.pos_of_ne_zero fun h => by
    rw [h,pow_zero,one_mul] at hn
    linarith [P.one]
  refine ⟨n,⟨hp,n,hp,dvd_refl _,?_⟩,?_⟩
  · intro x hx
    simp only [natReal,Nat.cast_ofNat]
    linarith only [he x hx n,mul_le_mul_of_nonneg_right hn.2.le (norm_nonneg x)]
  · intro x hx
    linarith only [he x hx n,mul_le_mul_of_nonneg_right hn.1.le (norm_nonneg x)]

theorem Singular.return_iter_lip (H : C.Singular D) (hS : D.Standard) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x y, ‖(C.returnDrift D)^[n] x - (C.returnDrift D)^[n] y‖ ≤ A*‖x-y‖ := by
  obtain ⟨K,hK,hk⟩ := H.return_lip hS
  refine ⟨K^n,by positivity,?_⟩
  intro x y
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (hk _ _).trans (mul_le_mul_of_nonneg_left ih hK.le)

def FarPath (C : Cut d) (b : Budget) (π : Policy d b) :
    ℕ → Past d b → Pop d b → Prop
  | 0, _, _ => True
  | n+1, hist, x => ∀ a ∈ (π hist x).support,
      FarRound C b (counts x) (activeCounts x a) ∧
      ∀ y, FarPath C b π n ((x,a)::hist) y

namespace Implements
variable (H : C.Implements b σ r h π)
include H

theorem near_round {hist : Past d b} {x : Pop d b} (hn : C.timer r h hist = 0)
    (hx : ‖C.X b (counts x)‖ ≤ r/b.t) {a : Move b} (ha : a ∈ (π hist x).support) :
    NearRound C b (counts x) (activeCounts x a) (σ (C.X b (counts x))) := by
  obtain ⟨_,H⟩ := H
  obtain ⟨_,hf,he⟩ := H hist x a ha
  dsimp only at he
  rw [ite_eq_left ⟨hn,hx⟩] at he
  exact ⟨hf,he⟩

theorem forced {hist : Past d b} {x : Pop d b} (hn : ¬near C b r (C.timer r h hist) (counts x))
    {a : Move b} (ha : a ∈ (π hist x).support) :
    FarRound C b (counts x) (activeCounts x a) := by
  obtain ⟨_,H⟩ := H
  obtain ⟨_,hf,he⟩ := H hist x a ha
  dsimp only at he
  unfold near at hn
  rw [ite_eq_right hn] at he
  exact ⟨hf,he⟩

theorem countdown (n : ℕ) (hist : Past d b) (x : Pop d b) (hn : C.timer r h hist = n) :
    C.FarPath b π n hist x := by
  induction n generalizing hist x with
  | zero => trivial
  | succ n ih =>
    intro a ha
    refine ⟨H.forced (fun hp => Nat.succ_ne_zero n (hn.symm.trans hp.1)) ha,?_⟩
    intro y
    exact ih _ _ (by simp [timer,hn])

theorem far_path (hh : 0 < h) (x : Pop d b) (hx : r/b.t < ‖C.X b (counts x)‖) :
    C.FarPath b π h [] x := by
  cases h with
  | zero => omega
  | succ n =>
    intro a ha
    exact ⟨H.forced (fun hp => hx.not_ge hp.2) ha,fun y =>
      H.countdown n _ y (by simp [timer,hx])⟩

end Implements
end Cut
end Whittle
