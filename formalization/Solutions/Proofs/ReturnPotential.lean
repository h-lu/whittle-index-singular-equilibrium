/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ReturnContraction
public import Solutions.Proofs.Gauge

/-! # A Lipschitz potential that pays for tracking in every period -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {x : V d} {G : V d → ℝ} {L : ℝ}

structure Track (C : Cut d) (D : Arm d) (G : V d → ℝ) (L : ℝ) : Prop where
  one : 1 ≤ L
  zero : G 0 = 0
  lip : ∀ x y, |G x - G y| ≤ L*‖x-y‖
  lower : ∀ x ∈ tangent d, ‖x‖ ≤ G x
  changes : ∀ x ∈ tangent d, ‖C.returnChanges x‖ ≤ L*‖x‖
  step : ∀ x ∈ tangent d, G (C.returnDrift D x) + ‖x‖ ≤ G x

theorem Singular.potential (h : C.Singular D) (hS : D.Standard) :
    ∃ G L, C.Track D G L := by
  obtain ⟨k,hk,η,hη,hh⟩ := h.tau_contract hS
  obtain ⟨K,hK,ht⟩ := h.tau_bound hS
  obtain ⟨L,hL,hl⟩ := h.return_lip hS
  let S := fun x => ∑ i ∈ range k, C.tau ((C.returnDrift D)^[i] x)
  let G := fun x => (2/η)*S x
  have hn (x) (hx : x ∈ tangent d) : 0 ≤ G x :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => h.tau_nonneg hS (h.return_iter_mem hS.1 hx i))
  have hstep (x) (hx : x ∈ tangent d) : G (C.returnDrift D x) + ‖x‖ ≤ G x := by
    have he : S (C.returnDrift D x) + C.tau x = S x + C.tau ((C.returnDrift D)^[k] x) := by
      have he := sum_range_succ' (fun i => C.tau ((C.returnDrift D)^[i] x)) k
      rw [sum_range_succ] at he
      exact he.symm
    have hb : S (C.returnDrift D x) + η*C.tau x ≤ S x := by linarith [hh x hx]
    have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2/η by positivity)
    rw [mul_add,← mul_assoc,div_mul_cancel₀ _ hη.ne'] at hc
    exact (add_le_add_right (h.norm_tau hS hx) _).trans hc
  let A := ∑ i ∈ range k, K*L^i
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨G,1+K+2/η*A,by linarith [show 0 ≤ 2/η*A by positivity],?_,?_,?_,?_,hstep⟩
  · simp [G,S,Function.iterate_fixed (C.return_zero D)]
  · intro x y
    have hb (i : ℕ) :
        ‖(C.returnDrift D)^[i] x - (C.returnDrift D)^[i] y‖ ≤ L^i*‖x-y‖ := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
        exact (hl _ _).trans (mul_le_mul_of_nonneg_left ih hL.le)
    have hs : |S x-S y| ≤ A*‖x-y‖ := by
      unfold S A
      rw [← sum_sub_distrib,sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [mul_assoc]
      exact (ht _ _).trans (mul_le_mul_of_nonneg_left (hb i) hK.le)
    unfold G
    rw [← mul_sub,abs_mul,abs_of_pos (show 0 < 2/η by positivity)]
    exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans
      (by rw [← mul_assoc]; gcongr; linarith)
  · intro x hx
    exact (le_add_of_nonneg_left (hn _ (h.return_mem hS.1 hx))).trans (hstep x hx)
  · intro x hx
    have he := (le_abs_self _).trans (ht x 0)
    rw [tau_zero,sub_zero,sub_zero] at he
    exact (h.return_bound hS hx).trans (he.trans (mul_le_mul_of_nonneg_right
      (by linarith [show 0 ≤ 2/η*A by positivity]) (norm_nonneg _)))

theorem Track.pos (H : C.Track D G L) : 0 < L := zero_lt_one.trans_le H.one

theorem Track.upper (H : C.Track D G L) (x : V d) : G x ≤ L*‖x‖ := by
  simpa only [H.zero,sub_zero] using (le_abs_self _).trans (H.lip x 0)

theorem Track.shrink (H : C.Track D G L) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x ∈ tangent d, G (C.returnDrift D x) ≤ r*G x := by
  have hL := H.pos
  refine ⟨1-1/L,sub_nonneg.mpr ((div_le_one hL).mpr H.one),
    sub_lt_self _ (by positivity),?_⟩
  intro x hx
  have ht : 1/L*G x ≤ ‖x‖ := by
    rw [one_div,inv_mul_le_iff₀ hL]
    exact H.upper x
  linarith [H.step x hx]

theorem Track.decay (H : C.Track D G L) (h : C.Singular D) (hD : D.Stochastic) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x ∈ tangent d, ∀ n : ℕ,
      ‖(C.returnDrift D)^[n] x‖ ≤ r^n*(L*‖x‖) := by
  obtain ⟨r,hr,hr',he⟩ := H.shrink
  refine ⟨r,hr,hr',fun x hx n => (H.lower _ (h.return_iter_mem hD hx n)).trans ?_⟩
  induction n with
  | zero => simpa using H.upper x
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (he _ (h.return_iter_mem hD hx n)).trans (mul_le_mul_of_nonneg_left ih hr)

end Cut
end Whittle
