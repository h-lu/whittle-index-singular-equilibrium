/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.EpochNoise

/-! # Finite-horizon exponential error for every forced return trajectory -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
open Real (exp exp_pos)
namespace Epoch
variable {d : ℕ} {C : Cut d} {D : Arm d} {R c M L : ℝ}

def FarBound (C : Cut d) (D : Arm d) (R : ℝ) (n : ℕ) (c M : ℝ) :=
  ∀ b : Budget, window C.q R b → ∀ (π : Policy d b) hist x, C.FarPath b π n hist x →
    D.run π (fun _ y => exp (c*‖C.X b (counts y) -
      (C.returnDrift D)^[n] (C.X b (counts x))‖^2)) n hist x ≤ M

theorem far_bound (h : C.Singular D) (hS : D.Standard) (hR : 0 < R) (n : ℕ) :
    ∃ c M, 0 < c ∧ 0 < M ∧ FarBound C D R n c M := by
  obtain ⟨K,hK,hb⟩ := linear_bound (C.B D)
  let A := K*d*(R+1)
  have hA : 0 ≤ A := by unfold A; positivity
  induction n with
  | zero =>
    refine ⟨1,1,one_pos,one_pos,?_⟩
    intro b _ π hist x _
    simp [Arm.run]
  | succ n ih =>
    obtain ⟨c,M,hc,hM,ih⟩ := ih
    obtain ⟨P,hP,hp⟩ := h.return_iter_lip hS n
    let L := 1+P+P*A
    have hL : 0 < L := by unfold L; positivity
    have hd := hS.1.1
    have hB := bound_pos hd
    refine ⟨scale c d L,exp 1 + M + bound d,scale_pos hc hd hL,by positivity,?_⟩
    intro b hw π hist x hf
    rw [Arm.run]
    apply pmf_le
    intro a ha
    obtain ⟨hr,hn⟩ := hf a ha
    apply shock_estimate h hS.1
    intro y
    let F := C.returnDrift D
    let Y := F^[n] (C.X b (counts y))
    let X := F^[n+1] (C.X b (counts x))
    let v := shock C D x a y
    have hv : 0 ≤ v := norm_nonneg _
    have he : ‖Y-X‖ ≤ P*(v+A) := by
      unfold X Y
      rw [Function.iterate_succ_apply]
      exact (hp _ _).trans (mul_le_mul_of_nonneg_left (far_step h hS hw hr hb hK y) hP.le)
    have ht (z : V d) : ‖z-X‖ ≤ L*(1+‖z-Y‖+v) := by
      have hl : 1 ≤ L := by unfold L; nlinarith
      have hq : P ≤ L := by unfold L; nlinarith
      have hs : P*A ≤ L := by unfold L; linarith
      linarith only [norm_sub_le_norm_sub_add_norm_sub z Y X,he,hs,
        le_mul_of_one_le_left (norm_nonneg (z-Y)) hl,mul_le_mul_of_nonneg_right hq hv]
    have hh (past : Past d b) (z : Pop d b) :
        exp (scale c d L*‖C.X b (counts z)-X‖^2) ≤
          exp 1 + exp (c*‖C.X b (counts z)-Y‖^2) + exp (rate d*v^2) := by
      simpa only [radial,max_eq_left (norm_nonneg _)] using split hc hd hL (ht (C.X b (counts z)))
    refine (Arm.run_mono hS.1 π hh n ((x,a)::hist) y).trans ?_
    rw [D.run_add,D.run_add,Arm.run_const hS.1,Arm.run_const hS.1]
    exact add_le_add_left (add_le_add_right (ih b hw π _ _ (hn y)) _) _

theorem run_compare {b : Budget} (hD : D.Stochastic)
    (π : Policy d b) (n : ℕ) (hist : Past d b) (x : Pop d b) (f g : Pop d b → ℝ)
    (hc : 0 < c) (hL : 0 < L) (he : ∀ y, f y ≤ L*(1+g y+0))
    (hi : D.run π (fun _ y => exp (c*(g y)^2)) n hist x ≤ M) :
    D.run π (fun _ y => radial (scale c d L) (f y)) n hist x ≤ exp 1 + M + 1 := by
  have hh (_ : Past d b) (y : Pop d b) :
      radial (scale c d L) (f y) ≤ exp 1 + exp (c*(g y)^2) + 1 := by
    simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,Real.exp_zero]
      using split hc hD.1 hL (he y)
  refine (Arm.run_mono hD π hh n hist x).trans ?_
  rw [D.run_add,D.run_add,Arm.run_const hD,Arm.run_const hD]
  exact add_le_add_left (add_le_add_right hi _) _

end Epoch
end Whittle
