/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TiltKernel

/-! # Smoothness of projected Gaussian convolution for continuous tests of polynomial growth -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Gaussian
open Real (exp exp_pos exp_le_exp)
open scoped ContDiff
variable {d k : ℕ} {C : Cut d} {D : Arm d} {g : V d → ℝ}
    {A : ℝ} {L : V d →L[ℝ] V d}

theorem norm_affine_bound (T : V d →L[ℝ] V d) (x z : V d) :
    1 + ‖x + T z‖ ≤ (1+‖x‖)*(1+‖T‖)*(1+‖z‖) := by
  have ha := (norm_add_le x (T z)).trans (add_le_add le_rfl (T.le_opNorm z))
  linarith only [ha,norm_nonneg z,norm_nonneg T,
    mul_nonneg (norm_nonneg x) (norm_nonneg T),mul_nonneg (norm_nonneg x) (norm_nonneg z),
    mul_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg T)) (norm_nonneg z)]

theorem poly_exp (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : (1+x)^k ≤ exp (k*x) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp x)) _

namespace Cut
def probe (C : Cut d) (D : Arm d) (g : V d → ℝ) (m z : V d) :=
  g (C.proj D (m+C.sample D z))

structure SmoothInput (C : Cut d) (D : Arm d) (g : V d → ℝ) (A : ℝ) (k : ℕ) : Prop where
  nonneg : 0 ≤ A
  cont : Continuous (fun x => g (C.proj D x))
  bound : ∀ x, |g (C.proj D x)| ≤ A*(1+‖x‖)^k

namespace SmoothInput
variable (H : C.SmoothInput D g A k)
include H

theorem probe_bound (m z : V d) :
    ‖C.probe D g m z‖ ≤ A*(1+‖m‖)^k*(1+‖C.sample D‖)^k * exp (k*‖z‖) := by
  rw [Real.norm_eq_abs]
  refine (H.bound _).trans ?_
  rw [mul_assoc (A * _),mul_assoc A,← mul_assoc ((1+‖m‖)^k),
    ← mul_pow]
  refine mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) (norm_affine_bound (C.sample D) m z) k).trans ?_) H.nonneg
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (poly_exp _ (norm_nonneg _) k) (by positivity)

theorem probe_test (m : V d) : Test (stdGaussian (V d)) (C.probe D g m) :=
  Test.of_growth (H.cont.comp (continuous_const.add (C.sample D).continuous)) (H.probe_bound m)

theorem integral (m : V d) :
    C.projectedSmooth D g m = ∫ z, C.probe D g m z ∂stdGaussian (V d) := by
  rw [projected_formula,← C.sample_law D]
  exact integral_map (C.sample D).continuous.aemeasurable
    (H.cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable

theorem translate (hL : C.Lifts D L) (m : V d) :
    (fun u => C.projectedSmooth D g (m+u)) = shifted L (C.probe D g m) := by
  funext u
  rw [H.integral,shifted]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [probe,map_add,hL u,add_assoc]

theorem smooth (hL : C.Lifts D L) : ContDiff ℝ ∞ (C.projectedSmooth D g) := by
  have ht := (H.probe_test 0).shifted_smooth L
  rw [← H.translate hL] at ht
  simpa only [zero_add] using ht

theorem deriv (hL : C.Lifts D L) (n : ℕ) (m : V d) :
    iteratedFDeriv ℝ n (C.projectedSmooth D g) m =
      iteratedFDeriv ℝ n (shifted L (C.probe D g m)) 0 := by
  rw [← H.translate hL,iteratedFDeriv_comp_add_left,add_zero]

end SmoothInput

theorem Candidate.smooth_input {ν β K J : ℝ} (H : C.Candidate D ν β K J g) :
    C.SmoothInput D g K 1 := by
  refine ⟨H.normal.lip.pos,H.normal.lip.cont.comp (C.proj D).continuous,fun x => ?_⟩
  rw [pow_one]
  exact (H.normal.absolute _).trans (mul_le_mul_of_nonneg_left
    ((C.norm_proj D x).trans (le_add_of_nonneg_left zero_le_one)) H.normal.lip.pos)

end Cut
end Whittle
