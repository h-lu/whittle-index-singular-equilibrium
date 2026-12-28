/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianLift

/-! # All-order estimates for smooth lifted Gaussian expectations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos exp_le_exp)
open scoped ContDiff
namespace Gaussian
variable {d : ℕ} {f g : V d → ℝ}

def shifted (L : V d →L[ℝ] V d) (f : V d → ℝ) (u : V d) :=
  ∫ z, f (L u + z) ∂stdGaussian (V d)

theorem shifted_eq (hf : Continuous f) (L : V d →L[ℝ] V d) :
    shifted L f = fun u => prefactor L u * transform (stdGaussian (V d)) L f u := by
  funext u
  rw [shifted,← shift_integral (L u) hf,transform,← integral_const_mul]
  simp only [weight_factor,smul_eq_mul,mul_assoc]

theorem Test.shifted_smooth (hf : Test (stdGaussian (V d)) f) (L : V d →L[ℝ] V d) :
    ContDiff ℝ ∞ (shifted L f) := by
  rw [shifted_eq hf.cont]
  exact (prefactor_smooth L).mul (hf.transform_smooth L)

theorem Test.shifted_sub (hf : Test (stdGaussian (V d)) f)
    (hg : Test (stdGaussian (V d)) g) (L : V d →L[ℝ] V d) :
    shifted L (f-g) = shifted L f - shifted L g := by
  rw [shifted_eq (hf.sub hg).cont,shifted_eq hf.cont,shifted_eq hg.cont]
  funext u
  simp only [transform,Pi.sub_apply,smul_sub]
  rw [integral_sub (hf.tilt_int L u) (hg.tilt_int L u),mul_sub]

def shiftConstant (L : V d →L[ℝ] V d) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1),
    (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (prefactor L) 0‖ * ‖L‖^(n-i)

theorem shiftConstant_nonneg (L : V d →L[ℝ] V d) (n : ℕ) :
    0 ≤ shiftConstant L n := by
  unfold shiftConstant
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem Test.shifted_bound (hf : Test (stdGaussian (V d)) f)
    (L : V d →L[ℝ] V d) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (shifted L f) 0‖ ≤
      shiftConstant L n * ∫ z, exp (n*‖z‖) * ‖f z‖ ∂stdGaussian (V d) := by
  rw [shifted_eq hf.cont,shiftConstant,Finset.sum_mul]
  refine (norm_iteratedFDeriv_mul_le (prefactor_smooth L) (hf.transform_smooth L) 0
    (n := n) (by simp)).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [mul_assoc _ (‖L‖^(n-i))]
  refine mul_le_mul_of_nonneg_left ((hf.transform_bound L (n-i)).trans ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left (integral_mono (hf.tilt _) (hf.tilt _) ?_) (by positivity)
  intro z
  dsimp only
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le _ _)) (norm_nonneg _))) (norm_nonneg _)

theorem Test.deriv_diff (hf : Test (stdGaussian (V d)) f)
    (hg : Test (stdGaussian (V d)) g) (L : V d →L[ℝ] V d) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (shifted L f) 0 - iteratedFDeriv ℝ n (shifted L g) 0‖ ≤
      shiftConstant L n * ∫ z, exp (n*‖z‖) * ‖f z-g z‖ ∂stdGaussian (V d) := by
  have h := (hf.sub hg).shifted_bound L n
  rw [hf.shifted_sub hg,iteratedFDeriv_sub ((hf.shifted_smooth L).of_le (by simp))
    ((hg.shifted_smooth L).of_le (by simp)),Pi.sub_apply] at h
  exact h

end Gaussian
end Whittle
