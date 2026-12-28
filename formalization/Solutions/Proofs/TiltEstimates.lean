/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SmoothInput

/-! # Derivative estimates and stability of the shifted Gaussian integral -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos)
namespace Gaussian
variable {d n : ℕ} {f g : V d → ℝ} {F : ℕ → V d → ℝ} {A k : ℝ}

def derivConstant (L : V d →L[ℝ] V d) (n : ℕ) (k : ℝ) :=
  shiftConstant L n * ∫ z, exp ((n+k)*‖z‖) ∂stdGaussian (V d)

theorem derivConstant_nonneg (L : V d →L[ℝ] V d) (n : ℕ) (k : ℝ) :
    0 ≤ derivConstant L n k := mul_nonneg (shiftConstant_nonneg _ _)
      (integral_nonneg fun _ => (exp_pos _).le)

theorem Test.derivative_pair (hf : Test (stdGaussian (V d)) f)
    (hg : Test (stdGaussian (V d)) g) (L : V d →L[ℝ] V d) (n : ℕ)
    (hb : ∀ z, ‖f z-g z‖ ≤ A*exp (k*‖z‖)) :
    ‖iteratedFDeriv ℝ n (shifted L f) 0 - iteratedFDeriv ℝ n (shifted L g) 0‖ ≤
      derivConstant L n k * A := by
  refine (hf.deriv_diff hg L n).trans ?_
  rw [derivConstant,mul_assoc,← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ (shiftConstant_nonneg _ _)
  refine integral_mono ((hf.sub hg).tilt _) ((exp_norm _ _).mul_const _) (fun z => ?_)
  refine (mul_le_mul_of_nonneg_left (hb z) (exp_pos _).le).trans_eq ?_
  rw [add_mul,Real.exp_add]
  ring

theorem Test.derivative (hf : Test (stdGaussian (V d)) f) (L : V d →L[ℝ] V d) (n : ℕ)
    (c : ℝ) (hc : n ≠ 0 ∨ c = 0) (hb : ∀ z, ‖f z-c‖ ≤ A*exp (k*‖z‖)) :
    ‖iteratedFDeriv ℝ n (shifted L f) 0‖ ≤ derivConstant L n k * A := by
  have ht := hf.derivative_pair (Test.const c) L n hb
  have he : shifted L (fun _ => c) = fun _ => c := by ext; simp [shifted]
  rw [he] at ht
  rcases eq_or_ne n 0 with h|h
  · subst n
    simp [hc.resolve_left (not_not.mpr rfl)] at ht
    simpa using ht
  rw [iteratedFDeriv_const_of_ne h,Pi.zero_apply,sub_zero] at ht
  exact ht

theorem Test.deriv_tendsto (hf : Test (stdGaussian (V d)) f)
    (hF : ∀ j, Test (stdGaussian (V d)) (F j)) (L : V d →L[ℝ] V d) (n : ℕ)
    (hb : ∀ j z, ‖F j z‖ ≤ A*exp (k*‖z‖)) (ht : ∀ z, Tendsto (fun j => F j z) atTop (𝓝 (f z))) :
    Tendsto (fun j => iteratedFDeriv ℝ n (shifted L (F j)) 0) atTop
      (𝓝 (iteratedFDeriv ℝ n (shifted L f) 0)) := by
  have hi : Tendsto (fun j => ∫ z, exp (n*‖z‖) * ‖F j z-f z‖ ∂stdGaussian (V d)) atTop
      (𝓝 (∫ _ : V d, (0:ℝ) ∂stdGaussian (V d))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => A*exp ((n+k)*‖z‖) + exp (n*‖z‖)*‖f z‖)
      (fun j => (((hF j).sub hf).tilt _).aestronglyMeasurable)
      (((exp_norm _ _).const_mul _).add (hf.tilt _))
      (fun j => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hb j z) le_rfl)) (exp_pos _).le).trans_eq ?_
      rw [add_mul,Real.exp_add]
      ring
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (ht z)).const_mul (exp (n*‖z‖))
  rw [integral_zero] at hi
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j => (hF j).deriv_diff hf L n)
    (by simpa using hi.const_mul (shiftConstant L n))

end Gaussian
end Whittle
