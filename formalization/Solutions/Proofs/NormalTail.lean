/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.NormalOrder

/-! # The centered first moment in a normal tail -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Set
namespace Quantile

abbrev φ := gaussianPDFReal 0 1

theorem φ_pos (x : ℝ) : 0 < φ x := gaussianPDFReal_pos _ _ _ one_ne_zero

theorem φ_int {g : ℝ → ℝ} :
    Integrable g normal ↔ Integrable (fun x => φ x * g x) := by
  rw [normal,gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp [φ]

theorem φ_integral (g : ℝ → ℝ) :
    (∫ x, g x ∂normal) = ∫ x, φ x * g x :=
  integral_gaussianReal_eq_integral_smul one_ne_zero

theorem normal_second : (∫ x, x^2 ∂normal) = 1 := by
  have he := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at he
  simpa using he

theorem φ_deriv (x : ℝ) : HasDerivAt (fun z => -φ z) (φ x * x) x := by
  simp only [φ,gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one]
  convert (((((hasDerivAt_id' x).pow 2).neg.div_const 2).exp).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹).neg using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  ring

theorem φ_zero : Tendsto (fun z => -φ z) atTop (𝓝 0) := by
  have ht := (tendsto_neg_atTop_atBot.comp
    (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0))).atBot_div_const
    (by norm_num : (0 : ℝ) < 2)
  simpa [φ,gaussianPDFReal,Function.comp_def] using
    ((Real.tendsto_exp_atBot.comp ht).const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg

theorem normal_tail (a : ℝ) : (∫ x in Ici a, x ∂normal) = φ a := by
  let : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  have hi : Integrable (fun x => φ x * x) := φ_int.mp IsGaussian.integrable_id
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto (a := a)
    (f' := fun x => φ x * x) (φ_deriv a).continuousAt.continuousWithinAt
    (fun x _ => φ_deriv x) hi.integrableOn φ_zero
  rw [integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ioi,φ_integral]
  rw [show (fun x => φ x * (Ioi a).indicator (fun z => z) x) =
    (Ioi a).indicator (fun x => φ x * x) from funext fun x => by simp [indicator],
    integral_indicator measurableSet_Ioi,ht,zero_sub,neg_neg]

end Quantile
end Whittle
