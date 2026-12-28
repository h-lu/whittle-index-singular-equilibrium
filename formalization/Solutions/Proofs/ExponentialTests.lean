/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VisibleContinuity
public import Solutions.Proofs.GaussianSmoothing
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Exponentially integrable tests for derivatives of Gaussian averages -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos exp_le_exp)
namespace Gaussian
variable {d : ℕ} {E : Type} [NormedAddCommGroup E]
    {μ : Measure (V d)} {f g : V d → E}

/-- Exponential tilting by any linear rate preserves integrability. -/
structure Test (μ : Measure (V d)) (f : V d → E) : Prop where
  cont : Continuous f
  tilt : ∀ a : ℝ, Integrable (fun z => exp (a*‖z‖)*‖f z‖) μ

theorem exp_norm (μ : Measure (V d)) [IsGaussian μ] (a : ℝ) :
    Integrable (fun z => exp (a*‖z‖)) μ := by
  obtain ⟨c,hc,h⟩ := IsGaussian.exists_integrable_exp_sq μ
  refine (h.const_mul (exp (a^2/(4*c)))).mono_nonneg
    (by fun_prop) (ae_of_all _ fun _ => (exp_pos _).le) (ae_of_all _ fun z => ?_)
  rw [← Real.exp_add,exp_le_exp,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (a-2*c*‖z‖)]

theorem Test.of_growth [IsGaussian μ] (hf : Continuous f)
    {A B : ℝ} (hb : ∀ z, ‖f z‖ ≤ A * exp (B*‖z‖)) : Test μ f := by
  refine ⟨hf,fun a => ((exp_norm μ (a+B)).const_mul A).mono_nonneg
    ((continuous_const.mul continuous_norm).rexp.mul hf.norm).aestronglyMeasurable (ae_of_all _ fun _ => by positivity)
    (ae_of_all _ fun z => ?_)⟩
  exact (mul_le_mul_of_nonneg_left (hb z) (exp_pos _).le).trans_eq
    (by rw [add_mul,Real.exp_add]; ring)

theorem Test.of_linear [IsGaussian μ] (hf : Continuous f)
    {A : ℝ} (hA : 0 ≤ A) (hb : ∀ z, ‖f z‖ ≤ A * (1+‖z‖)) : Test μ f := by
  refine Test.of_growth (B := 1) (A := A) hf (fun z => (hb z).trans ?_)
  rw [one_mul,add_comm]
  exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hA

theorem Test.integrable (hf : Test μ f) : Integrable f μ :=
  (integrable_norm_iff hf.cont.aestronglyMeasurable).mp (by simpa using hf.tilt 0)

theorem Test.sub (hf : Test μ f) (hg : Test μ g) : Test μ (f - g) := by
  refine ⟨hf.cont.sub hg.cont, fun a => ((hf.tilt a).add (hg.tilt a)).mono_nonneg
    (show Continuous (fun z => exp (a*‖z‖)*‖(f-g) z‖) from
      (continuous_const.mul continuous_norm).rexp.mul (hf.cont.sub hg.cont).norm).aestronglyMeasurable
    (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun z => ?_)⟩
  simp only [Pi.sub_apply,Pi.add_apply,← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (exp_pos _).le

theorem Test.const [IsGaussian μ] (x : E) : Test μ (fun _ => x) :=
  ⟨continuous_const,fun a => (exp_norm μ a).mul_const _⟩

def score (L : V d →L[ℝ] V d) (z : V d) : V d →L[ℝ] ℝ := (innerSL ℝ z).comp L

theorem score_cont (L : V d →L[ℝ] V d) : Continuous (score L) := by
  unfold score
  fun_prop

theorem score_bound (L : V d →L[ℝ] V d) (z : V d) : ‖score L z‖ ≤ ‖L‖ * ‖z‖ := by
  refine ((innerSL ℝ z).opNorm_comp_le L).trans ?_
  rw [innerSL_apply_norm,mul_comm]

variable [NormedSpace ℝ E]

def upgrade (L : V d →L[ℝ] V d) (f : V d → E) (z : V d) :
    V d →L[ℝ] E := (score L z).smulRight (f z)

theorem upgrade_bound (L : V d →L[ℝ] V d) (f : V d → E) (z : V d) :
    ‖upgrade L f z‖ ≤ ‖L‖ * exp ‖z‖ * ‖f z‖ := by
  rw [upgrade,ContinuousLinearMap.norm_smulRight_apply]
  exact mul_le_mul_of_nonneg_right ((score_bound _ _).trans (mul_le_mul_of_nonneg_left
    (by linarith only [Real.add_one_le_exp ‖z‖]) (norm_nonneg _))) (norm_nonneg _)

theorem Test.upgrade (hf : Test μ f) (L : V d →L[ℝ] V d) : Test μ (Gaussian.upgrade L f) := by
  have hc : Continuous (Gaussian.upgrade L f) :=
    ((ContinuousLinearMap.smulRightL ℝ (V d) E).continuous.comp (score_cont L)).clm_apply hf.cont
  refine ⟨hc,fun a => ((hf.tilt (a+1)).const_mul ‖L‖).mono_nonneg
    ((continuous_const.mul continuous_norm).rexp.mul hc.norm).aestronglyMeasurable
    (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun z => ?_)⟩
  refine (mul_le_mul_of_nonneg_left (upgrade_bound _ _ _) (exp_pos _).le).trans_eq ?_
  rw [add_mul,one_mul,Real.exp_add]
  ring

end Gaussian
end Whittle
