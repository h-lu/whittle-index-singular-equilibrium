/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ExponentialTests

/-! # Differentiation of the Gaussian Laplace transform on vector-valued tests -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos exp_le_exp)
open scoped ContDiff
namespace Gaussian
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (V d)} {f : V d → E}

def transform (μ : Measure (V d)) (L : V d →L[ℝ] V d) (f : V d → E) (u : V d) : E :=
  ∫ z, exp (score L z u) • f z ∂μ

theorem score_dom (L : V d →L[ℝ] V d) {R : ℝ} {u : V d} (hu : ‖u‖ ≤ R) (z : V d) :
    score L z u ≤ (‖L‖*R)*‖z‖ := by
  calc
    _ ≤ ‖score L z u‖ := le_trans (le_abs_self _) (Real.norm_eq_abs _).ge
    _ ≤ ‖score L z‖*‖u‖ := (score L z).le_opNorm _
    _ ≤ ‖L‖*‖z‖*R := mul_le_mul (score_bound L z) hu (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem tilt_dom (f : V d → E) (L : V d →L[ℝ] V d) {R : ℝ} {u : V d}
    (hu : ‖u‖ ≤ R) (z : V d) :
    ‖exp (score L z u) • f z‖ ≤ exp ((‖L‖*R)*‖z‖)*‖f z‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (score_dom L hu z)) (norm_nonneg _)

namespace Test

variable (hf : Test μ f)
include hf

theorem tilt_cont (L : V d →L[ℝ] V d) (u : V d) :
    Continuous (fun z => exp (score L z u) • f z) :=
  ((score_cont L).clm_apply continuous_const).rexp.smul hf.cont

theorem tilt_int (L : V d →L[ℝ] V d) (u : V d) :
    Integrable (fun z => exp (score L z u) • f z) μ :=
  (hf.tilt (‖L‖*‖u‖)).mono' (hf.tilt_cont L u).aestronglyMeasurable
    (ae_of_all _ (tilt_dom f L le_rfl))

theorem transform_deriv (L : V d →L[ℝ] V d) (u : V d) :
    HasFDerivAt (transform μ L f) (transform μ L (Gaussian.upgrade L f) u) u := by
  let R := ‖u‖+1
  have hu : Metric.ball (0:V d) R ∈ 𝓝 u := Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball,dist_zero_right]; exact lt_add_one _)
  have hg := hf.upgrade L
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x z => exp (score L z x) • f z)
    (F' := fun x z => exp (score L z x) • Gaussian.upgrade L f z)
    hu (Eventually.of_forall fun x => (hf.tilt_cont L x).aestronglyMeasurable)
    (hf.tilt_int L u) (hg.tilt_cont L u).aestronglyMeasurable
    ?_ (hg.tilt (‖L‖*R)) ?_
  · refine ae_of_all _ fun z x hx => tilt_dom (Gaussian.upgrade L f) L (u := x) (R := R) ?_ z
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact hx.le
  refine ae_of_all _ fun z x _ => ?_
  convert ((score L z).hasFDerivAt.exp.smul_const (f z)) using 1
  ext w
  simp only [smul_apply,Gaussian.upgrade,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul,mul_smul]

theorem transform_fderiv (L : V d →L[ℝ] V d) :
    fderiv ℝ (transform μ L f) = transform μ L (Gaussian.upgrade L f) :=
  funext fun x => (hf.transform_deriv L x).fderiv

theorem transform_smooth (L : V d →L[ℝ] V d) : ContDiff ℝ ∞ (transform μ L f) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ (transform μ L f) from
      fun u => (hf.transform_deriv L u).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,hf.transform_fderiv L]
    exact ⟨fun u => (hf.transform_deriv L u).differentiableAt,by simp,ih (hf.upgrade L)⟩

theorem transform_bound (L : V d →L[ℝ] V d) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (transform μ L f) 0‖ ≤
      ‖L‖^n * ∫ z, exp (n*‖z‖)*‖f z‖ ∂μ := by
  induction n generalizing E with
  | zero =>
    simp only [norm_iteratedFDeriv_zero,pow_zero,one_mul,Nat.cast_zero,zero_mul,
      transform,map_zero,Real.exp_zero,one_smul]
    exact norm_integral_le_integral_norm _
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv,hf.transform_fderiv L,pow_succ,mul_assoc,← integral_const_mul]
    refine (ih (hf.upgrade L)).trans (mul_le_mul_of_nonneg_left
      (integral_mono ((hf.upgrade L).tilt n) ((hf.tilt ((n+1:ℕ) : ℝ)).const_mul _) ?_) (by positivity))
    intro z
    refine (mul_le_mul_of_nonneg_left (upgrade_bound _ _ _) (exp_pos _).le).trans_eq ?_
    dsimp only
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add]
    ring

end Test
end Gaussian
end Whittle
