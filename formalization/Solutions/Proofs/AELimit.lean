/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Arm
public import Mathlib.Analysis.PSeries

/-! # A fourth-moment criterion for almost sure convergence -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem ae_summable_of_integrals {f : ℕ → Ω → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hp : ∀ n ω, 0 ≤ f n ω) (hs : Summable (fun n => ∫ ω, f n ω ∂μ)) :
    ∀ᵐ ω ∂μ, Summable (fun n => f n ω) := by
  let g := fun n ω => ENNReal.ofReal (f n ω)
  have hm : ∀ n, AEMeasurable (g n) μ := fun n => (hf n).aemeasurable.ennreal_ofReal
  have hl : ∫⁻ ω, ∑' n, g n ω ∂μ ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he (n) : ∫⁻ ω, g n ω ∂μ = ENNReal.ofReal (∫ ω, f n ω ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hf _) (Eventually.of_forall (hp _))).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hp n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hl] with ω h
  simpa only [g, ENNReal.toReal_ofReal (hp _ _)] using ENNReal.summable_toReal h.ne

theorem ae_fourth {S : ℕ → Ω → ℝ} (hi : ∀ n, Integrable (fun ω => S n ω ^ 4) μ)
    {C : ℝ} (hb : ∀ n : ℕ, ∫ ω, S n ω ^ 4 ∂μ ≤ C * n^2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => S n ω / n) atTop (𝓝 0) := by
  let f := fun (n : ℕ) ω => (S n ω / n)^4
  have hf (n) : Integrable (f n) μ := by
    simp only [f,div_pow]
    exact (hi n).div_const _
  have hp (n ω) : 0 ≤ f n ω := by unfold f; positivity
  have hs : Summable (fun n => ∫ ω, f n ω ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (hp n)) ?_
      (((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)).mul_left C)
    intro n
    simp only [f, div_pow, integral_div]
    refine (div_le_div_of_nonneg_right (hb n) (by positivity : 0 ≤ (n:ℝ)^4)).trans_eq ?_
    by_cases hn : n = 0
    · simp [hn]
    · field_simp
  filter_upwards [ae_summable_of_integrals hf hp hs] with ω h
  have ht := h.tendsto_atTop_zero.sqrt.sqrt
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [f, show (4 : ℕ) = 2*2 by decide, pow_mul,Real.sqrt_sq_eq_abs,
    show ∀ x : ℝ, |x^2| = x^2 from fun x => abs_of_nonneg (sq_nonneg x),
    Real.sqrt_zero,Function.comp_def] using ht

end Whittle
