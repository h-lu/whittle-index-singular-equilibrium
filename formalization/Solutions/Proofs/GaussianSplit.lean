/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CategorySplit

/-! # Normal representation of a categorical split -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Quantile
namespace Fourier
variable {d : ℕ} {p q : V d} {a : unitInterval} {i : State d} {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → V d}

def gaussPart (a : unitInterval) (v : V d) (G : Ω → V d) (z : ℝ × Ω) :=
  (Real.sqrt (a*(1-(a : ℝ))) * z.1) • v + Real.sqrt (1 - (a : ℝ)) • G z.2

theorem gaussPart_meas (a : unitInterval) (v : V d) (hg : Measurable G) :
    Measurable (gaussPart a v G) := by
  unfold gaussPart
  fun_prop

theorem gaussPart_law (hp : simplex p) (hq : simplex q)
    (he : p = (a : ℝ) • e i + (1 - (a : ℝ)) • q) (hg : Measurable G)
    (hl : μ.map G = multivariateGaussian 0 (catCov q)) :
    (normal.prod μ).map (gaussPart a (e i - q) G) = multivariateGaussian 0 (catCov p) := by
  apply test_eq (gaussPart_meas _ _ hg)
  intro t
  simp only [gaussPart,phase_add]
  rw [integral_prod_mul (fun x : ℝ =>
    phase t ((Real.sqrt (a*(1-(a : ℝ))) * x) • (e i-q))) (fun y =>
    phase t (Real.sqrt (1 - (a : ℝ)) • G y)),gaussian_cf hp.cat_psd,
    normal,normal_test,gaussian_test hq.cat_psd hg hl,← Complex.exp_add,quad_mix q t i _ he]
  rw [← Complex.ofReal_pow,Real.sq_sqrt (mul_nonneg a.2.1 (sub_nonneg.mpr a.2.2)),
    ← Complex.ofReal_pow (Real.sqrt (1-(a : ℝ))),Real.sq_sqrt (sub_nonneg.mpr a.2.2)]
  push_cast
  congr 1
  ring

theorem gauss_scale {S : Mat d} (hs : S.PosSemidef) (hg : Measurable G)
    (hl : μ.map G = multivariateGaussian 0 S) {b : ℝ} (hb : 0 ≤ b) :
    μ.map (fun x => Real.sqrt b • G x) = multivariateGaussian 0 (b • S) := by
  apply test_eq (F := fun x => Real.sqrt b • G x) (by fun_prop)
  intro t
  rw [gaussian_test hs hg hl,gaussian_cf (hs.smul hb),quad_smul,← Complex.ofReal_pow,
    Real.sq_sqrt hb,Complex.ofReal_mul]

omit [IsProbabilityMeasure μ] in
theorem gauss_second {S : Mat d} (hg : Measurable G)
    (hl : μ.map G = multivariateGaussian 0 S) :
    Integrable (fun x => ‖G x‖^2) μ := by
  have hi : MemLp id 2 (μ.map G) := by rw [hl]; exact IsGaussian.memLp_two_id
  exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp
    (hi.comp_of_map hg.aemeasurable)

end Fourier
end Whittle
