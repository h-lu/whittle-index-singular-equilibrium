/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ScalarPoisson

/-! # The high-coordinate Poisson bias averaged over the independent row noise -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance

theorem H_full (β m : ℝ) : H β m = ∫ z, bias β (m+z) ∂fullNoise := by
  rw [← scaled_normal,integral_map (by fun_prop)
    (show Continuous (fun z : ℝ => bias β (m+z)) from
      (bias_lip β).continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable]
  rfl

theorem H_average (β m : ℝ) :
    H β m = ∫ y, smoothHigh β (m+y) ∂rowNoise := by
  have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  have h := (bias_lip β).shift (μ := fullNoise) m
  rw [← total_variance,Measure.conv] at h
  have hi := (integrable_map_measure h.aestronglyMeasurable hm.aemeasurable).mp h
  simp only [Function.comp_def] at hi
  rw [H_full,← total_variance,Measure.conv,integral_map hm.aemeasurable
    h.aestronglyMeasurable,integral_prod _ hi]
  simp only [← add_assoc,smoothHigh,highNoise]

theorem high_lip (β : ℝ) : LineLip (smoothHigh β) lip :=
  (bias_lip β).smooth (μ := highNoise)

def planar (ν β z y : ℝ) : ℝ :=
  excess β z - (∫ r, excess β r ∂mu β) + smoothHigh β (move β z + y) - ν*(z+y)

def potential (ν β : ℝ) (x : V 4) := planar ν β (x 0) (dot eta x)

def charge (ν β : ℝ) := (∫ r, excess β r ∂mu β) + ν*β

theorem planar_cont (ν β : ℝ) :
    Continuous fun p : ℝ × ℝ => planar ν β p.1 p.2 :=
  (((((excess_lip β).continuous.comp continuous_fst).sub continuous_const).add
    ((high_lip β).continuous.comp (((move_cont β).comp continuous_fst).add continuous_snd))).sub
      (continuous_const.mul (continuous_fst.add continuous_snd)))

theorem shift_price (ν z : ℝ) {p : Measure ℝ} [IsGaussian p] :
    Integrable (fun y => ν*(z+y)) p :=
  ((integrable_const _).add IsGaussian.integrable_id).const_mul _

theorem price_average (ν z : ℝ) {v : NNReal} :
    ∫ y, ν*(z+y) ∂gaussianReal 0 v = ν*z := by
  rw [integral_const_mul,integral_add (integrable_const _) (g := fun y : ℝ => y) IsGaussian.integrable_id,
    integral_const,probReal_univ,one_smul,integral_id_gaussianReal,add_zero]

theorem planar_int (ν β z : ℝ) : Integrable (planar ν β z) rowNoise :=
  ((integrable_const _).add ((high_lip β).shift _)).sub (shift_price _ _)

theorem avg_planar (ν β z : ℝ) :
    ∫ y, planar ν β z y ∂rowNoise = bias β z - ν*z := by
  have hi := (high_lip β).shift (μ := rowNoise) (move β z)
  unfold planar
  rw [integral_sub (f := fun y => excess β z - (∫ r, excess β r ∂mu β) +
      smoothHigh β (move β z + y)) ((integrable_const _).add hi) (shift_price _ _),
    integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    price_average,← H_average]
  have he : (∫ r, excess β r ∂mu β) + bias β z = excess β z + H β (move β z) :=
    bias_equation _ _
  linarith only [he]

end Variance
end Whittle
