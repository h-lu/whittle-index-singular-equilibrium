/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HighCurvature

/-! # Full-variance smoothing as a projected convolution of a linear statistic -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
open scoped ContDiff
namespace Variance

theorem sum_law : innovations.map (dot (e 0 + eta)) = fullNoise := by
  have he : dot (e 0 + eta) = (fun p : ℝ × ℝ => p.1+p.2) ∘ coord := by
    ext z
    rw [dot_comm,dot_add,dot_comm z,dot_comm z,e_dot]
    rfl
  rw [he,← Measure.map_map (by fun_prop) coord_cont.measurable,coord_law]
  change highNoise ∗ rowNoise = _
  rw [highNoise,rowNoise,fullNoise,gaussianReal_conv_gaussianReal,add_zero]
  congr 1
  ext
  norm_num

def summed (β : ℝ) (x : V 4) := bias β (dot (e 0 + eta) x)

theorem summed_factor (β : ℝ) : cut.Factors arm (summed β) := by
  intro x hx
  have he (y : V 4) : dot (e 0 + eta) y = y 0 + dot eta y := by
    rw [dot_comm,dot_add,dot_comm y,dot_comm y,e_dot]
  rw [summed,summed,he,he,high_proj hx,eta_proj hx]

theorem summed_smooth (β : ℝ) :
    ContDiff ℝ ∞ (cut.projectedSmooth arm (summed β)) := by
  have h := (bias_lip β)
  obtain ⟨L,hL⟩ := rank.lift singular stochastic
  have hs : cut.SmoothInput arm (summed β) (|bias β 0| + lip*‖e 0 + eta‖) 1 := by
    refine ⟨add_nonneg (abs_nonneg _) (mul_nonneg lip_pos.le (norm_nonneg _)),
      h.continuous.comp ((dot_continuous _).comp (cut.proj arm).continuous),?_⟩
    intro x
    have ht := (abs_dot (e 0+eta) (cut.proj arm x)).trans
      (mul_le_mul_of_nonneg_left (cut.norm_proj arm x) (norm_nonneg _))
    refine (h.linear _).trans ((add_le_add_right (mul_le_mul_of_nonneg_left ht h.nn) _).trans ?_)
    rw [pow_one]
    linarith only [mul_nonneg (abs_nonneg (bias β 0)) (norm_nonneg x),
      mul_nonneg lip_pos.le (norm_nonneg (e 0+eta))]
  exact hs.smooth hL

theorem H_diff (β : ℝ) : ContDiff ℝ ∞ (H β) := by
  have he : H β = fun m : ℝ => cut.projectedSmooth arm (summed β) (m • axis) := by
    ext m
    rw [H_full,← sum_law,integral_map (dot_continuous _).aemeasurable
      (show Continuous (fun z : ℝ => bias β (m+z)) from
        (bias_lip β).continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable,
      (summed_factor β).projected_eq singular stochastic
        ((tangent 4).smul_mem m axis_tangent),Cut.smooth]
    have hh : dot (e 0 + eta) axis = 1 := by
      rw [dot_comm,dot_add,dot_comm axis,dot_comm axis,e_dot,axis_one,axis_eta,add_zero]
    simp only [summed,dot_add,dot_smul,hh,mul_one]
  rw [he]
  exact (summed_smooth β).comp (by fun_prop : ContDiff ℝ ∞ (fun m : ℝ => m • axis))

end Variance
end Whittle
