/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ScalarSmooth

/-! # Differentiation of the Gaussian row average under uniform integrable bounds -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
open scoped ContDiff
namespace Variance

theorem row_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {A : ℝ}
    (ha : ∀ x, ‖deriv f x‖ ≤ A) (m : ℝ) (hi : Integrable (fun y => f (m+y)) rowNoise) :
    Integrable (fun y => deriv f (m+y)) rowNoise ∧
      deriv (fun x => ∫ y, f (x+y) ∂rowNoise) m = ∫ y, deriv f (m+y) ∂rowNoise := by
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x y => f (x+y)) (F' := fun x y => deriv f (x+y)) (bound := fun _ => A)
    (s := Set.univ) univ_mem
    (Eventually.of_forall fun x =>
      (hf.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    hi ((smooth_deriv hf).continuous.comp
      (continuous_const.add continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun y x _ => ha (x+y)) (integrable_const _) (by
      filter_upwards with y
      intro x _
      simpa only [Function.comp_def,mul_one] using
        ((hf.differentiable (by simp) (x+y)).hasDerivAt.comp x
          ((hasDerivAt_id' x).add_const y)))
  exact ⟨he.1,he.2.deriv⟩

theorem H_first (β m : ℝ) :
    Integrable (fun y => deriv (smoothHigh β) (m+y)) rowNoise ∧
      deriv (H β) m = ∫ y, deriv (smoothHigh β) (m+y) ∂rowNoise := by
  rw [funext (H_average β)]
  exact row_deriv (high_diff β) (high_first_bound β) m ((high_lip β).shift _)

theorem H_second (β m : ℝ) :
    Integrable (fun y => deriv (deriv (smoothHigh β)) (m+y)) rowNoise ∧
      deriv (deriv (H β)) m = ∫ y, deriv (deriv (smoothHigh β)) (m+y) ∂rowNoise := by
  obtain ⟨A,hA⟩ := high_bound β
  rw [funext fun x => (H_first β x).2]
  exact row_deriv (high_first_diff β) hA m (H_first β m).1

theorem H_strict (β m : ℝ) : 0 < deriv (deriv (H β)) m := by
  obtain ⟨hi,he⟩ := H_second β m
  rw [he]
  apply (integral_pos_iff_support_of_nonneg (fun _ => (high_strict β _).le) hi).mpr
  refine lt_of_lt_of_le (show 0 < rowNoise Set.univ by simp) (measure_mono ?_)
  exact fun _ _ => (high_strict β _).ne'

theorem H_bound (β : ℝ) : ∃ A, ∀ m, ‖deriv (deriv (H β)) m‖ ≤ A := by
  obtain ⟨A,hA⟩ := high_bound β
  refine ⟨A,fun m => ?_⟩
  rw [(H_second β m).2]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun _ => hA _)).trans_eq (by simp)

end Variance
end Whittle
