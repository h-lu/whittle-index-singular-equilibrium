/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ScalarCurvature

/-! # The scalar law, curvature and strictly positive variance coefficient -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance

theorem deficit_int (β : ℝ) : Integrable (fun z => max (β-z) 0) (mu β) :=
  ((integrable_const _).sub (mu_first β)).pos_part

theorem times_bounded {X : Type*} [MeasurableSpace X] {p : Measure X} {g f : X → ℝ}
    (hg : Integrable g p) (hf : Measurable f) (hb : ∃ A, ∀ x, ‖f x‖ ≤ A) :
    Integrable (fun x => g x * f x) p := by
  obtain ⟨A,hA⟩ := hb
  refine (hg.norm.mul_const A).mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hA x) (norm_nonneg _)

theorem integrand_int (β : ℝ) : Integrable (integrand β) (mu β) := by
  obtain ⟨A,hA⟩ := H_bound β
  exact times_bounded (deficit_int β)
    (((smooth_deriv (smooth_deriv (H_diff β))).continuous.comp (move_cont β)).measurable)
    ⟨A,fun _ => hA _⟩

theorem factor_pos : 0 < d1 * (pC-pB) := by norm_num [pB,pC,d1]

theorem coefficient_pos (β : ℝ) : 0 < coefficient β := by
  refine mul_pos factor_pos ?_
  apply (integral_pos_iff_support_of_nonneg (fun _ =>
    mul_nonneg (le_max_right _ _) (H_strict β _).le) (integrand_int β)).mpr
  exact (shortage β).trans_le (measure_mono fun z hz =>
    (mul_pos ((sub_pos.mpr hz).trans_le (le_max_left _ _)) (H_strict β _)).ne')

end Variance
open Variance

theorem Proofs.scalar : ScalarGoal :=
  ⟨coord_law,fun _ hx => ⟨invisible hx,drift_coord hx⟩,fun β =>
    ⟨scalar_projection β,excess_int β,scalar_convex β,(bias_lip β).bound,
      bias_equation β,shortage β,high_diff β,fun m => ⟨high_strict β m,H_strict β m⟩⟩⟩

end Whittle
