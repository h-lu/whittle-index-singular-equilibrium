/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HighAxis

/-! # Strict positivity and global derivative bounds on the scalar high axis -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
open scoped ContDiff
namespace Variance

theorem high_strict (β m : ℝ) : 0 < deriv (deriv (smoothHigh β)) m := by
  obtain ⟨c,M,hc,_,hh⟩ := Proofs.curvature _ _ _ _ standard singular (strict _ half_price)
    rank (|β|+1) (by positivity)
  have he := (hh β (le_add_of_nonneg_right zero_le_one)).2 _
    ((tangent 4).smul_mem m axis_tangent) _ axis_visible
  rw [← axis_second half_price,diagonal_two]
  exact lt_of_lt_of_le
    (mul_pos (mul_pos hc (Real.exp_pos _)) (pow_pos (norm_pos_iff.mpr axis_ne) _)) he

theorem high_first_bound (β m : ℝ) : ‖deriv (smoothHigh β) m‖ ≤ lip := by
  have hl : LipschitzWith ⟨lip,lip_pos.le⟩ (smoothHigh β) :=
    LipschitzWith.of_dist_le_mul fun x y =>
      by rw [Real.dist_eq,Real.dist_eq]; exact (high_lip β).bound _ _
  exact norm_deriv_le_of_lipschitz hl

theorem high_bound (β : ℝ) :
    ∃ A, ∀ m, ‖deriv (deriv (smoothHigh β)) m‖ ≤ A := by
  obtain ⟨A,_,h⟩ := (data half_price).bias_derivative (n:=2)
    (show 0 < |β|+1 by positivity) (by decide)
  refine ⟨A*‖axis‖^2,fun m => ?_⟩
  have he : ‖iteratedFDeriv ℝ 2 (projected (1/2) β) (m • axis)‖ ≤ A := by
    simpa only [rowDegree,pow_zero,mul_one] using!
      h β (le_add_of_nonneg_right zero_le_one) (m • axis)
  rw [← axis_second half_price,diagonal]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem smooth_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (hf.of_le (show (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) by simp)).deriv'

theorem high_first_diff (β : ℝ) : ContDiff ℝ ∞ (deriv (smoothHigh β)) :=
  smooth_deriv (high_diff β)

theorem high_second_diff (β : ℝ) : ContDiff ℝ ∞ (deriv (deriv (smoothHigh β))) :=
  smooth_deriv (high_first_diff β)

end Variance
end Whittle
