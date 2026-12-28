/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ScalarInvariant

/-! # Convergence, Lipschitz constant and Poisson identity of the scalar relative bias -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance

theorem series_diff (β x y : ℝ) (n : ℕ) :
    |series β x n - series β y n| ≤ d1^n*|x-y| := by
  rw [series,series,sub_sub_sub_cancel_right]
  simpa only [one_mul] using ((excess_lip β).steps β n).bound x y

theorem series_sum (β z : ℝ) : Summable (series β z) := by
  refine ((summable_geometric_of_lt_one d_pos.le d_lt).mul_right |z|).of_norm_bounded
    fun n => ?_
  simpa only [Real.norm_eq_abs,series,sub_self,sub_zero] using series_diff β z 0 n

theorem bias_lip (β : ℝ) : LineLip (bias β) lip := by
  refine ⟨lip_pos.le,fun x y => ?_⟩
  rw [bias,bias,← (series_sum _ _).tsum_sub (series_sum _ _),← Real.norm_eq_abs]
  have hs := summable_geometric_of_lt_one d_pos.le d_lt
  have hn := ((series_sum β x).sub (series_sum β y)).norm
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum (fun n =>
    (Real.norm_eq_abs _).trans_le (series_diff β x y n)) (hs.mul_right |x-y|)).trans_eq ?_)
  rw [tsum_mul_right,tsum_geometric_of_lt_one d_pos.le d_lt,lip,one_div]

theorem bias_tail (β z : ℝ) :
    Q β (bias β) z - Q β (bias β) 0 = ∑' n, series β z (n+1) := by
  let F := fun n g => series β (move β z + sigma*g) n - series β (move β 0 + sigma*g) n
  have hi (n) : Integrable (F n) normal := by
    have ht := ((excess_lip β).steps β n).scaled
    exact ((ht _).sub (integrable_const _)).sub ((ht _).sub (integrable_const _))
  have hs : Summable fun n => ∫ g, ‖F n g‖ ∂normal := by
    refine ((summable_geometric_of_lt_one d_pos.le d_lt).mul_right
      |move β z - move β 0|).of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (integral_mono (hi n).norm (integrable_const _) (fun g => ?_)).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])
    rw [Real.norm_eq_abs]
    exact (series_diff _ _ _ _).trans_eq (by rw [add_sub_add_right_eq_sub])
  rw [Q,Q,← integral_sub ((bias_lip β).scaled _) ((bias_lip β).scaled _)]
  have he (g) : bias β (move β z + sigma*g) - bias β (move β 0 + sigma*g) = ∑' n, F n g :=
    ((series_sum _ _).tsum_sub (series_sum _ _)).symm
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  refine tsum_congr fun n => ?_
  have ht := ((excess_lip β).steps β n).scaled
  simp only [F,series,sub_sub_sub_cancel_right,Function.iterate_succ_apply']
  rw [integral_sub (ht _) (ht _)]
  rfl

theorem bias_equation (β z : ℝ) :
    (∫ r, excess β r ∂mu β) + bias β z = excess β z + Q β (bias β) z := by
  let J := excess β 0 + Q β (bias β) 0
  have he (x : ℝ) : J + bias β x = excess β x + Q β (bias β) x := by
    have hs : bias β x = excess β x - excess β 0 + (Q β (bias β) x-Q β (bias β) 0) := by
      rw [bias_tail,bias,(series_sum _ _).tsum_eq_zero_add]
      rfl
    unfold J
    linarith only [hs]
  have hi : Integrable (bias β) (mu β) := (bias_lip β).comp (mu_first β)
  obtain ⟨hj,hh⟩ := invariant_test (mu_invariant β) (bias_lip β).continuous hi
  have ht : (∫ x, J + bias β x ∂mu β) =
      (∫ x, excess β x + Q β (bias β) x ∂mu β) := integral_congr_ae (ae_of_all _ he)
  rw [integral_add (integrable_const J) hi,integral_add (excess_int β) hj,hh,
    integral_const,probReal_univ,one_smul] at ht
  rw [← add_right_cancel ht,he]

end Variance
end Whittle
