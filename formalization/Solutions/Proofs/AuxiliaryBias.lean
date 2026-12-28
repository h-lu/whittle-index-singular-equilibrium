/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinChain

/-! # The invariant mean and normalized bias of the auxiliary count process -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Finset Variance
namespace Support.Coins
variable {b : Budget} {ρ ρ' : PMF ℕ}

theorem point_limit (h : invariantN b ρ) (j : ℕ) :
    Tendsto (fun k => (QN b)^[k] (point j) 0) atTop (𝓝 (ρ j).toReal) := by
  have ho := onSet h
  have hi : ∫ i, point j i ∂ρ.toMeasure = (ρ j).toReal := by
    rw [ho.real]
    by_cases hj : j ∈ range (b.N+1)
    · simp only [point,mul_ite,mul_one,mul_zero,sum_ite_eq',hj,ite_true]
    · simp only [point,mul_ite,mul_one,mul_zero,sum_ite_eq',ite_eq_right hj,
        ho.zero hj,ENNReal.toReal_zero]
  have hl : Slope b 1 (point j) := by
    intro i _
    unfold point
    split_ifs <;> norm_num
  have ht : Tendsto (fun k : ℕ => (b.N:ℝ)*d1^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one d_pos.le d_lt).const_mul (b.N:ℝ)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) ht
  rw [Real.norm_eq_abs,abs_sub_comm,← hi,← invariant_iterate h (point j) k,ho.real]
  let g := (QN b)^[k] (point j)
  change |∑ i ∈ range (b.N+1), (ρ i).toReal * g i - g 0| ≤ _
  conv_lhs =>
    arg 1
    rhs
    rw [← one_mul (g 0),← ho.total,sum_mul]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  conv_rhs => rw [← one_mul ((b.N:ℝ)*d1^k),← ho.total,sum_mul]
  apply sum_le_sum
  intro i hi
  have hi' : i ≤ b.N := by simpa using hi
  rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have hb := (hl.iterate zero_le_one k).from_zero hi'
  rw [mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (pow_nonneg d_pos.le _))

theorem unique (h : invariantN b ρ) (h' : invariantN b ρ') : ρ = ρ' := by
  ext j
  exact (ENNReal.toReal_eq_toReal_iff' (ρ.apply_ne_top _) (ρ'.apply_ne_top _)).mp
    (tendsto_nhds_unique (point_limit h j) (point_limit h' j))

end Support.Coins

open Support.Coins in
theorem Proofs.auxiliaryBias : Lemma_8_2 := by
  intro b
  obtain ⟨ρ,hρ⟩ := exists_invariant b
  exact ⟨⟨ρ,hρ,fun _ h => Support.Coins.unique h hρ⟩,fun _ h => stationary_cost h,
    fun _ hn => ⟨series_sum hn,poisson hn⟩,slope_bias b,curved_bias b⟩

end Whittle
