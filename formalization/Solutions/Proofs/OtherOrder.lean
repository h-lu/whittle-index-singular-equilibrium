/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.AuxiliaryComparison

/-! # The order 1,4,2,3 realizes the auxiliary allocation whenever enough type C arms are present -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Variance Finset
namespace Support.Coins
variable {b : Budget}

def failure (x : Pop 4 b) : ℝ := if counts x 3 < b.K-counts x 0 then 1 else 0

theorem other_injective : Function.Injective other := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [other]

theorem actions_other (x : Pop 4 b) (hc : b.K-counts x 0 ≤ counts x 3) :
    let l := activeCounts x (topK other x)
    l 0 = min (counts x 0) b.K ∧ l 1 = 0 ∧ l 2 = 0 ∧ l 3 = b.K-counts x 0 := by
  rw [topK_counts other other_injective]
  simp only [byRank,sum_filter,Fin.sum_univ_four]
  norm_num [other]
  omega

theorem actual_eq (x : Pop 4 b) (hc : b.K-counts x 0 ≤ counts x 3) :
    actual x (topK other x) = auxiliary b (counts x 0) (counts x 3) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := actions_other x hc
  rw [actual,stage,Trials.step_test stochastic,draws_eq (move_feasible x _),h₀,h₁,h₂,h₃,
    auxiliary,costToGo,firstC,min_eq_right hc,zero_add,Nat.cast_zero,add_zero,
    show counts x 0 - min (counts x 0) b.K = counts x 0-b.K by omega]
  rfl

theorem bias_bound {n : ℕ} (hn : n ≤ b.N) :
    |biasN b n - biasN b 0| ≤ b.N * lip :=
  ((slope_bias b).from_zero hn).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) lip_pos.le)

theorem cost_lower (x : Pop 4 b) :
    biasN b 0 - b.N * lip ≤ auxiliary b (counts x 0) (counts x 3) := by
  have hn := counts_le x 0
  have hc := counts_pair_le (show (0:State 4) ≠ 3 by decide) x
  have hk := b.lt
  let n := counts x 0
  let h := b.K-n
  have he : n+h+(b.N-n-h) = b.N := by unfold h n; omega
  have hb : Bounded b.N (firstC n h (b.N-n-h) (counts x 3)) := by
    have hh : Bounded (n+h+(b.N-n-h)) (firstC n h (b.N-n-h) (counts x 3)) := by
      apply first_bound
      unfold n h
      omega
    rwa [he] at hh
  have ht : biasN b 0 - b.N * lip ≤ costToGo b n (counts x 3) h := by
    refine (hb.const _).symm.trans_le (hb.mono fun i hi => ?_)
    linarith only [(abs_le.mp (bias_bound hi)).1]
  exact ht.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem actual_upper (x : Pop 4 b) (a : Move b) :
    actual x a ≤ 2*b.N + (biasN b 0 + b.N * lip) := by
  unfold actual
  apply add_le_add
  · have hl := (move_feasible x a).2.1 2
    rw [stage,two_mul]
    exact add_le_add (by exact_mod_cast (Nat.sub_le ..).trans (counts_le x 0))
      (by exact_mod_cast hl.trans (counts_le x 2))
  · refine le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
      (Arm.step_nonneg stochastic x a y)) (Arm.step_const stochastic x a _).le
    linarith only [(abs_le.mp (bias_bound (counts_le y 0))).2]

theorem other_upper (v : Past 4 b) (x : Pop 4 b) :
    discrepancy (priority other) v x ≤
      base b (counts x 0) (counts x 3) + (5*b.N)*failure x := by
  rw [discrepancy,priority,pmf_pure,base,failure]
  split
  · have h := actual_upper x (topK other x)
    have hl := cost_lower x
    norm_num [lip,d1] at h hl
    linarith [b.N_real]
  · rename_i he
    rw [actual_eq x (not_lt.mp he),mul_zero,add_zero]

end Support.Coins
end Whittle
