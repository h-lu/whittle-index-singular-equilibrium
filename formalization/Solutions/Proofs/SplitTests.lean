/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinBounds
public import Solutions.Proofs.CountStep

/-! # Conditional binomial averages for arbitrary tests, including null events -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Trials
variable {d : ℕ} {b : Budget} {D : Arm d} {i j : State d} {p : ℝ}

theorem counts_le (y : Pop d b) (i : State d) : counts y i ≤ b.N := by
  unfold counts
  exact le_trans (card_filter_le ..) (by simp)

theorem counts_pair_le (hne : i ≠ j) (y : Pop d b) : counts y i + counts y j ≤ b.N := by
  have h : ∑ r ∈ ({i,j} : Finset (State d)), counts y r ≤ ∑ r, counts y r :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  rw [sum_pair hne,show ∑ r, counts y r = b.N from counts_valid y] at h
  exact h

namespace Arm

theorem split_cond_test (hD : D.Stochastic) (hne : i ≠ j)
    (hp : ∀ a k, D.P a k j = p * (1-D.P a k i)) (x : Pop d b) (a : Move b)
    (k : ℕ) (f : ℕ → ℝ) :
    ∑ y, (if counts y i = k then D.step x a y * f (counts y j) else 0) =
      (∑ y, if counts y i = k then D.step x a y else 0) * bin (b.N-k) p f := by
  rw [bin_sum,mul_sum]
  simp_rw [← mul_assoc _ _ (f _),← split_step hD hne hp x a k,sum_mul]
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : counts y i = k
  · have hl : counts y j ∈ range (b.N-k+1) := mem_range.mpr (by
      have := counts_pair_le hne y
      omega)
    simp only [he,ite_true,true_and,ite_mul,zero_mul,sum_ite_eq,hl]
  · simp [he]

theorem split_test (hD : D.Stochastic) (hne : i ≠ j)
    (hp : ∀ a k, D.P a k j = p * (1-D.P a k i)) (x : Pop d b) (a : Move b)
    (F : ℕ → ℕ → ℝ) :
    ∑ y, D.step x a y * F (counts y i) (counts y j) =
      ∑ y, D.step x a y * bin (b.N-counts y i) p (F (counts y i)) := by
  have H := sum_congr (s₁ := range (b.N+1)) rfl (fun k _ =>
    split_cond_test hD hne hp x a k (F k))
  simp_rw [sum_mul,ite_mul,zero_mul] at H
  rw [sum_comm,sum_comm (s := range _)] at H
  have hm (y : Pop d b) : counts y i ∈ range (b.N+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (counts_le y i))
  simpa only [sum_ite_eq,hm,ite_true] using H

end Arm
end Whittle
