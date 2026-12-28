/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Population
public import Whittle.Support.Finite

/-! # Labeled moves, feasible counts and allocation in priority order (§2) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {b : Budget}

theorem counts_valid (x : Pop d b) : ValidCounts b (counts x) := by
  simp [ValidCounts, counts, sum_card_fiberwise_eq_card_filter]

theorem move_feasible (x : Pop d b) (a : Move b) :
    Feasible b (counts x) (activeCounts x a) := by
  refine ⟨counts_valid x, fun i => card_le_card (filter_subset_filter _ (subset_univ _)), ?_⟩
  simp [activeCounts, sum_card_fiberwise_eq_card_filter, a.property]

theorem topK_order (rank : State d → ℕ) (x : Pop d b) :
    ∀ i ∈ (topK rank x).val, ∀ j, j ∉ (topK rank x).val → rank (x i) ≤ rank (x j) := by
  let cmp := fun i j => decide (rank (x i) ≤ rank (x j))
  let s := (List.finRange b.N).mergeSort cmp
  have hs : List.Pairwise (fun i j => cmp i j = true) s := by
    apply List.pairwise_mergeSort
    · simp only [cmp, decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    · intro i j
      simp [cmp, le_total]
  rw [← List.take_append_drop b.K s] at hs
  intro i hi j hj
  change i ∈ (s.take b.K).toFinset at hi
  change j ∉ (s.take b.K).toFinset at hj
  rw [List.mem_toFinset] at hi hj
  have hj' : j ∈ s := (List.mergeSort_perm _ cmp).mem_iff.mpr (List.mem_finRange _)
  rw [← List.take_append_drop b.K s, List.mem_append] at hj'
  exact of_decide_eq_true ((List.pairwise_append.mp hs).2.2 i hi j (hj'.resolve_left hj))

theorem priority_respects (rank : State d → ℕ) : Respects rank (priority rank : Policy d b) := by
  intro h x a ha
  have he : a = topK rank x := by simpa [priority] using ha
  rw [he]
  exact topK_order _ _

theorem active_eq_of_order (rank : State d → ℕ) (hr : Function.Injective rank)
    {x : Pop d b} {a : Move b}
    (ha : ∀ i ∈ a.val, ∀ j, j ∉ a.val → rank (x i) ≤ rank (x j)) :
    activeCounts x a = byRank b rank (counts x) := by
  have hf := move_feasible x a
  have sat : ∀ i k, rank i < rank k → 0 < activeCounts x a k →
      activeCounts x a i = counts x i := by
    intro i k hik hk
    obtain ⟨j,hj⟩ := card_pos.mp hk
    obtain ⟨hj,hjk⟩ := mem_filter.mp hj
    apply congrArg card
    apply Subset.antisymm (filter_subset_filter _ (subset_univ _))
    intro u hu
    obtain ⟨_,hui⟩ := mem_filter.mp hu
    refine mem_filter.mpr ⟨?_,hui⟩
    by_contra hn
    have h := ha j hj u hn
    rw [hjk, hui] at h
    exact hik.not_ge h
  funext i
  let H := univ.filter (fun k => rank k < rank i)
  have e : b.K = (∑ k ∈ H, activeCounts x a k) + activeCounts x a i +
      ∑ k ∈ univ.filter (fun k => rank i < rank k), activeCounts x a k := by
    rw [← hf.2.2]
    conv_rhs =>
      arg 1
      arg 2
      rw [show activeCounts x a i = ∑ k, if i = k then activeCounts x a k else 0 by simp]
    unfold H
    rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy (rank j) (rank i) with h|h|h
    · have hn : i ≠ j := fun eq => by subst j; exact (lt_irrefl _ h)
      simp [h, hn, h.not_gt]
    · obtain rfl := hr h
      simp
    · have hn : i ≠ j := fun eq => by subst j; exact (lt_irrefl _ h)
      simp [h, hn, h.not_gt]
  have upper : ∑ k ∈ H, activeCounts x a k ≤ ∑ k ∈ H, counts x k :=
    sum_le_sum fun k _ => hf.2.1 k
  have bound := hf.2.1 i
  change activeCounts x a i = min (counts x i) (b.K - ∑ k ∈ H, counts x k)
  have hz : activeCounts x a i < counts x i →
      (∑ k ∈ univ.filter (fun k => rank i < rank k), activeCounts x a k) = 0 := by
    intro hi
    refine sum_eq_zero fun k hk => Nat.eq_zero_of_not_pos fun hp => ?_
    exact hi.ne (sat _ _ (mem_filter.mp hk).2 hp)
  have he : 0 < activeCounts x a i →
      (∑ k ∈ H, activeCounts x a k) = ∑ k ∈ H, counts x k := by
    intro hi
    exact sum_congr rfl fun k hk => sat k i (mem_filter.mp hk).2 hi
  omega

theorem topK_counts (rank : State d → ℕ) (hr : Function.Injective rank)
    (x : Pop d b) : activeCounts x (topK rank x) = byRank b rank (counts x) :=
  active_eq_of_order rank hr (topK_order _ _)

theorem wip_counts (x : Pop d b) : activeCounts x (topK Fin.val x) = wCounts b (counts x) :=
  topK_counts _ Fin.val_injective x

end Whittle
