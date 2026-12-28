/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogDynamics
public import Solutions.Proofs.PriorityMean

/-! # Shortage and reward comparisons for the two priority orders -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Support.Logarithmic
namespace LogArm
variable {b : Budget} {m : Counts 4}

theorem reward_bound (p : V 4) (z : Occupation 4)
    (hp : ∀ i, 0 ≤ z i true) (ht : ∑ i, z i true = cut.q) (he : z 0 true = min (p 0) cut.q) :
    max (shortage p) 0 / 4 ≤ cut.q - arm.payoffLP z ∧
    cut.q - arm.payoffLP z ≤ 3 * max (shortage p) 0 := by
  have hh : max (shortage p) 0 = cut.q - z 0 true := by
    unfold shortage
    rw [he]
    rcases le_total (p 0) cut.q with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h), sub_self]
  rw [hh]
  rw [Fin.sum_univ_four] at ht
  norm_num [Arm.payoffLP,Fin.sum_univ_four,arm]
  constructor <;> linarith [hp 1,hp 2,hp 3]

theorem priority_bound (p : V 4) (hp : simplex p) :
    max (shortage p) 0 / 4 ≤ cut.q - arm.priorityReward cut.q p ∧
    cut.q - arm.priorityReward cut.q p ≤ 3 * max (shortage p) 0 := by
  obtain ⟨i,hi⟩ := straddles_exists hp q_pos.le q_lt.le
  rw [← priority_payoff]
  exact reward_bound _ _ (fun i => priority_pos hp _ i _) (hi.total hp) (m0 p)

theorem other_injective : Function.Injective other := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem other_first (b : Budget) (m : Counts 4) :
    byRank b other m 0 = min (m 0) b.K := by simp [byRank,other]

theorem other_last (hm : ValidCounts b m) :
    byRank b other m 1 = min (m 1) (b.K - (b.N - m 1)) := by
  have he : univ.filter (fun i => other i < other 1) = univ.erase 1 := by
    ext i; fin_cases i <;> decide
  have ht : (∑ i ∈ univ.erase (1 : State 4), m i) + m 1 = b.N :=
    (sum_erase_add _ _ (mem_univ _)).trans hm
  rw [byRank,he,Nat.sub_eq_of_eq_add ht.symm]

theorem other_change (hb : lattice b) (hm : ValidCounts b m) :
    0 < byRank b other m 1 ↔ 1 - cut.q < proportions b m 1 := by
  rw [other_last hm,← hb.alpha,Budget.alpha, proportions,vec_apply]
  have he : 1 - (b.K:ℝ)/b.N = ((b.N:ℝ)-b.K)/b.N := by
    rw [sub_div,div_self b.N_real.ne']
  rw [he,div_lt_div_iff_of_pos_right b.N_real,sub_lt_iff_lt_add']
  have h : (b.N:ℝ) < (b.K:ℝ) + m 1 ↔ b.N < b.K + m 1 := by norm_cast
  rw [h]
  have hk := b.pos
  have := b.lt
  omega

theorem other_reward (hb : lattice b) (hm : ValidCounts b m) :
    cut.q - countReward arm b m (byRank b other m) ≤ 3 * max (shortage (proportions b m)) 0 := by
  rw [← fraction_payoff arm b (m,byRank b other m)]
  refine (reward_bound (proportions b m) (fraction b (m,byRank b other m))
    (fun i => ?_) ?_ ?_).2
  · unfold fraction; positivity
  · exact (fraction_active (z := (m,byRank b other m))
      (hm.byRank_feasible other_injective)).trans hb.alpha
  · simp only [fraction,groupSize,ite_true,other_first,proportions,vec_apply,
      ← hb.alpha,Budget.alpha,Nat.cast_min,min_div_div_right b.N_real.le]

end LogArm

theorem Proofs.alternative : AlternativeGoal :=
  ⟨LogArm.strict,LogArm.other_injective,fun _ hb _ hm =>
    ⟨LogArm.other_change hb hm,LogArm.other_reward hb hm⟩⟩

end Whittle
