/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ResetArm
public import Solutions.Proofs.Priority

/-! # Stagewise comparison over the full policy class and the fair count law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Reset
open Finset
variable {b : Budget}

theorem reward_eq (x : Pop 2 b) (a : Move b) :
    arm.reward x a = (activeCounts x a 0 : ℝ) / b.N := by
  unfold Arm.reward activeCounts
  congr 1
  rw [← sum_boole (R := ℝ)]
  conv_rhs =>
    arg 1
    rw [show a.val = univ.filter (· ∈ a.val) by ext; simp]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ a.val
  · have h : act a i = true := by simp [act, hi]
    rw [ite_eq_left hi, h]
    generalize x i = j
    fin_cases j <;> simp [arm]
  · simp [arm, act, hi]

theorem reward_top (x : Pop 2 b) :
    arm.reward x (topK Fin.val x) = (min (counts x 0) b.K : ℕ) / (b.N : ℝ) := by
  rw [reward_eq, wip_counts]
  simp [wCounts, byRank]

theorem reward_le (x : Pop 2 b) (a : Move b) :
    arm.reward x a ≤ arm.reward x (topK Fin.val x) := by
  rw [reward_eq, reward_top]
  apply div_le_div_of_nonneg_right _ b.N_real.le
  apply Nat.cast_le.mpr
  exact le_min ((move_feasible x a).2.1 0)
    ((card_filter_le ..).trans_eq a.property)

theorem reset_step (x : Pop 2 b) (a : Move b) (y : Pop 2 b) :
    arm.step x a y = (1/2 : ℝ)^b.N := by
  simp [Arm.step, arm]

theorem reset_after (π : Policy 2 b) (ι : Initial 2 b) (n : ℕ) (g : Pop 2 b → ℝ) :
    arm.expect π ι (n+1) (fun _ x => g x) = ∑ y, (1/2 : ℝ)^b.N * g y := by
  rw [Arm.expect_succ]
  simp_rw [reset_step, pmf_const, Arm.expect_const stochastic]

theorem same_observation (π : Policy 2 b) (ι : Initial 2 b) (n : ℕ) (g : Pop 2 b → ℝ) :
    arm.expect π ι n (fun _ x => g x) = arm.expect wip ι n (fun _ x => g x) := by
  cases n with
  | zero => rfl
  | succ n => rw [reset_after, reset_after]

theorem mean_top (ι : Initial 2 b) (n : ℕ) :
    arm.meanReward wip ι n =
      arm.expect wip ι n (fun _ x => arm.reward x (topK Fin.val x)) := by
  simp_rw [Arm.meanReward, wip, priority, pmf_pure]

theorem stage (b : Budget) (ι : Initial 2 b) (π : Policy 2 b) (n : ℕ) :
    arm.meanReward π ι n ≤ arm.meanReward wip ι n := by
  rw [mean_top, ← same_observation π ι n (fun x => arm.reward x (topK Fin.val x))]
  exact Arm.expect_mono stochastic π ι n fun _ x => pmf_le _ fun a _ => reward_le x a

theorem hard_eq (b : Budget) (ι : Initial 2 b) : arm.hard b ι = arm.wValue b ι :=
  Arm.hard_eq_of_max wip ι fun π => Arm.upper_mono stochastic (stage b ι π)

/-- A two-state labeling is equivalent to the subset of high labels. -/
def highSet (b : Budget) : Pop 2 b ≃ Finset (Fin b.N) where
  toFun x := univ.filter (fun i => x i = 0)
  invFun s i := if i ∈ s then 0 else 1
  left_inv x := by
    funext i
    simp only [mem_filter, mem_univ, true_and]
    generalize x i = j
    fin_cases j <;> decide
  right_inv s := by
    ext i
    simp

theorem binomial_count (b : Budget) (g : ℕ → ℝ) :
    ∑ y : Pop 2 b, (1/2 : ℝ)^b.N * g (counts y 0) =
    ∫ k, g k ∂binomial b.N half := by
  rw [integral_binomial,
    Fintype.sum_equiv (highSet b) (fun y => (1/2 : ℝ)^b.N * g (counts y 0)) (fun s => (1/2 : ℝ)^b.N * g s.card) (fun _ => rfl)]
  have h := sum_powerset_apply_card (fun k => (1/2 : ℝ)^b.N * g k)
    (x := (univ : Finset (Fin b.N)))
  simp only [powerset_univ, card_univ, Fintype.card_fin, Nat.range_succ_eq_Iic] at h
  rw [h]
  apply sum_congr rfl
  intro k hk
  rw [show (half : ℝ) = 1/2 from rfl, show (1:ℝ) - 1/2 = 1/2 by norm_num,
      mul_assoc _ ((1/2 : ℝ)^k), ← pow_add, Nat.add_sub_of_le (mem_Iic.mp hk),
      smul_eq_mul, nsmul_eq_mul]
  ring

theorem mean_after (ι : Initial 2 b) (n : ℕ) :
    arm.meanReward wip ι (n+1) = b.alpha - shortfall b := by
  rw [mean_top, reset_after]
  have he : ∀ y : Pop 2 b, arm.reward y (topK Fin.val y) =
      b.alpha - max ((b.K : ℝ) - counts y 0) 0 / (b.N : ℝ) := by
    intro y
    rw [reward_top, Budget.alpha, ← sub_div, Nat.cast_min]
    congr 1
    rcases le_total (counts y 0 : ℝ) b.K with hl|hl
    · rw [min_eq_left hl, max_eq_left (sub_nonneg.mpr hl)]; ring
    · rw [min_eq_right hl, max_eq_right (sub_nonpos.mpr hl), sub_zero]
  simp_rw [he]
  rw [binomial_count b (fun k => b.alpha - max ((b.K : ℝ) - k) 0 / (b.N : ℝ)),
    integral_sub (integrable_binomial _) (integrable_binomial _),
    integral_const, probReal_univ, one_smul, integral_div]
  rfl

theorem wip_value (b : Budget) (ι : Initial 2 b) :
    arm.wValue b ι = b.alpha - shortfall b := by
  apply Arm.upper_of_limit
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain _|n := n
  · omega
  exact (mean_after ι n).symm

theorem losses (b : Budget) (ι : Initial 2 b) :
    arm.gain b ι = 0 ∧
      (b.alpha = cut.q → arm.lossW b ι = shortfall b ∧ arm.lossOpt b ι = shortfall b) := by
  rw [Arm.gain, hard_eq, sub_self]
  refine ⟨rfl, fun h => ?_⟩
  rw [Arm.lossW, Arm.lossOpt, hard_eq, wip_value, h, value]
  norm_num [cut, ratio, natReal]

end Reset
end Whittle
