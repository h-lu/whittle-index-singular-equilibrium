/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FiniteLaw

/-! # Empirical state-action pairs under arbitrary causal policies -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support
variable {d : ℕ} {b : Budget} {D : Arm d}

abbrev Pair (d : ℕ) := Counts d × Counts d

def executed (x : Pop d b) (a : Move b) : Pair d := (counts x, activeCounts x a)

theorem executed_mem (x : Pop d b) (a : Move b) : executed x a ∈ pairSet d b :=
  mem_pairSet.mpr (move_feasible x a)

def pairMean (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ) (f : Pair d → ℝ) : ℝ :=
  D.expect π ι n (fun h x => ∑ a, (π h x a).toReal * f (executed x a))

theorem pairMean_eq (D : Arm d) (π : Policy d b) (ι : Initial d b)
    (n : ℕ) (f : Pair d → ℝ) :
    pairMean D π ι n f =
      ∑ z ∈ pairSet d b, (D.expect π ι n fun h x =>
        ∑ u, if executed x u = z then (π h x u).toReal else 0) * f z := by
  let p := fun z h x => ∑ u, if executed x u = z then (π h x u).toReal else 0
  have he : (fun h x => ∑ a, (π h x a).toReal * f (executed x a)) =
      fun h x => ∑ z ∈ pairSet d b, p z h x * f z := by
    funext h x
    simp only [p, sum_mul, ite_mul, zero_mul]
    rw [sum_comm (s := pairSet d b)]
    symm
    exact sum_congr rfl fun a _ =>
      sum_ite_eq_of_mem _ _ (fun z => (π h x a).toReal * f z) (executed_mem _ _)
  rw [pairMean, he, D.expect_sum π ι n (pairSet d b) (fun z h x => p z h x * f z)]
  simp_rw [Arm.expect_mul]
  rfl

theorem count_test (D : Arm d) (π : Policy d b) (ι : Initial d b)
    (n : ℕ) (f : Pair d → ℝ) :
    ∑ z ∈ pairSet d b, countEmpirical D π ι n z * f z =
      (∑ k ∈ range n, pairMean D π ι k f) / n := by
  simp_rw [pairMean_eq]
  rw [sum_comm (s := range n), sum_div (pairSet d b)]
  simp only [countEmpirical, executed, div_mul_eq_mul_div, sum_mul]
  rfl

theorem count_reward (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ) :
    D.cesaro π ι n =
      ∑ z ∈ pairSet d b, countEmpirical D π ι n z * countReward D b z.1 z.2 := by
  rw [count_test D π ι n (fun z => countReward D b z.1 z.2)]
  simp only [Arm.cesaro, Arm.meanReward, Grouped.reward_eq, pairMean, executed]

theorem count_total (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b) (n : ℕ) :
    ∑ z ∈ pairSet d b, countEmpirical D π ι n z = (n : ℝ) / n := by
  have he := count_test D π ι n (fun _ => 1)
  simpa only [mul_one, pairMean, pmf_total, Arm.expect_const hD, sum_const, card_range,
    nsmul_eq_mul] using he

theorem count_nonneg (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b)
    (n : ℕ) (z : Pair d) : 0 ≤ countEmpirical D π ι n z := by
  refine div_nonneg (sum_nonneg fun k _ => ?_) (by positivity)
  conv_lhs => rw [← Arm.expect_const hD π ι k 0]
  exact Arm.expect_mono hD π ι k fun _ _ =>
    sum_nonneg fun u _ => ite_nonneg ENNReal.toReal_nonneg le_rfl

theorem count_zero (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b)
    (n : ℕ) {z : Pair d} (hz : z ∉ pairSet d b) : countEmpirical D π ι n z = 0 := by
  have h (x : Pop d b) (a : Move b) : (counts x, activeCounts x a) ≠ z :=
    fun he => hz (he ▸ executed_mem x a)
  simp [countEmpirical, h, Arm.expect_const hD]

theorem count_bounds (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b) (n : ℕ) :
    countEmpirical D π ι n ∈ Set.Icc (0 : Pair d → ℝ) 1 := by
  refine ⟨count_nonneg hD π ι n, fun z => ?_⟩
  by_cases hz : z ∈ pairSet d b
  · refine (single_le_sum (f := countEmpirical D π ι n)
      (fun z _ => count_nonneg hD π ι n z) hz).trans ?_
    rw [count_total hD]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  · simp [count_zero hD π ι n hz]

def observe (D : Arm d) (π : Policy d b) (ι : Initial d b)
    (g : Counts d → ℝ) (n : ℕ) : ℝ :=
  D.expect π ι n (fun _ x => g (counts x))

def countNext (D : Arm d) (b : Budget) (g : Counts d → ℝ) (z : Pair d) :=
  ∑ k ∈ countSet d b, D.countStep z.1 z.2 k * g k

theorem countNext_eq (D : Arm d) (g : Counts d → ℝ) (x : Pop d b) (a : Move b) :
    countNext D b g (executed x a) = ∑ y, D.step x a y * g (counts y) := by
  rw [countNext, executed, D.count_test (move_feasible x a) g]
  exact (D.step_draw_test x a g).symm

theorem mean_observe (D : Arm d) (π : Policy d b) (ι : Initial d b)
    (g : Counts d → ℝ) (n : ℕ) :
    pairMean D π ι n (fun z => g z.1) = observe D π ι g n := by
  simp_rw [pairMean, executed, pmf_const, observe]

theorem mean_next (D : Arm d) (π : Policy d b) (ι : Initial d b)
    (g : Counts d → ℝ) (n : ℕ) :
    pairMean D π ι n (countNext D b g) = observe D π ι g (n+1) := by
  simp_rw [pairMean, countNext_eq, observe, Arm.expect_succ]

theorem flow (D : Arm d) (π : Policy d b) (ι : Initial d b)
    (g : Counts d → ℝ) (n : ℕ) :
    ∑ z ∈ pairSet d b, countEmpirical D π ι n z * (g z.1 - countNext D b g z) =
    (observe D π ι g 0 - observe D π ι g n) / n := by
  simp only [mul_sub, sum_sub_distrib]
  rw [count_test D π ι n (fun z => g z.1), count_test, ← sub_div, ← sum_sub_distrib]
  simp_rw [mean_next, mean_observe]
  rw [sum_range_sub']

end Support
end Whittle
