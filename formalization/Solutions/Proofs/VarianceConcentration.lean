/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VarianceCenter
public import Solutions.Proofs.ScaledCounts

/-! # Two successive conditional deviations bound the exceptional event for every causal policy -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Variance Finset Concentration
open Real (exp exp_pos exp_le_exp)
namespace Support.Coins
variable {b : Budget}

def exponent := rate 4 * (1/100)^2
theorem exponent_pos : 0 < exponent := mul_pos (rate_pos (by decide)) (by norm_num)

def rare (x : Pop 4 b) : ℝ := if statistic x < cut.q-1/100 then 1 else 0

theorem tail (x : Pop 4 b) (a : Move b) (g : Pop 4 b → ℝ) (hg : ∀ y, g y ≤ 1)
    (hz : ∀ y, ‖proportions b (counts y)-center arm x a‖ < 1/100 → g y = 0) :
    ∑ y, arm.step x a y * g y ≤ bound 4 * exp (-exponent * b.N) := by
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),sum_mul]
  refine le_trans (sum_le_sum fun y _ => ?_) (step_bound stochastic x a)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Arm.step_nonneg stochastic x a y)
  rcases lt_or_ge ‖proportions b (counts y)-center arm x a‖ (1/100) with h|h
  · rw [hz y h,zero_mul]
    exact (exp_pos _).le
  refine (mul_le_of_le_one_left (exp_pos _).le (hg y)).trans (exp_le_exp.mpr ?_)
  rw [exponent,mul_right_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h _)
    (mul_nonneg (rate_pos (by decide)).le b.N_real.le)

theorem expected_next (π : Policy 4 b) (ι : Initial 4 b) (k : ℕ) {f g : Pop 4 b → ℝ}
    (h : ∀ x a, ∑ y, arm.step x a y * f y ≤ g x) :
    arm.expect π ι (k+1) (fun _ x => f x) ≤ arm.expect π ι k (fun _ x => g x) := by
  rw [Arm.expect_succ]
  exact Arm.expect_mono stochastic π ι k fun _ x => pmf_le _ fun a _ => h x a

theorem rare_mean (π : Policy 4 b) (ι : Initial 4 b) (k : ℕ) :
    arm.expect π ι (k+1) (fun _ x => rare x) ≤ bound 4 * exp (-exponent * b.N) := by
  refine (expected_next π ι k ?_).trans_eq (Arm.expect_const stochastic π ι k _)
  intro x a
  apply tail
  · intro y; unfold rare; split <;> norm_num
  · intro y hy
    exact ite_eq_right (not_lt.mpr (eta_near x a y hy))

theorem failure_le (x : Pop 4 b) : failure x ≤ 1 := by unfold failure; split <;> norm_num

theorem failure_step (ha : b.alpha ≤ cut.q+1/100) (x : Pop 4 b) (a : Move b) :
    ∑ y, arm.step x a y * failure y ≤ rare x + bound 4 * exp (-exponent * b.N) := by
  unfold rare
  split
  next h =>
    have hp : 0 < bound 4 := bound_pos (by decide)
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (failure_le y)
      (Arm.step_nonneg stochastic x a y)).trans_eq (Arm.step_const stochastic x a _)
  next h =>
    rw [zero_add]
    exact tail x a failure failure_le fun y hy =>
      ite_eq_right (not_lt.mpr (enough x a y ha (not_lt.mp h) hy))

theorem failure_two (ha : b.alpha ≤ cut.q+1/100) (π : Policy 4 b) (ι : Initial 4 b) (k : ℕ) :
    arm.expect π ι (k+2) (fun _ x => failure x) ≤ 2*bound 4 * exp (-exponent * b.N) := by
  refine (expected_next π ι (k+1) (g := fun x => rare x + bound 4 * exp (-exponent * b.N))
    (failure_step ha)).trans ?_
  rw [Arm.expect_add,Arm.expect_const stochastic,two_mul,add_mul]
  exact add_le_add (rare_mean π ι k) le_rfl

end Support.Coins
end Whittle
