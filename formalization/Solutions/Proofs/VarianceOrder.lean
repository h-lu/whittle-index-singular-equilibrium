/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VarianceConcentration

/-! # Uniform windows including small populations and the average slack of order 1,4,2,3 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Variance Finset Concentration
open Real (exp exp_pos exp_le_exp)
namespace Support.Coins
variable {b : Budget} {R : ℝ}

def constant (R : ℝ) := 2 * bound 4 + exp (rate 4 * R^2)

theorem constant_pos (R : ℝ) : 0 < constant R := by
  have hp : 0 < bound 4 := bound_pos (by decide)
  unfold constant
  positivity

theorem small_window (hw : window cut.q R b) (ha : cut.q+1/100 < b.alpha) :
    1 ≤ constant R * exp (-exponent * b.N) := by
  have hu := mul_le_mul_of_nonneg_left ((le_abs_self (b.beta cut.q)).trans hw) b.t_pos.le
  rw [b.t_mul_beta] at hu
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100)
    (by linarith : 1/100 ≤ b.t*R) 2
  rw [mul_pow,b.t_sq,inv_mul_eq_div,le_div_iff₀ b.N_real] at hs
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul,constant]
  refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (bound_pos (by decide)).le)
    (exp_le_exp.mpr ?_)
  rw [exponent,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (rate_pos (by decide)).le

theorem failure_window (hw : window cut.q R b) (π : Policy 4 b) (ι : Initial 4 b)
    (k : ℕ) (hk : 2 ≤ k) :
    arm.expect π ι k (fun _ x => failure x) ≤ constant R * exp (-exponent * b.N) := by
  rcases le_or_gt b.alpha (cut.q+1/100) with ha|ha
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (failure_two ha π ι n).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (exp_pos _).le) (exp_pos _).le)
  · refine le_trans ?_ (small_window hw ha)
    exact (Arm.expect_mono stochastic π ι k fun _ x => failure_le x).trans_eq
      (Arm.expect_const stochastic π ι k _)

theorem priority_error (hw : window cut.q R b) (ι : Initial 4 b) (k : ℕ) (hk : 2 ≤ k) :
    errorAt (priority other) ι k ≤ 5*constant R*b.N*exp (-exponent * b.N) := by
  refine (Arm.expect_mono stochastic (priority other) ι k other_upper).trans ?_
  rw [Arm.expect_add,base_zero _ _ (by omega),zero_add]
  simp_rw [mul_comm (5*(b.N:ℝ)) (failure _)]
  rw [Arm.expect_mul]
  exact (mul_le_mul_of_nonneg_right (failure_window hw (priority other) ι k hk)
    (by positivity : 0 ≤ 5*(b.N:ℝ))).trans_eq (by ring)

end Support.Coins

open Support.Coins in
theorem Proofs.order : OrderGoal := by
  refine ⟨other_injective,fun R _ => ⟨exponent,5 * constant R,exponent_pos,
    mul_pos (by norm_num) (constant_pos R),?_⟩⟩
  intro b hw ι
  refine ⟨upper _ ι (priority_error hw ι),fun π k hk => ?_⟩
  exact (failure_window hw π ι k hk).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (constant_pos R).le (by norm_num)) (exp_pos _).le)

end Whittle
