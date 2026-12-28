/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VarianceAction
public import Solutions.Proofs.SlackLimit

/-! # A zero-mean split discrepancy conditionally on the past and the high count -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Variance Finset
namespace Support.Coins
variable {b : Budget}

def base (b : Budget) (n c : ℕ) := auxiliary b n c - (JN b + biasN b n)

def discrepancy (π : Policy 4 b) (h : Past 4 b) (x : Pop 4 b) :=
  (∑ a, (π h x a).toReal * actual x a) - (JN b + biasN b (counts x 0))

theorem base_mean {n : ℕ} (hn : n ≤ b.N) : bin (b.N-n) tau (base b n) = 0 := by
  have he : bin (b.N-n) tau (fun c => costToGo b n c (b.K-n)) = QN b (biasN b) n := by
    rw [QN_eq hn,aux,avg_randomize]
    rfl
  have hh : base b n = fun c => costToGo b n c (b.K-n) - QN b (biasN b) n := by
    funext c
    rw [base,auxiliary,poisson hn]
    ring
  rw [hh,← bin_sub (g := fun _ => QN b (biasN b) n),bin_const _ tau_mem,he,sub_self]

theorem base_le (π : Policy 4 b) (h : Past 4 b) (x : Pop 4 b) :
    base b (counts x 0) (counts x 3) ≤ discrepancy π h x :=
  sub_le_sub (le_pmf (π h x) fun a _ => best x a) le_rfl

theorem base_step (x : Pop 4 b) (a : Move b) :
    ∑ y, arm.step x a y * base b (counts y 0) (counts y 3) = 0 := by
  rw [Arm.split_test stochastic (show (0:State 4) ≠ 3 by decide) split_row x a (base b)]
  exact sum_eq_zero fun y _ => by rw [base_mean (counts_le y 0),mul_zero]

theorem base_zero (π : Policy 4 b) (ι : Initial 4 b) {k : ℕ} (hk : 1 ≤ k) :
    arm.expect π ι k (fun _ x => base b (counts x 0) (counts x 3)) = 0 := by
  obtain _|k := k
  · omega
  rw [Arm.expect_succ]
  simp only [base_step,pmf_const,Arm.expect_const stochastic]

theorem conditional (π : Policy 4 b) (ι : Initial 4 b) {k : ℕ} (hk : 1 ≤ k)
    (hist : Past 4 b) (n : ℕ) :
    0 ≤ arm.expect π ι k (fun h x =>
      if h = hist ∧ counts x 0 = n then
        (∑ a, (π h x a).toReal * actual x a) - (JN b + biasN b n) else 0) := by
  obtain _|k := k
  · omega
  rw [Arm.expect_succ]
  refine (Arm.expect_const stochastic π ι k 0).symm.trans_le
    (Arm.expect_mono stochastic π ι k ?_)
  intro v x
  apply le_pmf
  intro a _
  by_cases he : (x,a)::v = hist
  · simp only [he,true_and]
    have hz := Arm.split_cond_test stochastic (show (0:State 4) ≠ 3 by decide)
      split_row x a n (base b n)
    by_cases hn : n ≤ b.N
    · rw [base_mean hn,mul_zero] at hz
      refine hz.symm.trans_le (sum_le_sum fun y _ => ?_)
      split
      · rename_i hy
        have hl := base_le π hist y
        rw [discrepancy,hy] at hl
        exact mul_le_mul_of_nonneg_left hl (Arm.step_nonneg stochastic x a y)
      · simp
    · have hne (y : Pop 4 b) : counts y 0 ≠ n := fun ee => hn (ee ▸ counts_le y 0)
      simp [hne]
  · simp [he]

end Support.Coins
end Whittle
