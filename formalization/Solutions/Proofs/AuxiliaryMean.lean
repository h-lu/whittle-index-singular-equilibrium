/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VarianceConditional

/-! # Expected discrepancies telescope at every horizon, with a bounded two-end correction -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Variance Finset
namespace Support.Coins
variable {b : Budget} (π : Policy 4 b) (ι : Initial 4 b)

def errorAt (k : ℕ) := arm.expect π ι k (discrepancy π)
def potential (k : ℕ) := arm.expect π ι k (fun _ x => biasN b (counts x 0))

theorem error_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ errorAt π ι k :=
  (base_zero π ι hk).symm.trans_le (Arm.expect_mono stochastic π ι k (base_le π))

theorem error_eq (k : ℕ) :
    errorAt π ι k = (arm.expect π ι k fun h x => ∑ a, (π h x a).toReal * stage x a)
      - JN b + (potential π ι (k+1) - potential π ι k) := by
  rw [errorAt,potential,potential,Arm.expect_succ]
  unfold discrepancy actual
  simp only [mul_add,sum_add_distrib]
  rw [Arm.expect_sub,Arm.expect_add,Arm.expect_add,Arm.expect_const stochastic]
  ring

theorem total_eq {n : ℕ} (hn : 0 < n) :
    total π ι n = JN b + ((∑ k ∈ range n, errorAt π ι k) -
      (potential π ι n - potential π ι 0)) / n := by
  have he : (n:ℝ) ≠ 0 := by positivity
  simp only [total,error_eq,sum_add_distrib,sum_sub_distrib (s := range n)
    (g := fun _ => JN b),sum_range_sub (potential π ι),sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

theorem potential_bound (b : Budget) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (π : Policy 4 b) (ι : Initial 4 b) (k : ℕ),
      |potential π ι k - potential π ι 0| ≤ A := by
  let f := fun x : Pop 4 b => biasN b (counts x 0)
  have he (π : Policy 4 b) (ι : Initial 4 b) (k) : |potential π ι k| ≤ ‖f‖ :=
    Arm.expect_abs stochastic π ι k (g := fun _ x => f x)
      fun _ x => (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm f x)
  exact ⟨‖f‖+‖f‖,by positivity,fun π ι k =>
    (abs_sub _ _).trans (add_le_add (he π ι k) (he π ι 0))⟩

theorem total_bounded :
    IsBoundedUnder (· ≤ ·) atTop (total π ι) ∧ IsBoundedUnder (· ≥ ·) atTop (total π ι) :=
  Arm.timeCost_bounded stochastic stage π ι

end Support.Coins
end Whittle
