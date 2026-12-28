/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SlackCost
public import Solutions.Proofs.ErrorStep

/-! # Mean stage costs of history-dependent policies and the terminal correction at a fixed price -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Arm
variable {d : ℕ} {D : Arm d} {b : Budget}

theorem expect_add (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ)
    {g g' : Past d b → Pop d b → ℝ} :
    D.expect π ι n (fun h x => g h x + g' h x) =
      D.expect π ι n g + D.expect π ι n g' := by
  simp only [expect,run_add,mul_add,sum_add_distrib]

def timeCost (D : Arm d) (c : Pop d b → Move b → ℝ) (π : Policy d b)
    (ι : Initial d b) (n : ℕ) : ℝ :=
  (∑ k ∈ range n, D.expect π ι k fun h x => ∑ a, (π h x a).toReal * c x a) / n

def terminal (D : Arm d) (ν : ℝ) (π : Policy d b) (ι : Initial d b) (n : ℕ) : ℝ :=
  D.expect π ι n fun _ x => dot (proportions b (counts x)) (D.gh ν).2

def IsSlack (D : Arm d) (ν : ℝ) (c : Pop d b → Move b → ℝ) : Prop :=
  ∀ x a, c x a / b.N = slackCost D ν b (executed x a)

variable {c : Pop d b → Move b → ℝ} {ν : ℝ}

theorem IsSlack.step (hc : D.IsSlack ν c) (hD : D.Stochastic) (π : Policy d b)
    (ι : Initial d b) (k : ℕ) :
    (D.expect π ι k fun h x => ∑ a, (π h x a).toReal * c x a) / b.N =
      (D.gh ν).1 + ν*b.alpha - D.meanReward π ι k +
        (D.terminal ν π ι k - D.terminal ν π ι (k+1)) := by
  let g := fun m => dot (proportions b m) (D.gh ν).2
  have h (x : Pop d b) (a : Move b) : c x a / b.N =
      (D.gh ν).1 + ν*b.alpha - D.reward x a + (g (counts x) - ∑ y, D.step x a y * g (counts y)) := by
    rw [hc,slack_cost_identity (z := executed x a) hD (move_feasible x a),countNext_eq,
      Grouped.reward_eq]
    rfl
  rw [div_eq_mul_inv,← expect_mul]
  simp_rw [sum_mul,mul_assoc _ (c _ _),← div_eq_mul_inv,h,mul_add _ (_ - _) (_ - _),
    mul_sub,sum_add_distrib,sum_sub_distrib,pmf_const]
  rw [expect_add,expect_sub,expect_const hD,expect_sub,terminal,terminal,expect_succ]
  rfl

theorem IsSlack.time (hc : D.IsSlack ν c) (hD : D.Stochastic) (π : Policy d b)
    (ι : Initial d b) {n : ℕ} (hn : 0 < n) :
    D.timeCost c π ι n = b.N * ((D.gh ν).1 + ν*b.alpha -
      (D.cesaro π ι n + (D.terminal ν π ι n - D.terminal ν π ι 0)/n)) := by
  rw [mul_comm (b.N:ℝ),← div_eq_iff b.N_real.ne',timeCost,div_right_comm,sum_div]
  simp_rw [hc.step hD π ι]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_range_sub' (D.terminal ν π ι),add_div,sub_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  unfold cesaro
  ring

end Arm
end Whittle
