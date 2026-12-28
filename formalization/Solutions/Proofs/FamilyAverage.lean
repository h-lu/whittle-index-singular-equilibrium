/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyHorizon
public import Solutions.Proofs.FamilyNecessity
public import Solutions.Proofs.SlackLimit
public import Solutions.Proofs.ChangeMass

/-! # From the comparison with an arbitrary initial split to optimal expected average reward -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Support.Boundary
namespace Family
variable {lam χ : ℝ} {b : Budget}

def stage (χ : ℝ) (x : Pop 3 b) (u : Move b) : ℝ :=
  ((counts x 0-activeCounts x u 0 : ℕ) : ℝ) + χ * activeCounts x u 2

theorem parameters.isSlack (h : parameters lam χ) (b : Budget) :
    (arm lam χ).IsSlack 0 (stage (b := b) χ) := by
  intro x u
  rw [h.singular.slack_cost h.standard h.zero_price,h.cost]
  simp [dot,Fin.sum_univ_three,Cut.changed,threshold,fraction,groupSize,executed,stage]
  ring

theorem parameters.total (h : parameters lam χ) (π : Policy 3 b) (ι : Initial 3 b) (n : ℕ) :
    (arm lam χ).timeCost (stage χ) π ι n =
      (arm lam χ).expect π ι n (fun v _ => totalSlack χ v) / n := by
  unfold Arm.timeCost
  congr 1
  induction n with
  | zero => simp [Arm.expect,Arm.run,totalSlack]
  | succ n ih =>
    rw [sum_range_succ,ih,Arm.expect_succ,← Arm.expect_add]
    apply congrArg
    funext v x
    simp only [stage,slack_cons,Arm.step_const h.stochastic,mul_add,sum_add_distrib,pmf_const]
    rw [add_comm]

theorem Safe.optimal (s : Safe lam χ) (b : Budget) (ι : Initial 3 b) :
    (arm lam χ).wValue b ι = (arm lam χ).hard b ι := by
  symm
  apply Arm.hard_eq_of_max
  intro π
  have h := s.param
  have H : ∀ᶠ n in atTop, (arm lam χ).timeCost (stage χ) wip ι n ≤
      (arm lam χ).timeCost (stage χ) π ι n :=
    Eventually.of_forall fun n => by
      rw [h.total,h.total]
      exact div_le_div_of_nonneg_right (s.finite b ι π n) (Nat.cast_nonneg _)
  have hle := liminf_le_liminf H (Arm.timeCost_bounded h.stochastic _ _ _).2
    (Arm.timeCost_bounded h.stochastic _ _ _).1.isCoboundedUnder_ge
  rw [(h.isSlack b).limit h.stochastic,(h.isSlack b).limit h.stochastic] at hle
  exact (sub_le_sub_iff_left _).mp ((mul_le_mul_iff_right₀ b.N_real).mp hle)

end Family
end Whittle
