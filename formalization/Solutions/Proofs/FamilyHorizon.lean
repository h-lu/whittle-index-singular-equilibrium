/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyValues
public import Solutions.Proofs.FamilyCost

/-! # Finite-horizon slack from every past history and every current labeled state -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Support.Boundary
namespace Family
variable {lam χ : ℝ} {b : Budget}

theorem parameters.run_priority (h : parameters lam χ) (n : ℕ) (v : Past 3 b) (x : Pop 3 b) :
    (arm lam χ).run wip (fun h _ => totalSlack χ h) n v x =
      totalSlack χ v + observed lam χ b n (counts x) := by
  induction n generalizing v x with
  | zero => rw [Arm.run,observed,add_zero]
  | succ n ih =>
    rw [Arm.run,wip,priority,pmf_pure]
    simp_rw [show (priority Fin.val : Policy 3 b) = wip from rfl,ih]
    rw [h.continuation,wip_counts,observed]

theorem Safe.run_minimal (s : Safe lam χ) (π : Policy 3 b) (n : ℕ) (v : Past 3 b)
    (x : Pop 3 b) : totalSlack χ v + observed lam χ b n (counts x) ≤
      (arm lam χ).run π (fun h _ => totalSlack χ h) n v x := by
  induction n generalizing v x with
  | zero => rw [Arm.run,observed,add_zero]
  | succ n ih =>
    rw [Arm.run]
    refine le_pmf _ fun u _ => ?_
    calc
      _ ≤ totalSlack χ v + futureSlack lam χ (value lam χ b n) (counts x)
          (activeCounts x u) :=
        add_le_add_right (s.compare (s.differences_value b n) (move_feasible x u)) _
      _ ≤ _ := by
        rw [← s.param.continuation]
        exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _ _)
          (Arm.step_nonneg s.param.stochastic x u y)

theorem Safe.finite (s : Safe lam χ) (b : Budget) (ι : Initial 3 b) (π : Policy 3 b) (n : ℕ) :
    (arm lam χ).expect wip ι n (fun h _ => totalSlack χ h) ≤
      (arm lam χ).expect π ι n (fun h _ => totalSlack χ h) := by
  apply pmf_mono
  intro x _
  rw [s.param.run_priority]
  exact s.run_minimal π n [] x

end Family

theorem Proofs.sufficiency : SufficiencyGoal := by
  intro lam χ h hc
  have s : Family.Safe lam χ := ⟨h,hc⟩
  exact ⟨s.d_plus,s.minus_le,s.lam_le,h.cost,s.finite⟩

end Whittle
