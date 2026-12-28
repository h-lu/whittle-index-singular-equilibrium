/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogChance

/-! # Averaging over unobserved labels in the actual path law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Support.Logarithmic Trajectory
namespace LogArm
variable {b : Budget}

theorem step_reveal (x : Pop 4 b) (a : Move b) (f : Pop 4 b → ℝ) :
    (∑ y, arm.step x a y * f y) = ∑ y, arm.step x a y * reveal y f := by
  simp only [reveal,mul_sum]
  rw [sum_comm (f := fun y z => arm.step x a y * (splitProb (group ∘ y) z * f z))]
  apply sum_congr rfl
  intro z _
  have he (y) : splitProb (group ∘ y) z * f z =
      if group ∘ y = group ∘ z then splitProb (group ∘ z) z * f z else 0 := by
    split
    next h => rw [h]
    next h => rw [split_zero _ _ (Ne.symm h),zero_mul]
  conv_rhs => arg 2; ext y; rw [he]
  rw [step_group _ _ _ (fun _ => splitProb (group ∘ z) z * f z),
    ← sum_mul,split_total,one_mul,step_factor,mul_assoc]

variable {ι : Initial 4 b} {ρ : Measure (LabeledPath 4 b)}

theorem eval_reveal (hρ : PopulationProcess arm wip ι ρ) {n : ℕ} (hn : 1 ≤ n)
    (F : Past 4 b → Pop 4 b → ℝ) :
    eval ρ n F = eval ρ n (fun h x => reveal x (F h)) := by
  obtain _|n := n
  · omega
  have H := (Arm.population_iff stochastic wip ι ρ).mp hρ
  rw [H.step,H.step]
  apply congrArg (eval ρ n)
  funext h x
  simp only [update,wip,priority,pmf_pure,Arm.dynamics]
  exact step_reveal _ _ _

theorem reveal_affine (x : Pop 4 b) (A B : Groups b → ℝ) (f : Pop 4 b → ℝ) :
    reveal x (fun z => A (group ∘ z) + B (group ∘ z) * f z) =
      A (group ∘ x) + B (group ∘ x) * reveal x f := by
  have h : A (group ∘ x) = ∑ z, splitProb (group ∘ x) z * A (group ∘ x) :=
    (reveal_const _ _).symm
  unfold reveal
  conv_rhs => lhs; rw [h]
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases hz : group ∘ z = group ∘ x
  · simp only [hz]; ring
  · simp [split_zero _ _ hz]

theorem eval_affine (hρ : PopulationProcess arm wip ι ρ) {n : ℕ} (hn : 1 ≤ n)
    (A B : Past 4 b → Groups b → ℝ) (F : Past 4 b → Pop 4 b → ℝ) :
    eval ρ n (fun h x => A h (group ∘ x) + B h (group ∘ x) * F h x) =
      eval ρ n (fun h x => A h (group ∘ x) + B h (group ∘ x) * reveal x (F h)) := by
  rw [eval_reveal hρ hn]
  simp only [reveal_affine]

end LogArm
end Whittle
