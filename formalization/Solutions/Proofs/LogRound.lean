/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogForcing

/-! # One round from a group observation and its conditional mean -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Support.Logarithmic
namespace LogArm
variable {b : Budget}

def reveal (x : Pop 4 b) (f : Pop 4 b → ℝ) :=
  ∑ z, splitProb (group ∘ x) z * f z

def turn (x : Pop 4 b) (F : Pop 4 b → Pop 4 b → ℝ) :=
  reveal x (fun z => ∑ y, arm.step z (topK Fin.val z) y * F z y)

theorem reveal_mono (x : Pop 4 b) {f h : Pop 4 b → ℝ}
    (he : ∀ z, group ∘ z = group ∘ x → f z ≤ h z) :
    reveal x f ≤ reveal x h := by
  apply sum_le_sum
  intro z _
  by_cases hz : group ∘ z = group ∘ x
  · exact mul_le_mul_of_nonneg_left (he z hz) (split_nonneg _ _)
  rw [split_zero _ _ hz,zero_mul,zero_mul]

theorem turn_mono (x : Pop 4 b) {F G : Pop 4 b → Pop 4 b → ℝ}
    (he : ∀ z, group ∘ z = group ∘ x → ∀ y, F z y ≤ G z y) :
    turn x F ≤ turn x G :=
  reveal_mono x fun z hz => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (he z hz y) (Arm.step_nonneg stochastic ..)

theorem turn_add (x : Pop 4 b) (F G : Pop 4 b → Pop 4 b → ℝ) :
    turn x (fun z y => F z y + G z y) = turn x F + turn x G := by
  simp only [turn,reveal,mul_add,sum_add_distrib]

theorem turn_smul (x : Pop 4 b) (k : ℝ) (F : Pop 4 b → Pop 4 b → ℝ) :
    turn x (fun z y => k * F z y) = k * turn x F := by
  simp only [turn,reveal,mul_sum]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  ring

theorem reveal_const (x : Pop 4 b) (c : ℝ) : reveal x (fun _ => c) = c := by
  rw [reveal,← sum_mul,split_total,one_mul]

theorem turn_reveal (x : Pop 4 b) (f : Pop 4 b → ℝ) :
    turn x (fun z _ => f z) = reveal x f := by simp only [turn,Arm.step_const stochastic]

theorem turn_const (x : Pop 4 b) (c : ℝ) : turn x (fun _ _ => c) = c := by
  rw [turn_reveal,reveal_const]

theorem turn_error (hb : lattice b) (x : Pop 4 b) :
    turn x (fun z y => ‖error z y‖) ≤ 21 := by
  have hh (z y : Pop 4 b) : ‖error z y‖ ≤ 1 + ‖error z y‖^2 := by
    nlinarith [sq_nonneg (‖error z y‖ - 1/2)]
  refine (turn_mono x (fun z _ y => hh z y)).trans ?_
  rw [turn_add,turn_const]
  exact (add_le_add_right (group_sq hb (group ∘ x)) 1).trans (by norm_num)

theorem same_scaled {x y : Pop 4 b} (h : group ∘ x = group ∘ y) : scaled x = scaled y := by
  have h₀ (i) : (if x i = 0 then (1:ℝ) else 0) = if y i = 0 then 1 else 0 := by
    have hu : group (x i) = group (y i) := congrFun h i
    generalize x i = j, y i = k at hu ⊢
    fin_cases j <;> fin_cases k <;> norm_num [group] at *
  have h₁ (i) : ((if x i = 1 then (1:ℝ) else 0) + if x i = 2 then 1 else 0) =
      (if y i = 1 then 1 else 0) + if y i = 2 then 1 else 0 := by
    have hu : group (x i) = group (y i) := congrFun h i
    generalize x i = j, y i = k at hu ⊢
    fin_cases j <;> fin_cases k <;> norm_num [group] at *
  have c0 := sum_congr (s₁ := univ) rfl (fun i _ => h₀ i)
  have c1 := sum_congr (s₁ := univ) rfl (fun i _ => h₁ i)
  simp only [sum_add_distrib,sum_boole] at c0 c1
  ext k
  fin_cases k <;> simp [scaled,shortage,comp,proportions,counts,c0,← add_div,c1]

end LogArm
end Whittle
