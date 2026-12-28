/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogDrift
public import Solutions.Proofs.LogReward

/-! # Root-N stationary control for the alternative priority order -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Support.Logarithmic Concentration
namespace LogArm
variable {b : Budget} {π : CountLaw 4}

def deviation (b : Budget) (m : Counts 4) := distance (proportions b m)

theorem alt_drift (hb : lattice b) (x : Pop 4 b) (a : Move b)
    (ha : activeCounts x a = byRank b other (counts x)) :
    ∑ y, arm.step x a y * deviation b (counts y) ≤
      deviation b (counts x) * (1 - 4 * ε) + (4 * meanBound 4 * b.t + 2 * rare 0 b (counts x)) := by
  have ht := b.t_pos
  have hM := meanBound_pos (by decide : 0 < 4)
  by_cases hx : 0 < byRank b other (counts x) 1
  · have hr : rare 0 b (counts x) = 1 :=
      indR_yes (.inr ((other_change hb (counts_valid x)).mp hx))
    have h : 0 ≤ deviation b (counts x) := by
      unfold deviation distance
      exact sum_nonneg fun _ _ => abs_nonneg _
    refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (distance_two (counts_valid y).simplex) (Arm.step_nonneg stochastic x a y)).trans ?_
    rw [Arm.step_const stochastic,hr]
    unfold ε
    linarith [mul_pos hM ht]
  have hn : activeCounts x a 1 = 0 := by rw [ha]; omega
  let p := center arm x a
  have h : distance p ≤ deviation b (counts x) * (1 - 4 * ε) :=
    passive_drift (m := comp x) (counts_valid x).simplex (passive_center x a hn)
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (distance_change (comp y) p) (Arm.step_nonneg stochastic x a y)).trans ?_
  simp only [mul_add,sum_add_distrib,Arm.step_const stochastic,
    mul_left_comm (arm.step x a _) 4,← mul_sum]
  refine add_le_add h (le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (indR_nn _)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (step_mean stochastic x a) (by norm_num)

def altBound := (4 * meanBound 4 + 2 * rareBound) / (4 * ε)

theorem altBound_pos : 0 < altBound := by
  have := meanBound_pos (by decide : 0 < 4)
  have := rareBound_pos
  have := ε_pos
  unfold altBound
  positivity

theorem alt_mean (hb : lattice b) (H : arm.Invariant b other π) :
    (∫ m, ‖proportions b m - cut.p‖ ∂π.toMeasure) ≤ altBound * b.t := by
  have hi (f : Counts 4 → ℝ) := H.onSet.integrable f
  refine (integral_mono (hi _) (hi _) (fun m => norm_distance (proportions b m))).trans ?_
  have he := H.compare other_injective (f := deviation b)
    (g := fun m => deviation b m * (1-4*ε) + (4*meanBound 4*b.t + 2*rare 0 b m)) (alt_drift hb)
  rw [integral_add (hi _) (hi _),integral_mul_const,integral_add (hi _) (hi _),
    integral_const,probReal_univ,one_smul,integral_const_mul] at he
  change (∫ m, deviation b m ∂π.toMeasure) ≤ _
  rw [altBound,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by norm_num) ε_pos)]
  linarith [rare_mean H other_injective (by norm_num : (0:ℝ) < 1/768)]

theorem all_excursions : excursions := by
  obtain ⟨c,hc,n₀,H⟩ := stationary_lower (by norm_num : (1:ℝ)/1536 < 1/768)
  obtain ⟨C,hC,K⟩ := stationary_upper
  refine ⟨1/1536,c,max C altBound,by norm_num,by norm_num,hc,lt_max_of_lt_left hC,
    n₀,?_⟩
  intro b hn hb
  refine ⟨Arm.invariant_exists stochastic b Fin.val_injective,
    Arm.invariant_exists stochastic b other_injective,?_,?_⟩
  · intro π hπ
    exact ⟨H b hn hb π hπ,(K b hb π hπ).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (inv_pos.mpr b.log_pos).le)⟩
  · intro π hπ
    exact (alt_mean hb hπ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) b.t_pos.le)

end LogArm
end Whittle
