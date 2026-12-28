/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogUpper

/-! # Suppression of exceptional middle counts under invariant measures -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Support.Logarithmic Concentration

theorem Arm.Invariant.next_integral {d : ℕ} {b : Budget} {D : Arm d} {π : CountLaw d}
    {rank : State d → ℕ} (H : D.Invariant b rank π) (f : Counts d → ℝ) :
    ∫ m, f m ∂π.toMeasure =
      ∫ m, countNext D b f (m, byRank b rank m) ∂π.toMeasure := by
  rw [H.onSet.real,H.onSet.real,H.test]

theorem Arm.Invariant.compare {d : ℕ} {b : Budget} {D : Arm d} {π : CountLaw d}
    {rank : State d → ℕ} (H : D.Invariant b rank π) (hr : Function.Injective rank)
    {f g : Counts d → ℝ} (he : ∀ (x : Pop d b) (a : Move b),
      activeCounts x a = byRank b rank (counts x) →
      ∑ y, D.step x a y * f (counts y) ≤ g (counts x)) :
    ∫ m, f m ∂π.toMeasure ≤ ∫ m, g m ∂π.toMeasure := by
  rw [H.next_integral]
  apply integral_mono_ae (H.onSet.integrable _) (H.onSet.integrable _)
  filter_upwards [H.onSet.ae] with m hm
  obtain ⟨x,rfl⟩ := (mem_countSet.mp hm).lift
  obtain ⟨a,ha⟩ := ((counts_valid x).byRank_feasible hr).lift
  rw [← ha,← executed,countNext_eq]
  exact he x a ha

namespace LogArm
variable {b : Budget} {π : CountLaw 4} {rank : State 4 → ℕ} {r : ℝ}

def rare (r : ℝ) (b : Budget) (m : Counts 4) := indR
  (proportions b m 1 < r ∨ 1 - cut.q < proportions b m 1)

def rareBound := bound 4 * (1/rareRate)

theorem rareBound_pos : 0 < rareBound :=
  mul_pos (bound_pos (by decide)) (one_div_pos.mpr rare_pos)

theorem rare_mean (H : arm.Invariant b rank π) (hi : Function.Injective rank) (hr : r < 1/768) :
    (∫ m, rare r b m ∂π.toMeasure) ≤ rareBound * b.t := by
  have h (x : Pop 4 b) (a : Move b) (_ : activeCounts x a = byRank b rank (counts x)) :
      ∑ y, arm.step x a y * rare r b (counts y) ≤ bound 4 * Real.exp (-rareRate * b.N) := by
    refine le_trans ?_ (middle_tail hr x a)
    apply sum_le_sum
    intro y _
    unfold rare
    by_cases hh : comp y 1 < r ∨ 1 - cut.q < comp y 1
    · rw [ite_eq_left hh]
      exact mul_le_of_le_one_right (Arm.step_nonneg stochastic ..) (indR_le _)
    · rw [ite_eq_right hh,indR_no (show ¬(proportions b (counts y) 1 < r ∨
        1 - cut.q < proportions b (counts y) 1) from hh),mul_zero]
  have he := H.compare hi (f := rare r b) (g := fun _ => bound 4 * Real.exp (-rareRate * b.N)) h
  rw [integral_const,probReal_univ,one_smul] at he
  unfold rareBound
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (b.exp_le_t rare_pos) (bound_pos (by decide)).le)

def excess (r : ℝ) (b : Budget) := {m | r ≤ shortage (proportions b m)}

theorem hit_upper (H : arm.StationaryW b π) (hr : r < 1/768) :
    (∫ m, indR (r ≤ shortage (proportions b m) ∨ proportions b m 1 < r) ∂π.toMeasure) ≤
      π.toMeasure.real (excess r b) + rareBound * b.t := by
  have he (m : Counts 4) :
      indR (r ≤ shortage (proportions b m) ∨ proportions b m 1 < r) ≤
        indR (m ∈ excess r b) + rare r b m :=
    (indR_or _ _).trans (add_le_add_right (indR_mono (fun h => Or.inl h)) _)
  have hi := integral_mono (H.onSet.integrable _) (H.onSet.integrable _) he
  rw [integral_add (H.onSet.integrable _) (H.onSet.integrable _)] at hi
  have hm : MeasurableSet (excess r b) := (Set.to_countable _).measurableSet
  exact hi.trans (add_le_add (Trajectory.integral_if_one hm).le (rare_mean H Fin.val_injective hr))

end LogArm
end Whittle
