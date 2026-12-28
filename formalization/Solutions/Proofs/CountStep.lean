/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CountLift

/-! # The conditional multinomial kernel is the exact image of the labeled row -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {b : Budget} {m l : Counts d}

namespace Arm

theorem count_image (D : Arm d) (x : Pop d b) (a : Move b) (m' : Counts d) :
    (∑ y, if counts y = m' then D.step x a y else 0) =
      D.countStep (counts x) (activeCounts x a) m' := by
  exact Fintype.sum_equiv (Grouped.regroup x a) _ _ fun y => by
    rw [Grouped.destinations_eq x a y, Grouped.weight_eq D x a y]

theorem step_draw_test {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (D : Arm d) (x : Pop d b) (a : Move b) (g : Counts d → M) :
    (∑ y, D.step x a y • g (counts y)) =
      ∑ z : Draws (counts x) (activeCounts x a), D.drawWeight z • g (destinations z) := by
  exact Fintype.sum_equiv (Grouped.regroup x a) _ _ fun y => by
    rw [Grouped.destinations_eq x a y, Grouped.weight_eq D x a y]

variable {D : Arm d}

theorem draw_nonneg (hD : D.Stochastic) (y : Draws m l) : 0 ≤ D.drawWeight y :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ => hD.nonneg _ _ _

theorem draw_total (hD : D.Stochastic) (m l : Counts d) :
    ∑ y : Draws m l, D.drawWeight y = 1 := by
  unfold drawWeight
  rw [← Fintype.prod_sum (fun i (w : (u : Bool) → Fin (groupSize m l i u) → State d) =>
    ∏ u, ∏ r, D.P u i (w u r))]
  refine prod_eq_one fun i _ => ?_
  rw [← Fintype.prod_sum (fun u (w : Fin (groupSize m l i u) → State d) =>
    ∏ r, D.P u i (w r))]
  refine prod_eq_one fun u _ => ?_
  rw [← Fintype.prod_sum (fun (_ : Fin (groupSize m l i u)) j => D.P u i j)]
  simp [hD.total]

theorem count_total (hD : D.Stochastic) (m l : Counts d) : ∑' k, D.countStep m l k = 1 := by
  rw [← draw_total hD m l]
  exact (hasSum_sum (f := fun y : Draws m l => fun k =>
    if destinations y = k then D.drawWeight y else 0)
    (fun y _ => hasSum_ite_eq' (destinations y) (D.drawWeight y))).tsum_eq

theorem count_nonneg (hD : D.Stochastic) (m l k : Counts d) : 0 ≤ D.countStep m l k :=
  sum_nonneg fun y _ => ite_nonneg (draw_nonneg hD y) le_rfl

theorem count_invalid (D : Arm d) (h : Feasible b m l) {k : Counts d}
    (hk : ¬ ValidCounts b k) : D.countStep m l k = 0 := by
  obtain ⟨x,a,rfl,rfl⟩ := h.joint_lift
  rw [← count_image]
  refine sum_eq_zero fun y _ => ite_eq_right ?_
  exact fun he => hk (he ▸ counts_valid y)

theorem step_test (D : Arm d) (x : Pop d b) (a : Move b) (g : Counts d → ℝ) :
    ∑ y, D.step x a y * g (counts y) =
      ∑' k, D.countStep (counts x) (activeCounts x a) k * g k := by
  simp_rw [← count_image, sum_mul]
  symm
  apply HasSum.tsum_eq
  refine hasSum_sum (f := fun y : Pop d b => fun k =>
    (if counts y = k then D.step x a y else 0) * g k) ?_
  intro y _
  convert hasSum_ite_eq' (counts y) (D.step x a y * g (counts y)) using 1
  funext k
  split <;> simp_all

end Arm

theorem destinations_valid (h : Feasible b m l) (z : Draws m l) :
    ValidCounts b (destinations z) := by
  obtain ⟨x,a,rfl,rfl⟩ := h.joint_lift
  obtain ⟨y,rfl⟩ := (Grouped.regroup x a).surjective z
  rw [← Grouped.destinations_eq]
  exact counts_valid y

theorem Proofs.countReduction : Support.CountReductionGoal := by
  intro d D hD b
  refine ⟨fun _ h => h.lift, fun _ _ h => h.lift,
    fun x a => ⟨move_feasible x a, Arm.step_total hD x a, Arm.step_nonneg hD x a,
      Grouped.reward_eq D x a, D.count_image x a⟩, ?_⟩
  intro m l h
  refine ⟨Arm.count_total hD m l, fun k =>
    ⟨Arm.count_nonneg hD m l k, fun hk => by_contra fun hv => hk.ne' (D.count_invalid h hv)⟩⟩

end Whittle
