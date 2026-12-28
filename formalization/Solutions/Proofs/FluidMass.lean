/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Allocation
public import Solutions.Proofs.MixedRule

/-! # The priority occupation and fixed-point equations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {D : Arm d} {q : ℝ} {p : V d} {i : State d} {C : Cut d}

namespace Support
@[simp] theorem priority_true (q : ℝ) (p : V d) (i : State d) :
    priorityMass q p i true = Arm.allocation q p i := rfl

@[simp] theorem priority_false (q : ℝ) (p : V d) (i : State d) :
    priorityMass q p i false = p i - Arm.allocation q p i := rfl

theorem priority_sum (q : ℝ) (p : V d) (i : State d) : ∑ a, priorityMass q p i a = p i := by
  simp

theorem priority_pos (hp : simplex p) (q : ℝ) (i : State d) (a : Bool) :
    0 ≤ priorityMass q p i a := by
  cases a
  · exact sub_nonneg.mpr (Arm.allocation_le _ _ _)
  · exact Arm.allocation_nonneg hp q i

theorem priority_total (hp : simplex p) (q : ℝ) :
    ∑ i, ∑ a, priorityMass q p i a = 1 := by simp_rw [priority_sum]; exact hp.2

theorem priority_le (hp : simplex p) (q : ℝ) (i : State d) (a : Bool) :
    priorityMass q p i a ≤ p i := by
  cases a
  · exact sub_le_self _ (Arm.allocation_nonneg hp _ _)
  · exact Arm.allocation_le _ _ _

theorem priority_payoff (D : Arm d) (q : ℝ) (p : V d) :
    D.payoffLP (priorityMass q p) = D.priorityReward q p := by
  simp only [Arm.payoffLP, Fintype.sum_bool, priority_true, priority_false,Arm.priorityReward]
  exact sum_congr rfl fun _ _ => add_comm _ _

end Support

namespace Arm

theorem fluid_apply (D : Arm d) (q : ℝ) (p : V d) (j : State d) :
    D.fluid q p j = ∑ i, ∑ a, priorityMass q p i a * D.P a i j := by
  simp only [fluid,vsum_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    row_apply,Fintype.sum_bool,priority_true,priority_false]
  exact sum_congr rfl fun _ _ => add_comm _ _

theorem fluid_mass (hD : D.Stochastic) (q : ℝ) (p : V d) : mass (D.fluid q p) = mass p := by
  simp only [mass,fluid_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum,hD.total,mul_one,priority_sum]

theorem fluid_simplex (hD : D.Stochastic) (q : ℝ) (hp : simplex p) : simplex (D.fluid q p) := by
  refine ⟨fun j => ?_,(fluid_mass hD q p).trans hp.2⟩
  rw [fluid_apply]
  exact sum_nonneg fun i _ => sum_nonneg fun a _ =>
    mul_nonneg (priority_pos hp q i a) (hD.nonneg ..)

theorem Fixed.simplex (h : D.Fixed q p) : simplex p := h.2.2.1

theorem Fixed.lp (h : D.Fixed q p) : D.feasibleLP q (priorityMass q p) := by
  obtain ⟨i,hi⟩ := straddles_exists h.2.2.1 h.1.le h.2.1.le
  refine ⟨priority_pos h.2.2.1 q,fun j => ?_,priority_total h.2.2.1 q,hi.total h.2.2.1⟩
  rw [priority_sum,← fluid_apply,h.2.2.2]

theorem Fixed.pos (h : D.Fixed q p) (hD : D.Stochastic) (hR : D.Recurrent) :
    ∀ i, 0 < p i := fun i => (feasible_pos hD hR h.lp i).trans_eq (priority_sum _ _ _)

theorem Fixed.unique_cut (h : D.Fixed q p) (hD : D.Stochastic) (hR : D.Recurrent)
    (i j : State d) (hi : atCut q p i) (hj : atCut q p j) : i = j :=
  (h.2.2.1.strict_through (h.pos hD hR)).injective (hi.trans hj.symm)

end Arm

namespace Cut

theorem Singular.before (h : C.Singular D) : Whittle.before C.p C.ell = C.q :=
  (before_adj C.p h.2.1).trans h.2.2

theorem Singular.left (h : C.Singular D) (hi : i ≤ C.j) :
    Arm.allocation C.q C.p i = C.p i :=
  Arm.full_of_le ((h.1.simplex.mono_through hi).trans_eq h.2.2)

theorem Singular.right (h : C.Singular D) (hi : C.j < i) :
    Arm.allocation C.q C.p i = 0 :=
  Arm.empty_of_le h.1.simplex
    (le_trans (le_of_eq (Eq.symm h.2.2)) (h.1.simplex.through_le hi))

theorem Singular.occupation (h : C.Singular D) (i : State d) (a : Bool) :
    priorityMass C.q C.p i a = if a = C.high i then C.p i else 0 := by
  rcases le_or_gt i C.j with hl|hr
  · cases a <;> simp [Cut.high,hl,h.left hl]
  · cases a <;> simp [Cut.high,hr.not_ge,h.right hr]

theorem Singular.balanced (h : C.Singular D) (hD : D.Stochastic) :
    (Arm.single hD C.high).Balanced C.p.ofLp := by
  rw [FinChain.balanced_iff]
  refine ⟨h.1.simplex.1,h.1.simplex.2,fun k => ?_⟩
  have hh := h.1.lp.2.1 k
  rw [priority_sum] at hh
  simpa [h.occupation,ite_mul,Arm.single] using hh.symm

theorem Singular.invariant (h : C.Singular D) (hD : D.Stochastic) :
    C.A D C.p = C.p :=
  ((Arm.invariant_iff hD C.high _).mpr (h.balanced hD)).2

end Cut
end Whittle
