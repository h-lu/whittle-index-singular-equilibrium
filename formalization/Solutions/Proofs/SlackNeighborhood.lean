/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FixedPoint
public import Solutions.Proofs.VectorBounds

/-! # A common price on a neighborhood of regular and tied cuts -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Arm
variable {d : ℕ} {D : Arm d} {p : V d} {q ν : ℝ}

/-- The list of marginal states with this price still contains the moving cutoff. -/
theorem band_slack (hS : D.Standard) {j l : State d}
    (hj : D.index j = ν) (hl : D.index l = ν)
    {α : ℝ} {m : V d} (hm : simplex m) (hb : before m j < α) (ht : α < through m l)
    (i : State d) (a : Bool) (ha : 0 < priorityMass α m i a) : D.slack ν i a = 0 := by
  apply hS.slack
  cases a
  · have hi : j ≤ i := le_of_not_gt fun h =>
      (pos_passive ha).not_ge ((hm.through_le h).trans hb.le)
    exact (hS.passive i _).mpr ((hS.2.2.2 hi).trans_eq hj)
  · have hi : i ≤ l := le_of_not_gt fun h =>
      (pos_active hm ha).not_ge (ht.le.trans (hm.through_le h))
    exact hS.active _ _ (hl.symm.trans_le (hS.2.2.2 hi))

theorem Fixed.price_band (h : D.Fixed q p) (hS : D.Standard)
    (hcut : Regular q p ∨ ∃ j l : State d, atCut q p j ∧ l.val = j.val + 1 ∧ D.index j = D.index l) :
    ∃ j l, dualPrice D q p (D.index j) ∧ D.index j = D.index l ∧
      before p j < q ∧ q < through p l := by
  rcases hcut with hr | ⟨j,l,hj,hl,he⟩
  · obtain ⟨i,hi⟩ := ((regular_iff h.simplex h.1 h.2.1).mp hr).exists
    exact ⟨i,i,Or.inl ⟨i,hi.1,hi.2,rfl⟩,rfl,(partial_iff h.simplex).mp hi⟩
  · change through p j = q at hj
    refine ⟨j,l,Or.inr ⟨j,l,hj,hl,he.ge,le_rfl⟩,he,?_,?_⟩
    · rw [← hj,through_eq]
      exact lt_add_of_pos_right _ (h.pos hS.1 hS.2.1 j)
    · rw [through_eq,before_adj p hl,hj]
      exact lt_add_of_pos_right _ (h.pos hS.1 hS.2.1 l)

theorem band_neighborhood {j l : State d} (hb : before p j < q) (ht : q < through p l) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ α m, |α-q| + ‖m-p‖ < ε →
      before m j < α ∧ α < through m l := by
  let r := min (q - before p j) (through p l - q)
  have hr : 0 < r := lt_min (sub_pos.mpr hb) (sub_pos.mpr ht)
  refine ⟨r / (d+1),by positivity,fun α m h => ?_⟩
  have hh := (lt_div_iff₀ (by positivity : (0:ℝ) < d+1)).mp h
  have h₁ := (abs_le.mp (before_diff m p j)).2
  have h₂ := (abs_le.mp (through_diff m p l)).1
  have h₃ : 0 ≤ (d:ℝ) * |α-q| := by positivity
  have h₄ := norm_nonneg (m-p)
  constructor
  · linarith [hh.trans_le (min_le_left _ _),(abs_le.mp (le_refl |α-q|)).1]
  · linarith [hh.trans_le (min_le_right _ _),(abs_le.mp (le_refl |α-q|)).2]

end Arm

theorem Proofs.zeroSlackNeighborhood : ZeroSlackNeighborhoodGoal := by
  intro d D hS q p h hc
  obtain ⟨j,l,hv,he,hb,ht⟩ := h.price_band hS hc
  obtain ⟨ε,hε,hnear⟩ := Arm.band_neighborhood hb ht
  exact ⟨ε,_,hε,hv,(h.value hS hv).2,fun α m hm hh =>
    Arm.band_slack hS (j := j) (l := l) rfl he.symm hm
      (hnear α m hh).1 (hnear α m hh).2⟩

end Whittle
