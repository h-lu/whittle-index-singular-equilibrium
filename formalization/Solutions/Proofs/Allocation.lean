/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Cumulative

/-! # The priority allocation, mass balance and strict straddling -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {m : V d} {α : ℝ} {i j : State d}

namespace Arm
theorem allocation_nonneg (hm : simplex m) (α : ℝ) (i : State d) : 0 ≤ allocation α m i :=
  le_min (hm.1 i) (le_max_right ..)

theorem allocation_le (α : ℝ) (m : V d) (i : State d) : allocation α m i ≤ m i :=
  min_le_left ..

theorem full_of_le (h : through m i ≤ α) : allocation α m i = m i := by
  rw [through_eq] at h
  exact min_eq_left ((le_sub_iff_add_le'.mpr h).trans (le_max_left _ _))

theorem empty_of_le (hm : simplex m) (h : α ≤ before m i) : allocation α m i = 0 := by
  rw [allocation,← before,max_eq_right (sub_nonpos.mpr h),min_eq_right (hm.1 i)]

theorem partial_iff (hm : simplex m) :
    0 < allocation α m i ∧ allocation α m i < m i ↔ before m i < α ∧ α < through m i := by
  constructor
  · rintro ⟨hp,hl⟩
    exact ⟨lt_of_not_ge (fun h => hp.ne' (empty_of_le hm h)),
      lt_of_not_ge (fun h => hl.ne (full_of_le h))⟩
  · rintro ⟨hl,hu⟩
    rw [through_eq] at hu
    have h := sub_lt_iff_lt_add'.mpr hu
    rw [allocation,← before,max_eq_left (sub_pos.mpr hl).le,min_eq_right h.le]
    exact ⟨sub_pos.mpr hl,h⟩

theorem partial_unique (hm : simplex m)
    (hi : 0 < allocation α m i ∧ allocation α m i < m i)
    (hj : 0 < allocation α m j ∧ allocation α m j < m j) : i = j := by
  obtain ⟨hi,hi'⟩ := (partial_iff hm).mp hi
  obtain ⟨hj,hj'⟩ := (partial_iff hm).mp hj
  rcases lt_trichotomy i j with h|h|h
  · exact (hi'.not_ge ((hm.through_le h).trans hj.le)).elim
  · exact h
  · exact (hj'.not_ge ((hm.through_le h).trans hi.le)).elim

theorem regular_iff (hm : simplex m) (ha : 0 < α) (ha' : α < 1) :
    Regular α m ↔ ∃! i, 0 < allocation α m i ∧ allocation α m i < m i := by
  constructor
  · intro hr
    obtain ⟨i,hl,hu⟩ := straddles_exists hm ha.le ha'.le
    have ha₁ : before m i < α := hl.lt_of_ne fun he => by
      obtain ⟨j,hj⟩ := has_prev (ha.trans_eq he.symm)
      exact hr ⟨j,(before_adj m hj).symm.trans he⟩
    have hi := (partial_iff (i := i) hm).mpr ⟨ha₁,hu.lt_of_ne fun he => hr ⟨i,he.symm⟩⟩
    exact ⟨i,hi,fun _ h => partial_unique hm h hi⟩
  · rintro ⟨i,hi,_⟩ ⟨j,hj⟩
    obtain ⟨hl,hu⟩ := (partial_iff hm).mp hi
    change through m j = α at hj
    rcases le_or_gt i j with h|h
    · exact hu.not_ge ((hm.mono_through h).trans_eq hj)
    · exact hl.not_ge (hj.symm.trans_le (hm.through_le h))

end Arm

open Arm
namespace Straddles

theorem alloc (h : Straddles α m i) : allocation α m i = α - before m i := by
  have hh := h.2
  rw [through_eq] at hh
  exact (congrArg (min (m i)) (max_eq_left (sub_nonneg.mpr h.1))).trans
    (min_eq_right (sub_le_iff_le_add'.mpr hh))

theorem left (h : Straddles α m i) (hm : simplex m) (hj : j < i) : allocation α m j = m j :=
  full_of_le ((hm.through_le hj).trans h.1)

theorem right (h : Straddles α m i) (hm : simplex m) (hj : i < j) : allocation α m j = 0 :=
  empty_of_le hm (h.2.trans (hm.through_le hj))

theorem formula (h : Straddles α m i) (hm : simplex m) (j : State d) :
    allocation α m j = (if j < i then m j else 0) + if j = i then α-before m i else 0 := by
  rcases lt_trichotomy j i with hl|he|hr
  · simp [hl,hl.ne,h.left hm hl]
  · subst j; simp [h.alloc]
  · simp [hr.not_gt,hr.ne',h.right hm hr]

theorem total (h : Straddles α m i) (hm : simplex m) : ∑ j, allocation α m j = α := by
  have he : (univ.filter (· < i)) = Iio i := by ext; simp
  simp_rw [h.formula hm]
  rw [sum_add_distrib,← sum_filter,he,sum_ite_eq',ite_eq_left (mem_univ i)]
  unfold before
  ring

end Straddles
end Whittle
