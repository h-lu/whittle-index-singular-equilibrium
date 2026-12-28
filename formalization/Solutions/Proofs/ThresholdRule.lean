/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.IntegerActions
public import Solutions.Proofs.SlackNeighborhood

/-! # Changes made by priority allocation in the two adjacent cells -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {α : ℝ} {m : V d}

theorem Singular.lt (h : C.Singular D) : C.j < C.ell := adjacent h.2.1

@[simp] theorem high_j (C : Cut d) : C.high C.j = true := by simp [high]
@[simp] theorem s_j (C : Cut d) : C.s C.j = -1 := by norm_num [s,H,bit,natReal]

theorem Singular.high_ell (h : C.Singular D) : C.high C.ell = false := by
  simp [high,h.lt.not_ge]

theorem Singular.s_ell (h : C.Singular D) : C.s C.ell = 1 := by
  simp [s,Cut.H,h.high_ell,bit]

theorem w_nonneg (C : Cut d) (β : ℝ) (x : V d) (i) : 0 ≤ C.w β x i := by
  simp only [w,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,e_apply]
  split <;> split <;> positivity

theorem Singular.w_mem (h : C.Singular D) (β : ℝ) (x : V d) : C.w β x ∈ C.actions β x := by
  refine ⟨C.w_nonneg _ _,?_⟩
  rw [w,dot_add,dot_smul,dot_smul,dot_e,dot_e,s_j,h.s_ell]
  rcases le_total (dot C.H x) β with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring

theorem Singular.band (h : C.Singular D) (hS : D.Standard) :
    ∃ r : ℝ, 0 < r ∧ ∀ α m, |α - C.q| + ‖m - C.p‖ < r →
      Whittle.before m C.j < α ∧ α < through m C.ell := by
  apply Arm.band_neighborhood
  · rw [← h.H,H_dot,through_eq]
    exact lt_add_of_pos_right _ (h.1.pos hS.1 hS.2.1 _)
  · rw [through_eq,before_adj _ h.2.1,← H_dot,h.H]
    exact lt_add_of_pos_right _ (h.1.pos hS.1 hS.2.1 _)

def switched (C : Cut d) (α : ℝ) (m : V d) :=
  vec fun i => priorityMass α m i (!C.high i)

theorem switch_j (C : Cut d) (hb : Whittle.before m C.j ≤ α) :
    C.switched α m C.j = max (through m C.j - α) 0 := by
  simp only [switched,vec_apply,high_j,Bool.not_true,priority_false]
  rcases le_total (through m C.j) α with h|h
  · rw [Arm.full_of_le h,max_eq_right (sub_nonpos.mpr h),sub_self]
  · rw [Straddles.alloc (show Straddles α m C.j from ⟨hb,h⟩),
      max_eq_left (sub_nonneg.mpr h),through_eq]
    ring

theorem Singular.switch_ell (h : C.Singular D) (hm : simplex m) (hu : α ≤ through m C.ell) :
    C.switched α m C.ell = max (α - through m C.j) 0 := by
  simp only [switched,vec_apply,h.high_ell,Bool.not_false,priority_true]
  rw [← before_adj _ h.2.1]
  rcases le_total α (Whittle.before m C.ell) with h|h
  · rw [Arm.empty_of_le hm h,max_eq_right (sub_nonpos.mpr h)]
  · rw [Straddles.alloc (show Straddles α m C.ell from ⟨h,hu⟩),max_eq_left (sub_nonneg.mpr h)]

theorem Singular.switch_other (h : C.Singular D) (hm : simplex m)
    (hb : Whittle.before m C.j ≤ α) (hu : α ≤ through m C.ell)
    {i : State d} (hj : i ≠ C.j) (hl : i ≠ C.ell) :
    C.switched α m i = 0 := by
  rcases lt_or_gt_of_ne hj with hi|hi
  · have ha : through m i ≤ α := (hm.through_le hi).trans hb
    simp [switched,high,hi.le,priority_false,Arm.full_of_le ha]
  · have h' := h.2.1
    have h₁ : C.ell < i := lt_of_le_of_ne (Fin.le_def.mpr (h'.trans_le hi)) (Ne.symm hl)
    have ha : α ≤ Whittle.before m i := hu.trans (hm.through_le h₁)
    simp [switched,high,hi.not_ge,priority_true,Arm.empty_of_le hm ha]

theorem Singular.switched_eq (h : C.Singular D) (hm : simplex m)
    (hb : Whittle.before m C.j ≤ α) (hu : α ≤ through m C.ell) :
    C.switched α m = C.w α m := by
  ext i
  simp only [w,H_dot,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,e_apply]
  by_cases hj : i = C.j
  · subst i
    simp [C.switch_j hb,h.lt.ne']
  by_cases hl : i = C.ell
  · subst i
    simp [h.switch_ell hm hu,h.lt.ne]
  simp [h.switch_other hm hb hu hj hl,Ne.symm hj,Ne.symm hl]

end Cut
end Whittle
