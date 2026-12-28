/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ThresholdRule

/-! # Identifying the finite and limiting priority rules near the cut -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {t : ℝ}

theorem Singular.w_scale (h : C.Singular D) (ht : 0 ≤ t) (β : ℝ) (x : V d) :
    C.w (C.q + t * β) (C.p + t • x) = t • C.w β x := by
  rw [w,w,dot_add,h.H,dot_smul,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,
    ← mul_sub,← mul_sub,smul_add,smul_smul,smul_smul,
    mul_max_of_nonneg _ _ ht,mul_max_of_nonneg _ _ ht,mul_zero]

theorem Singular.U_priority (h : C.Singular D) {b : Budget} {m : Counts d} (hm : ValidCounts b m)
    (hb : Whittle.before (proportions b m) C.j ≤ b.alpha)
    (hu : b.alpha ≤ through (proportions b m) C.ell) :
    C.U b m (wCounts b m) = C.w (b.beta C.q) (C.X b m) := by
  have hh := h.w_scale b.t_pos.le (b.beta C.q) (C.X b m)
  rw [← b.alpha_eq,C.restore,← h.switched_eq hm.simplex hb hu] at hh
  have he : C.switched b.alpha (proportions b m) = C.changed b (m,wCounts b m) := by
    ext i
    simp only [switched,changed,vec_apply,hm.fraction_eq]
  rw [he,C.changed_scaled] at hh
  exact smul_right_injective _ b.t_pos.ne' hh

theorem fluid_decomp (C : Cut d) (D : Arm d) (α : ℝ) (m : V d) :
    D.fluid α m = C.drift D m (C.switched α m) := by
  ext k
  rw [Arm.fluid_apply,drift,PiLp.add_apply,A_apply,B_apply,vsum_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  cases hi : C.high i <;>
    simp [switched,change,hi,priority_false,priority_true] <;> ring

theorem Singular.drift_scale (h : C.Singular D) (t : ℝ) (x u : V d) :
    C.drift D (C.p + t • x) (t • u) = C.p + t • C.drift D x u := by
  rw [drift,drift,map_add,map_smul,map_smul,h.A,smul_add,add_assoc]

theorem Singular.fluid_scale (h : C.Singular D) (ht : 0 ≤ t) {β : ℝ} {x : V d}
    (hm : simplex (C.p + t • x))
    (hb : Whittle.before (C.p + t • x) C.j ≤ C.q + t * β)
    (hu : C.q + t * β ≤ through (C.p + t • x) C.ell) :
    D.fluid (C.q + t * β) (C.p + t • x) = C.p + t • C.f D β x := by
  rw [C.fluid_decomp,h.switched_eq hm hb hu,h.w_scale ht,h.drift_scale]
  rfl

end Cut

theorem Proofs.localPriority : LocalPriorityGoal := by
  intro d D C hS h
  obtain ⟨r,hr,H⟩ := h.band hS
  refine ⟨h.w_mem,r,hr,?_⟩
  intro b m hm he
  obtain ⟨hb,hu⟩ := H _ _ he
  exact h.U_priority hm hb.le hu.le

end Whittle
