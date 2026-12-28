/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ObservableRank

/-! # The two affine pieces and the delay before a noise direction is observed -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {x y : V d} {β : ℝ}

theorem f_eq (C : Cut d) (D : Arm d) (β : ℝ) (x : V d) :
    C.f D β x = C.A D x + max (dot C.H x - β) 0 • C.change D C.j +
      max (β - dot C.H x) 0 • C.change D C.ell := by
  simp [f,drift,w,map_add,add_assoc]

theorem hinge (C : Cut d) (D : Arm d) (β : ℝ) (x : V d) :
    C.f D β x = C.A D x + (dot C.H x - β) • C.change D C.j +
      max (β - dot C.H x) 0 • (C.change D C.j + C.change D C.ell) := by
  rw [f_eq]
  have hh : max (dot C.H x - β) 0 = dot C.H x - β + max (β - dot C.H x) 0 := by
    rcases le_total β (dot C.H x) with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
  rw [hh,add_smul,smul_add]
  abel

theorem f_sub (C : Cut d) (D : Arm d) (β : ℝ) (h : dot C.H (x-y) = 0) :
    C.f D β x - C.f D β y = C.A D (x-y) := by
  rw [dot_sub] at h
  simp only [f_eq,sub_eq_zero.mp h,add_sub_add_right_eq_sub,map_sub]

theorem forced_sub (C : Cut d) (D : Arm d) (β : ℝ) (z : ℕ → V d) (x u : V d)
    (n : ℕ) (h : ∀ j < n, dot C.H ((C.A D ^ j) u) = 0) :
    forced C D β z (x+u) n - forced C D β z x n = (C.A D ^ n) u := by
  induction n with
  | zero => simp [forced]
  | succ n ih =>
    have he := ih fun j hj => h j (by omega)
    rw [forced,forced,add_sub_add_right_eq_sub,C.f_sub D β (by rw [he]; exact h n (by omega)),
      he,pow_succ',mul_apply_eq_comp]

end Cut

theorem Proofs.hinge : HingeGoal := by
  intro d D C _ _ _ β x _
  exact ⟨C.hinge D β x,fun n h u hu z => C.forced_sub D β z x u n (fun j hj => h j hj u hu)⟩

end Whittle
