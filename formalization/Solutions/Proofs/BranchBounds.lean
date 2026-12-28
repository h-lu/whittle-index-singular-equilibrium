/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PrescribedSigns
public import Solutions.Proofs.BoundedLift

/-! # A common Lipschitz bound and exact affine behavior away from the cut -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {d : ℕ}

theorem abs_dot (x y : V d) : |dot x y| ≤ ‖x‖ * ‖y‖ := by
  rw [dot_inner]
  exact abs_real_inner_le_norm _ _

namespace Cut
variable {C : Cut d} {D : Arm d} {β r : ℝ} {a : Bool} {x y : V d}

theorem w_bound (C : Cut d) (β γ : ℝ) (x y : V d) :
    ‖C.w β x - C.w γ y‖ ≤ 2 * (‖C.H‖ * ‖x-y‖ + |β-γ|) := by
  have hp : |dot C.H x - β - (dot C.H y - γ)| ≤ ‖C.H‖ * ‖x-y‖ + |β-γ| := by
    rw [sub_sub_sub_comm,← dot_sub]
    exact (abs_sub _ _).trans (add_le_add_left (abs_dot _ _) _)
  rw [w,w,add_sub_add_comm,← sub_smul,← sub_smul,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,norm_e,Real.norm_eq_abs,mul_one]
    exact (abs_max_sub_max_le_abs _ _ _).trans hp
  · rw [norm_smul,norm_e,Real.norm_eq_abs,mul_one]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show β - dot C.H x - (γ - dot C.H y) =
      -(dot C.H x - β - (dot C.H y - γ)) by ring,abs_neg]
    exact hp

theorem f_bound (C : Cut d) (D : Arm d) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ β γ x y, ‖C.f D β x - C.f D γ y‖ ≤ L * (‖x-y‖ + |β-γ|) := by
  obtain ⟨P,hP,hp⟩ := linear_bound (C.A D)
  obtain ⟨Q,hQ,hq⟩ := linear_bound (C.B D)
  refine ⟨1 + (P + Q * (2 * (‖C.H‖+1))),le_add_of_nonneg_right (by positivity),?_⟩
  intro β γ x y
  rw [f,f,drift,drift,add_sub_add_comm,← map_sub,← map_sub]
  refine (norm_add_le _ _).trans ((add_le_add (hp _) ((hq _).trans
    (mul_le_mul_of_nonneg_left (C.w_bound _ _ _ _) hQ))).trans ?_)
  have hd := norm_nonneg (x-y)
  have he := abs_nonneg (β-γ)
  have ha := norm_nonneg C.H
  have h1 : ‖C.H‖ * ‖x-y‖ + |β-γ| ≤ (‖C.H‖+1) * (‖x-y‖ + |β-γ|) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)) hQ
  nlinarith [mul_nonneg hP he]

theorem side_step (C : Cut d) (D : Arm d) (hx : C.side β 0 a x) :
    C.f D β x = C.branch D a x - β •
      (if a then C.change D C.j else -C.change D C.ell) := by
  rw [f_eq,branch_apply]
  cases a
  · change 0 ≤ β - dot C.H x at hx
    simp only [Bool.false_eq_true,ite_false,smul_neg,max_eq_right
      (sub_nonpos.mpr (sub_nonneg.mp hx)),zero_smul,add_zero,max_eq_left hx,sub_smul]
    abel
  · change 0 ≤ dot C.H x - β at hx
    simp only [ite_true,max_eq_left hx,max_eq_right (sub_nonpos.mpr
      (sub_nonneg.mp hx)),zero_smul,add_zero,sub_smul]
    abel

theorem branch_sub (C : Cut d) (D : Arm d) (hr : 0 ≤ r) (hs : C.side β (‖C.H‖*r) a y)
    (he : ‖x-y‖ ≤ r) : C.f D β x - C.f D β y = C.branch D a (x-y) := by
  have hd := (abs_dot C.H (x-y)).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  rw [dot_sub,abs_le] at hd
  have hm : 0 ≤ ‖C.H‖ * r := by positivity
  have ht : C.side β 0 a x ∧ C.side β 0 a y := by
    cases a <;> simp only [side,ite_true,Bool.false_eq_true,ite_false] at hs ⊢ <;>
      constructor <;> linarith
  rw [C.side_step D ht.1,C.side_step D ht.2,map_sub,sub_sub_sub_cancel_right]

end Cut
end Whittle
