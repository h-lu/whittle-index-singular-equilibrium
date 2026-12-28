/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CompareShift
public import Solutions.Proofs.WindowTail

/-! # Bounds on scaled threshold actions, including the exceptional configurations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {R : ℝ} {b : Budget} {m l : Counts d}

theorem Cut.t_U (C : Cut d) (hf : Feasible b m l) : b.t * ‖C.U b m l‖ ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (norm_le_l1 _) b.t_pos.le).trans ?_
  rw [mul_sum]
  refine le_trans ?_ hf.1.simplex.2.le
  apply sum_le_sum
  intro i _
  rw [abs_of_nonneg (C.U_nonneg _ _ _ _)]
  exact C.U_cap b hf.2.1 i

theorem Cut.w_growth (C : Cut d) (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ β : ℝ, |β| ≤ R → ∀ x, ‖C.w β x‖ ≤ A*(1+‖x‖) := by
  refine ⟨2*(‖C.H‖+R),by positivity,?_⟩
  intro β hb x
  have ht := C.w_bound β 0 x 0
  simp only [show C.w 0 0 = 0 by simp [Cut.w,dot],sub_zero] at ht
  refine ht.trans ?_
  nlinarith [norm_nonneg C.H,norm_nonneg x]

theorem Cut.f_growth (C : Cut d) (D : Arm d) (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ β : ℝ, |β| ≤ R → ∀ x, ‖C.f D β x‖ ≤ A*(1+‖x‖) := by
  obtain ⟨L,hL,hl⟩ := C.f_bound D
  have hp := zero_lt_one.trans_le hL
  refine ⟨L*(1+R),by positivity,?_⟩
  intro β hb x
  have ht := hl β 0 x 0
  simp only [f_zero,sub_zero] at ht
  rw [mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg x]) hp.le)

theorem Cut.Singular.action_growth (h : C.Singular D) (hS : D.Standard) (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ b, window C.q R b → ∀ m, ValidCounts b m →
      let x := C.X b m
      let u := C.U b m (wCounts b m)
      size x u ≤ L*(1+‖x‖) ∧ ‖u-C.w (b.beta C.q) x‖ ≤ L*b.t*(1+‖x‖)^2 := by
  obtain ⟨r,hr,hb⟩ := h.wrong_side hS
  obtain ⟨A,hA,ha⟩ := C.w_growth hR
  let B := (1+R)/r
  have hB : 0 < B := by unfold B; positivity
  let L := (1+B+A) + (B+A)*B
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro b hw m hm
  let x := C.X b m
  let u := C.U b m (wCounts b m)
  let v := C.w (b.beta C.q) x
  let s := 1+‖x‖
  have ht := b.t_pos
  have hs : 0 < s := by unfold s; positivity
  have hv : ‖v‖ ≤ A*s := ha _ hw _
  change s+‖u‖ ≤ L*s ∧ ‖u-v‖ ≤ L*b.t*s^2
  by_cases he : u = v
  · rw [he,sub_self,norm_zero]
    refine ⟨?_,by positivity⟩
    have hu : 1+A ≤ L := by unfold L; nlinarith
    linarith [mul_le_mul_of_nonneg_right hu hs.le]
  have ht' : 1 ≤ b.t*(B*s) := by
    have hi : r ≤ b.t*(‖x‖+R) := hb _ b hw m hm he
    have hn : ‖x‖+R ≤ (1+R)*s := by unfold s; nlinarith [norm_nonneg x]
    have hg := hi.trans (mul_le_mul_of_nonneg_left hn ht.le)
    unfold B
    field_simp
    linarith
  have hu : ‖u‖ ≤ B*s := le_of_mul_le_mul_left ((C.t_U hm.wip_feasible).trans ht') ht
  constructor
  · have hh : 1+B ≤ L := by unfold L; nlinarith
    linarith [mul_le_mul_of_nonneg_right hh hs.le]
  · refine (norm_sub_le _ _).trans ((add_le_add hu hv).trans ?_)
    rw [← add_mul]
    refine (le_mul_of_one_le_right (by positivity) ht').trans ?_
    have hh : (B+A)*B ≤ L := le_add_of_nonneg_left (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ b.t*s^2 by positivity)]

end Whittle
