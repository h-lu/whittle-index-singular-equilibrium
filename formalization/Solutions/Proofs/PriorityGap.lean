/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.KinkRemainder

/-! # Uniform quadratic remainder plus one convex difference for the priority bias -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Lattice.Grid
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ} {x v : V d}

theorem Cut.step_coefficient (C : Cut d) (D : Arm d) {g : V d → ℝ} {H A : ℝ}
    (hA : 0 ≤ A) (hg : ∀ w, ‖iteratedFDeriv ℝ 1 g w‖ ≤ A*(1+‖w‖)^1)
    (hx : ‖C.f D β x‖ ≤ H*(1+‖x‖)) (u : V d) (c : ℝ) :
    |c+fderiv ℝ g (C.f D β x) u| ≤ (|c|+A*(1+H)*‖u‖)*(1+‖x‖) := by
  have hh := hg (C.f D β x)
  rw [norm_iteratedFDeriv_one,pow_one] at hh
  have hl := le_mul_of_one_le_right (abs_nonneg c) (show 1 ≤ 1+‖x‖ by simp)
  refine (abs_add_le _ _).trans ?_
  rw [add_mul,mul_right_comm _ ‖u‖,← Real.norm_eq_abs (fderiv _ _ _ _)]
  refine add_le_add hl (((fderiv ℝ g _).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hh.trans ?_) (norm_nonneg _)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x]) hA

namespace Support.BranchData

theorem priority_gap (H : BranchData C D ν .priority) (hR : 0 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ x ∈ tangent d, ∀ v ∈ tangent d,
      |midGap (C.hW D ν β) v x| ≤
        A*(1+‖x‖) * ((1+‖v‖)*‖v‖^2 + midGap (C.kink β) v x) := by
  obtain ⟨L,hL,hl⟩ := C.f_bound D
  obtain ⟨P,hP,hp⟩ := C.f_growth D hR
  obtain ⟨A,hA,ha⟩ := (H.bias_jets hR).bound 2
  obtain ⟨B,hB,hb⟩ := (H.bias_jets hR).bound 1
  let u := C.change D C.j+C.change D C.ell
  let c := C.cost D ν C.j+C.cost D ν C.ell
  let U := 2*(A*(1+P)*L^2*(1+L))
  let V₀ := |c|+B*(1+P)*‖u‖
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V₀ := by unfold V₀; positivity
  refine ⟨max U V₀,le_max_of_le_left hU,?_⟩
  intro β hβ x hx v hv
  let g := C.projectedSmooth D (C.hW D ν β)
  have hd (v : V d) : ‖C.stepDelta D β x v‖ ≤ L*‖v‖ := by
    simpa only [Cut.stepDelta,sub_self,abs_zero,add_zero,add_sub_cancel_left] using
      hl β β (x+v) x
  have hm : 0 ≤ midGap (C.kink β) v x := gap_nonneg (C.kink_convex β) _ _
  let J := c+fderiv ℝ g (C.f D β x) u
  have hj : |J| ≤ V₀*(1+‖x‖) := C.step_coefficient D hB (hb β hβ) (hp β hβ x) u c
  have he : midGap (C.hW D ν β) v x - midGap (C.kink β) v x * J =
      midGap (g ∘ C.f D β) v x - midGap (C.kink β) v x *
        fderiv ℝ g (C.f D β x) u := by
    have ht : midGap (C.hW D ν β) v x = midGap (C.wCost D ν β) v x +
        midGap (g ∘ C.f D β) v x := by
      simp only [midGap,Function.comp_apply,g]
      rw [H.poisson_step β ((tangent d).add_mem hx hv), H.poisson_step β ((tangent d).sub_mem hx hv),
        H.poisson_step β hx]
      ring
    rw [ht,C.kink_cost_gap]
    unfold J c
    ring
  have hr : |midGap (C.hW D ν β) v x - midGap (C.kink β) v x * J| ≤
      U*(1+‖x‖)*((1+‖v‖)*‖v‖^2) := by
    rw [he]
    exact C.step_remainder D hA (zero_le_one.trans hL) hP.le (H.bias_smooth β) (ha β hβ)
      (hp β hβ x) hd v
  have hs := abs_sub_le (midGap (C.hW D ν β) v x) (midGap (C.kink β) v x * J) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg hm] at hs
  refine hs.trans ?_
  rw [mul_add (_ * _) ((1+‖v‖)*‖v‖^2),mul_comm (midGap _ _ _) |J|]
  exact add_le_add (hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (by positivity)) (by positivity)))
    (mul_le_mul_of_nonneg_right (hj.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) hm)

end Support.BranchData
end Whittle
