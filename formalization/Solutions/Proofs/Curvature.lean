/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.UnitGap

/-! # Gaussian lower bound on the projected Hessian -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Cut Support
open Real (exp exp_pos)

theorem Proofs.curvature : CurvatureGoal := by
  intro d D C ν hS h hs hr R _
  obtain ⟨L,hL⟩ := hr.lift h hS.1
  obtain ⟨T⟩ := h.trackingData hS ν
  obtain ⟨c,hc,hmin⟩ := T.unit_lower h hS hs hr R
  let B := shiftRate L
  refine ⟨exp (-B)*c,B,mul_pos (exp_pos _) hc,shiftRate_pos L,?_⟩
  intro β hβ
  have H := T.optimal h hS hs β
  refine ⟨H.strict_projected h hS hs hr,?_⟩
  intro m hm
  let f := C.projectedSmooth D (C.v D ν β)
  have hu (v : V d) (hv : v ∈ C.visible D) (hn : ‖v‖ = 1) :
      exp (-B)*c * exp (-B*‖C.proj D m‖^2) ≤ diagonal 2 f m v := by
    rw [mul_right_comm,← Real.exp_add,show -B+-B*‖C.proj D m‖^2 =
      -B*(1+‖C.proj D m‖^2) by ring]
    have ha := mul_le_mul_of_nonneg_left (hmin β hβ _ hv hn)
      (exp_pos (-B*(1+‖C.proj D m‖^2))).le
    refine ha.trans (diagonal_lower (H.smooth_input.smooth hL) ?_)
    intro n
    have hw := (tangent d).smul_mem ((1/2:ℝ)^n) (visible_mem hv)
    unfold midGap
    rw [H.normal.factor.projected_eq h hS.1 ((tangent d).add_mem hm hw),
        H.normal.factor.projected_eq h hS.1 ((tangent d).sub_mem hm hw),
        H.normal.factor.projected_eq h hS.1 hm]
    exact H.dyadic h hS hL hm n (visible_mem hv) (tangent d).zero_mem (by rw [norm_zero,zero_add,hn])
  intro v hv
  rw [← diagonal_two]
  by_cases hz : v = 0
  · simp [hz,diagonal,iteratedFDeriv_two_apply]
  have hn := norm_ne_zero_iff.mpr hz
  have ht := hu (‖v‖⁻¹ • v) ((C.visible D).smul_mem _ hv)
    (by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn])
  have he := mul_le_mul_of_nonneg_right ht (sq_nonneg ‖v‖)
  rw [diagonal_smul,inv_pow,mul_comm ((‖v‖^2)⁻¹),mul_assoc (diagonal 2 f m v),inv_mul_cancel₀ (pow_ne_zero _ hn),mul_one] at he
  exact he

end Whittle
