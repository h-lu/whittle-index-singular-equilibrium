/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RowProfile

/-! # State, action and skew terms of the affine second-order cost -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d n : ℕ} {C : Cut d} {D : Arm d} {ν : ℝ} {i : Branch}

namespace Cut
def centering (C : Cut d) : V d →ₗ[ℝ] V d where
  toFun := C.center
  map_add' := by simp only [center,mass_add,add_smul]; intros; abel
  map_smul' := by intro c x; simp only [center,mass_smul,mul_smul,RingHom.id_apply,smul_sub]

theorem center_mem (h : C.Singular D) (x : V d) : C.center x ∈ tangent d := by
  rw [mem_tangent,center,mass_sub,mass_smul,h.1.2.2.1.2,mul_one,sub_self]

theorem center_p (h : C.Singular D) : C.center C.p = 0 := by
  rw [center,h.1.2.2.1.2,one_smul,sub_self]

theorem center_eq {x : V d} (hx : x ∈ tangent d) : C.center x = x := by
  rw [mem_tangent] at hx
  rw [center,hx,zero_smul,sub_zero]

end Cut

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem jet_profile (hn : n ≠ 0) (L : Jet d n →L[ℝ] ℝ) :
    C.Profile D (rowDegree i) (fun β y =>
      L (iteratedFDeriv ℝ n (C.projectedSmooth D (C.bias D ν β i)) (C.projectedMean D ν β i y))) := by
  refine ⟨L.continuous.comp (H.joint_mean_derivative n),?_⟩
  intro R hR
  obtain ⟨A,hA,ha⟩ := H.mean_derivative hR hn
  refine ⟨‖L‖*A,by positivity,fun β hβ y hy => ?_⟩
  rw [← Real.norm_eq_abs,mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ha β hβ y hy) (norm_nonneg L))

theorem second_rows (S : CovFamily d) :
    C.Rows D (rowDegree i) (fun β y => secondForm S
      (iteratedFDeriv ℝ 2 (C.projectedSmooth D (C.bias D ν β i)) (C.projectedMean D ν β i y))) :=
  ⟨fun _ _ _ => ⟨ContinuousLinearMap.toLinearMap _,rfl⟩,
    fun x => H.jet_profile (by decide) ((secondForm S).flip x)⟩

theorem state_rows : C.Rows D (rowDegree i) (fun β => C.stateRow D ν β i) := by
  have ht := H.second_rows (C.baseCov D)
  have he (β y) : C.stateRow D ν β i y = secondForm (C.baseCov D)
      (iteratedFDeriv ℝ 2 (C.projectedSmooth D (C.bias D ν β i)) (C.projectedMean D ν β i y)) :=
    funext fun x => (secondForm_apply _ _ _ _).symm
  exact (show (fun β => C.stateRow D ν β i) = _ from funext fun β => funext (he β)).symm ▸ ht

theorem action_rows : C.Rows D (rowDegree i) (fun β => C.actionRow D ν β i) := by
  have ht := H.second_rows (C.deltaCov D)
  have he (β y) : C.actionRow D ν β i y = secondForm (C.deltaCov D)
      (iteratedFDeriv ℝ 2 (C.projectedSmooth D (C.bias D ν β i)) (C.projectedMean D ν β i y)) :=
    funext fun u => (secondForm_apply _ _ _ _).symm
  exact (show (fun β => C.actionRow D ν β i) = _ from funext fun β => funext (he β)).symm ▸ ht

theorem skew_profile : C.Profile D (rowDegree i) (fun β => C.skewTerm D ν β i) := by
  have ht := H.jet_profile (by decide) (thirdForm (C.third D))
  simp only [thirdForm_apply] at ht
  exact ht

theorem series_rows (n : ℕ) :
    C.Rows D (rowDegree i) (fun β y x => C.rowSeries D ν β i y x n) :=
  (H.state_rows.iterate H n).comp ((C.A D ^ n).comp C.centering)

end Support.BranchData
end Whittle
