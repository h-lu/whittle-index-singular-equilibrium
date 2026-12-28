/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LocalRows
public import Solutions.Proofs.ProfileSeries

/-! # Geometric convergence and linearity of the continuation rows -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ} {i : Branch} {y : V d}
    (H : BranchData C D ν i)
include H

theorem row_profile (x : V d) :
    C.SeriesProfile D (rowDegree i) (fun β y => C.rowSeries D ν β i y x) := by
  refine ⟨fun n => (H.series_rows n).profile x,?_⟩
  intro R hR
  obtain ⟨L,r,hL,hr,hr',hd⟩ := C.decay H.1.1 H.1.2.1
  obtain ⟨A,hA,ha⟩ := H.row_iterations hR
  obtain ⟨B,hB,hb⟩ := H.state_rows.growth hR
  refine ⟨A*B*L*‖C.center x‖,r,by positivity,hr,hr',?_⟩
  intro β hβ y hy n
  let v := (C.A D ^ n) (C.center x)
  have ht := ha β hβ (B*‖v‖) (by positivity) (fun z => C.stateRow D ν β i z v)
    (fun z hz => hb β hβ z hz v) n y hy
  have hv : ‖v‖ ≤ L*r^n*‖C.center x‖ := hd _ (Cut.center_mem H.2.1 _) n
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hB) hA.le).trans_eq (by ring)

theorem B0_rows : C.Rows D (rowDegree i) (fun β => C.B0 D ν β i) := by
  refine ⟨?_,fun x => (H.row_profile x).profile⟩
  intro β y hy
  have hs (x) := (H.row_profile x).summable β hy
  have hl (n) := (H.series_rows n).linear β y hy
  refine ⟨{ toFun := C.B0 D ν β i y
            map_add' := ?_
            map_smul' := ?_ },rfl⟩
  · intro x v
    rw [Cut.B0,Cut.B0,Cut.B0,← (hs x).tsum_add (hs v)]
    apply tsum_congr
    intro n
    obtain ⟨L,he⟩ := hl n
    exact (congrFun he (x+v)).trans ((map_add L x v).trans
      (congrArg₂ (·+·) (congrFun he x).symm (congrFun he v).symm))
  · intro c x
    rw [Cut.B0,Cut.B0,RingHom.id_apply,smul_eq_mul,← tsum_mul_left]
    apply tsum_congr
    intro n
    obtain ⟨L,he⟩ := hl n
    exact (congrFun he (c • x)).trans ((map_smul L c x).trans
      (congrArg (c*·) (congrFun he x).symm))

theorem d0_rows : C.Rows D (rowDegree i) (fun β => C.d0 D ν β i) :=
  H.action_rows.add ((H.B0_rows.kernel H).comp (C.B D))

theorem B0_p (β : ℝ) (hy : y ∈ C.visible D) : C.B0 D ν β i y C.p = 0 := by
  unfold Cut.B0
  rw [← tsum_zero (α := ℝ) (β := ℕ)]
  apply tsum_congr
  intro n
  obtain ⟨L,hl⟩ := (H.state_rows.iterate H n).linear β y hy
  rw [Cut.rowSeries,Cut.center_p H.2.1,map_zero]
  exact (congrFun hl 0).trans (map_zero L)

theorem B0_identity (β : ℝ) (hy : y ∈ C.visible D) {x : V d} (hx : x ∈ tangent d) :
    C.B0 D ν β i y x = C.stateRow D ν β i y x +
      C.Ykernel D ν β i (fun z => C.B0 D ν β i z (C.A D x)) y := by
  unfold Cut.B0
  rw [((H.row_profile x).summable β hy).tsum_eq_zero_add,
    (H.row_profile (C.A D x)).kernel ν β i y]
  congr 1
  · rw [Cut.rowSeries,Cut.center_eq hx,pow_zero,one_apply_eq_self,Function.iterate_zero_apply]
  apply tsum_congr
  intro n
  rw [Cut.rowSeries,Cut.center_eq hx,pow_succ,mul_apply_eq_comp,Function.iterate_succ_apply']
  simp only [Cut.rowSeries,Cut.center_eq (C.A_mem H.1.1 hx)]

end Support.BranchData

theorem Proofs.rows : RowGoal := by
  intro d D C ν i H β
  exact ⟨fun _ hx _ hu => ⟨H.mean_face hx hu,H.correction_eq hx hu⟩,
    fun y hy => ⟨H.B0_rows.linear β y hy,H.d0_rows.linear β y hy,
      H.B0_p β hy,fun _ hx => H.B0_identity β hy hx⟩⟩

end Whittle
