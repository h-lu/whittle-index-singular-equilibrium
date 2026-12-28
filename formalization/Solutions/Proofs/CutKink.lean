/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TestedInversion
public import Solutions.Proofs.Hinge

/-! # The one convex hinge controls both linear pieces of the priority equation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {d : ℕ} {C : Cut d} {D : Arm d} {β ν : ℝ} {x v : V d}
open Support

namespace Cut

def kink (C : Cut d) (β : ℝ) (x : V d) := max (β - dot C.H x) 0

theorem kink_lip (C : Cut d) (β : ℝ) : ValueLip (C.kink β) ‖C.H‖ := by
  refine ⟨norm_nonneg _,fun x y => ?_⟩
  rw [kink,kink]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left,← dot_sub,norm_sub_rev x y]
  exact abs_dot _ _

theorem kink_convex (C : Cut d) (β : ℝ) : ConvexOn ℝ Set.univ (C.kink β) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb he
  simp only [kink,smul_eq_mul,dot_add,dot_smul]
  apply max_le
  · have hx := mul_le_mul_of_nonneg_left (le_max_left (β-dot C.H x) 0) ha
    have hy := mul_le_mul_of_nonneg_left (le_max_left (β-dot C.H y) 0) hb
    linarith only [hx,hy,congrArg (fun t => t*β) he]
  exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

theorem kink_cost (C : Cut d) (D : Arm d) (ν β : ℝ) (x : V d) :
    C.wCost D ν β x = C.cost D ν C.j*(dot C.H x-β) +
      (C.cost D ν C.j+C.cost D ν C.ell)*C.kink β x := by
  rw [C.wCost_eq,kink]
  rcases le_total (dot C.H x) β with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
  ring

theorem kink_cost_gap (C : Cut d) (D : Arm d) (ν β : ℝ) (v x : V d) :
    midGap (C.wCost D ν β) v x =
      (C.cost D ν C.j+C.cost D ν C.ell)*midGap (C.kink β) v x := by
  simp only [midGap,kink_cost,dot_add,dot_sub]
  ring

theorem kink_step_gap (C : Cut d) (D : Arm d) (β : ℝ) (v x : V d) :
    C.f D β (x+v) - C.f D β x + (C.f D β (x-v) - C.f D β x) =
      midGap (C.kink β) v x • (C.change D C.j + C.change D C.ell) := by
  simp only [hinge,midGap,kink,dot_add,dot_sub,map_add,map_sub]
  module

end Cut

theorem Support.BranchData.poisson_step (H : BranchData C D ν .priority) (β : ℝ)
    (hx : x ∈ tangent d) :
    C.hW D ν β x = C.wCost D ν β x - C.JW D ν β +
      C.projectedSmooth D (C.hW D ν β) (C.f D β x) := by
  have ht := (Proofs.poisson _ _ _ H.1 H.2.1 H.2.2.2.1 H.2.2.1 ν H.2.2.2.2).2.1 β x hx
  rw [(H.2.1.hW_proj H.1.1 ν β).projected_eq H.2.1 H.1.1 (C.f_mem H.1.1 β hx)]
  exact sub_eq_iff_eq_add.mp ht.2.2.2

end Whittle
