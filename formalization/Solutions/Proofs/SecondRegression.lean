/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SecondBias

/-! # Full Gaussian smoothing of the affine row and visible potential -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open scoped ContDiff
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν : ℝ} {i : Branch}

namespace Cut
def innovationRemainder (C : Cut d) (D : Arm d) (L : V d →L[ℝ] V d) : V d →L[ℝ] V d :=
  1 - (C.regress D L).comp (C.proj D)
end Cut

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem row_smooth_eq {L : V d →L[ℝ] V d} (hL : C.Lifts D L) (β : ℝ) (m : V d) :
    C.smooth D (C.rowBias D ν β i) m =
      C.projectedSmooth D (fun y => C.B0 D ν β i y (C.regress D L y)) m +
      ∑ j, C.innovationRemainder D L m j *
        C.projectedSmooth D (fun y => C.B0 D ν β i y (e j)) m := by
  have he := H.B0_rows.affine_integral hL β m m
  rw [H.B0_rows.average_expand] at he
  exact he

theorem second_smooth (β : ℝ) : ContDiff ℝ ∞ (C.smooth D (secondBias C D ν β i)) := by
  obtain ⟨L,hL⟩ := H.2.2.1.lift H.2.1 H.1.1
  rw [show C.smooth D (secondBias C D ν β i) = _ from funext (H.second_smooth_eq β)]
  simp_rw [H.row_smooth_eq hL]
  refine ContDiff.add (ContDiff.add ((H.B0_rows.evaluate (C.regress D L)).smooth hL β)
    (ContDiff.sum fun j _ => ?_)) (H.visible_profile.smooth hL β)
  have hj : ContDiff ℝ ∞ (fun m => C.innovationRemainder D L m j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (C.innovationRemainder D L)).contDiff
  exact hj.mul ((H.B0_rows.profile (e j)).smooth hL β)

end Support.BranchData

theorem Proofs.regression : RegressionGoal := by
  intro d D C ν i H
  obtain ⟨L,hL⟩ := H.2.2.1.lift H.2.1 H.1.1
  refine ⟨(C.regress D L).toLinearMap,fun _ hy => hL.regress_cov H.2.1 H.1.1 hy,?_⟩
  intro β m _
  have h1 : Integrable (fun z => C.B0 D ν β i (C.proj D (m+z))
        (m+C.regress D L (C.proj D z))) (C.noise D) :=
    H.B0_rows.integral β m m ((C.regress D L).comp (C.proj D))
  have h2 := (H.visible_profile.shift β m).integrable
  refine ⟨h1.add h2,?_⟩
  rw [H.second_smooth_eq,Cut.projected_formula]
  exact (congrArg (· + _) (H.B0_rows.regress_integral hL β m m)).trans (integral_add h1 h2).symm

end Whittle
