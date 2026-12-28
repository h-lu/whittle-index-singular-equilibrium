/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RowSeries
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Reflection of the unobserved coordinates of a standard Gaussian -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open MatrixOrder
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {y : V d} {L : V d →L[ℝ] V d}

def observedSource (C : Cut d) (D : Arm d) :=
  (LinearMap.ker ((C.proj D).toLinearMap.comp (C.sample D).toLinearMap))ᗮ

theorem orthogonal_source (C : Cut d) (D : Arm d) (z : V d) :
    z ∈ (C.observedSource D)ᗮ ↔ C.proj D (C.sample D z) = 0 := by
  rw [observedSource,Submodule.orthogonal_orthogonal]
  rfl

theorem source_projection (C : Cut d) (D : Arm d) (z : V d) :
    C.proj D (C.sample D ((C.observedSource D).starProjection z)) =
      C.proj D (C.sample D z) := by
  apply Eq.symm
  rw [← sub_eq_zero,← map_sub,← map_sub,← C.orthogonal_source D]
  exact Submodule.sub_starProjection_mem_orthogonal _

theorem visible_source (hy : y ∈ C.visible D) : C.sample D y ∈ C.observedSource D := by
  apply (Submodule.mem_orthogonal _ _).mpr
  intro u hu
  change C.proj D (C.sample D u) = 0 at hu
  have he := psd_symm (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (C.cov D))) u y
  rw [← dot_inner]
  change dot u (linear (CFC.sqrt (C.cov D)) y) = _
  rw [← he]
  change dot (C.sample D u) y = 0
  exact (congrArg (dot (C.sample D u)) (proj_self hy).symm).trans
    (by rw [← C.proj_dot D,hu,dot_inner,inner_zero_left])

theorem Lifts.recover (hL : C.Lifts D L) (z : V d) :
    (C.observedSource D).starProjection (L (C.proj D (C.sample D z))) =
      (C.observedSource D).starProjection z := by
  rw [← sub_eq_zero,← map_sub,Submodule.starProjection_apply_eq_zero_iff,
    C.orthogonal_source D,map_sub,map_sub,hL _,proj_proj,sub_self]

def regress (C : Cut d) (D : Arm d) (L : V d →L[ℝ] V d) : V d →L[ℝ] V d :=
  (C.sample D).comp ((C.observedSource D).starProjection.comp L)

theorem Lifts.regress_sample (hL : C.Lifts D L) (z : V d) :
    C.regress D L (C.proj D (C.sample D z)) =
      C.sample D ((C.observedSource D).starProjection z) := by
  rw [regress,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hL.recover]

theorem sample_square (h : C.Singular D) (hD : D.Stochastic) (z : V d) :
    C.sample D (C.sample D z) = linear (C.cov D) z := by
  change linear (CFC.sqrt (C.cov D)) (linear (CFC.sqrt (C.cov D)) z) = _
  rw [← linear_mul,CFC.sqrt_mul_sqrt_self _ (h.cov_psd hD).nonneg]

theorem Lifts.regress_cov (hL : C.Lifts D L) (h : C.Singular D) (hD : D.Stochastic)
    (hy : y ∈ C.visible D) :
    C.regress D L (C.proj D (linear (C.cov D) y)) = linear (C.cov D) y := by
  rw [← sample_square h hD,hL.regress_sample,
    Submodule.starProjection_eq_self_iff.mpr (visible_source hy)]

theorem Lifts.reflect_sample (hL : C.Lifts D L) (z : V d) :
    C.sample D ((C.observedSource D).reflection z) =
      (2:ℝ) • C.regress D L (C.proj D (C.sample D z)) - C.sample D z := by
  rw [hL.regress_sample,Submodule.reflection_apply,two_smul,map_sub,map_add,two_smul]

theorem projected_reflection (C : Cut d) (D : Arm d) (z : V d) :
    C.proj D (C.sample D ((C.observedSource D).reflection z)) =
      C.proj D (C.sample D z) := by
  rw [Submodule.reflection_apply,two_smul,map_sub,map_add,map_sub,map_add,
    C.source_projection D,add_sub_cancel_right]

end Cut
end Whittle
