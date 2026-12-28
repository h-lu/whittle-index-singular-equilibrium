/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RootMaps

/-! # Identification of the noise range and positivity of its dimension -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support MatrixOrder
namespace Support.Lattice.Roots.Valid
variable {d k : ℕ} {C : Cut d} {D : Arm d} {R : Roots d k}
    (hR : R.Valid C D)
include hR

theorem cov_range (hS : D.Standard) (h : C.Singular D) :
    LinearMap.range (linear (C.cov D)) = LinearMap.range R.writeMap.toLinearMap := by
  have he : (LinearMap.range (linear (C.cov D)))ᗮ =
      (LinearMap.range R.writeMap.toLinearMap)ᗮ := by
    ext x
    rw [linear_orth (h.cov_psd hS.1),LinearMap.mem_ker,cov_kernel hS h,hR.lift_orth]
  simpa only [Submodule.orthogonal_orthogonal] using congrArg Submodule.orthogonal he

theorem in_range (hS : D.Standard) (h : C.Singular D) (x) :
    x ∈ LinearMap.range (linear (C.cov D)) ↔ R.lift (R.coordinates x) = x := by
  rw [hR.cov_range hS h]
  constructor
  · rintro ⟨z,rfl⟩
    change R.lift (R.coordinates (R.lift z)) = _
    rw [hR.left]
    rfl
  exact fun he => ⟨_,he⟩

theorem dim_pos (hS : D.Standard) (h : C.Singular D) : 0 < k := by
  obtain ⟨n,hn⟩ := h.first_observation hS
  obtain ⟨z,hz,he⟩ := hn.1
  by_contra! ht
  have hc : R.coordinates z = 0 := by
    ext i
    exact False.elim ((Nat.not_lt_zero _) (i.isLt.trans_le ht))
  have hz' := (hR.in_range hS h _).mp hz
  rw [hc,← write_apply,map_zero] at hz'
  exact he (by rw [← hz',map_zero,dot_inner,inner_zero_right])

theorem onto (hS : D.Standard) (h : C.Singular D) :
    Function.Surjective (R.readMap.comp (linear (CFC.sqrt (C.cov D))).toContinuousLinearMap) := by
  intro z
  have hm : R.lift z ∈ LinearMap.range (linear (C.cov D)) :=
    (hR.in_range hS h _).mpr (by rw [hR.left])
  rw [sqrt_range (h.cov_psd hS.1)] at hm
  obtain ⟨x,hx⟩ := hm
  refine ⟨x,?_⟩
  change R.coordinates (linear (CFC.sqrt (C.cov D)) x) = z
  rw [hx,hR.left]

end Support.Lattice.Roots.Valid
end Whittle
