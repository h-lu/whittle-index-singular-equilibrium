/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ProjectedEvolution

/-! # A single closed affine slice supports all invariant probabilities -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {β : ℝ} {μ : Measure (V d)}

def slice (C : Cut d) (D : Arm d) (β : ℝ) : Set (V d) :=
  {x | x - C.origin D β ∈ C.reachable D}

theorem slice_closed (C : Cut d) (D : Arm d) (β : ℝ) : IsClosed (C.slice D β) :=
  (C.reachable D).isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)

theorem slice_nonempty (C : Cut d) (D : Arm d) (β : ℝ) : (C.slice D β).Nonempty :=
  ⟨C.origin D β,by simp [slice]⟩

theorem slice_sub (C : Cut d) (hS : D.Standard) (β : ℝ) : C.slice D β ⊆ tangent d := by
  intro x hx
  have ht := C.reachable_mem hS.1 (show x - C.origin D β ∈ C.reachable D from hx)
  change x ∈ tangent d
  simpa only [sub_add_cancel] using (tangent d).add_mem ht (C.origin_mem hS β)

theorem Singular.slice_ae (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (hI : C.WInvariant D β μ) : ∀ᵐ x ∂μ, x ∈ C.slice D β := by
  have := hI.1
  obtain ⟨k,_,hk⟩ := h.half hS hu
  let p := fun x => C.remainder D (x - C.origin D β)
  have hp : Measurable p := (C.remainder D).measurable.comp (measurable_id.sub measurable_const)
  have hP : MeasurePreserving (C.reduced D) (μ.map p) (μ.map p) :=
    ⟨(C.reduced_cont D).measurable,h.reduced_stat hS hu hI⟩
  have hc := (C.reduced_cont D).iterate k
  have he : ∀ᵐ y ∂μ.map p, ‖(C.reduced D)^[k] y‖ ≤ ‖y‖/2 := by
    rw [ae_map_iff hp.aemeasurable (isClosed_le hc.norm (continuous_norm.div_const 2)).measurableSet]
    filter_upwards [hI.2.1] with x hx
    have hpx : p x ∈ tangent d := by
      have ht := C.reachable_mem hS.1 (C.diff_remainder D (x - C.origin D β))
      simpa only [sub_sub_cancel] using (tangent d).sub_mem
        ((tangent d).sub_mem hx (C.origin_mem hS β)) ht
    have hproj : C.remainder D (p x) = p x :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    have he := h.reduced_iterate hS (p x) k
    rw [hproj] at he
    rw [he]
    exact (Submodule.norm_starProjection_apply_le _ _).trans (hk _ hpx)
  have ht := contracting_invariant hc (hP.iterate k).map_eq he
  filter_upwards [ae_of_ae_map hp.aemeasurable ht] with x hx
  exact (C.remainder_ker D).mp hx

end Cut
end Whittle
