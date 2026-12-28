/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TruncatedDrift
public import Solutions.Proofs.FaceContinuity

/-! # Stationary Lyapunov estimates on the full Gaussian occupation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_pos exp_le_exp)
variable {d : ℕ} {C : Cut d} {D : Arm d} {β ν r M : ℝ}
    {μ : Measure (V d × V d)} {f φ : V d → ℝ}

theorem Support.Balanced.drift (H : Support.Balanced C D β μ)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hi : Integrable φ (C.noise D))
    (hp : ∀ z, 0 ≤ φ z) (hr : r < 1)
    (hd : ∀ᵐ z ∂μ.prod (C.noise D), f (C.successor D z) ≤ r * f z.1.1 + (1-r)*φ z.2) :
    Integrable f μ.fst ∧ ∫ x, f x ∂μ.fst ≤ ∫ z, φ z ∂C.noise D := by
  have := H.1
  let X := fun z : (V d × V d) × V d => z.1.1
  have hx : Measurable X := measurable_fst.comp measurable_fst
  have he : (μ.prod (C.noise D)).map X = μ.fst := by
    unfold X
    rw [← Function.comp_def (f := Prod.fst) (g := Prod.fst),
      ← Measure.map_map measurable_fst measurable_fst,measurePreserving_fst.map_eq]
    rfl
  have hy : (μ.prod (C.noise D)).map (C.successor D) = μ.fst := H.2.2.2
  have ht : (μ.prod (C.noise D)).map (f ∘ X) =
      (μ.prod (C.noise D)).map (f ∘ C.successor D) := by
    rw [← Measure.map_map hf.measurable hx,← Measure.map_map hf.measurable
      (C.successor_cont D).measurable,he,hy]
  have hm := stationary_drift (hf.measurable.comp hx)
    (hf.measurable.comp (C.successor_cont D).measurable) (fun _ => hn _) (fun _ => hn _)
    ht (hi.comp_snd μ) (fun _ => hp _) hr hd
  rw [← he,integrable_map_measure hf.aestronglyMeasurable hx.aemeasurable,
    integral_map hx.aemeasurable hf.aestronglyMeasurable]
  refine ⟨hm.1,hm.2.trans_eq ?_⟩
  rw [integral_prod _ (hi.comp_snd μ)]
  simp only [integral_const,probReal_univ,one_smul]

namespace Cut
theorem occupations_iff : μ ∈ C.occupations D ν β ↔ Support.Balanced C D β μ ∧
    ∀ᵐ z ∂μ, z.2 ∈ C.minimizers D ν β z.1 := by
  constructor
  · rintro ⟨hi,hj,hk,hl⟩
    exact ⟨⟨hi,hj,hk.mono fun _ hv => ⟨hv.1,hv.2.1⟩,hl⟩,hk.mono fun _ hv => hv.2⟩
  rintro ⟨⟨hi,hj,hk,hl⟩,hm⟩
  exact ⟨hi,hj,(hk.and hm).mono fun _ hv => ⟨hv.1.1,hv.2⟩,hl⟩

theorem Candidate.nonempty_occupations {K : ℝ}
    (H : C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β))
    (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν) :
    (C.occupations D ν β).Nonempty := by
  obtain ⟨μ,hμ,he⟩ := H.occupation h hS hs
  exact ⟨μ,occupations_iff.mpr ⟨hμ,(hμ.2.2.1.and he).mono fun _ hz =>
    mem_minimizers.mpr ⟨hz.1.2,hz.2⟩⟩⟩

theorem StableControl.arrival {W : V d → ℝ}
    (S : C.StableControl D ν β (C.JOpt D ν β) (C.v D ν β) W M r)
    (hD : D.Stochastic) {x u z : V d} (hx : x ∈ tangent d)
    (hu : u ∈ C.minimizers D ν β x) (hz : z ∈ tangent d) :
    W (C.drift D x u + z) ≤ r*W x + M*(1+‖z‖) := by
  have hh := C.drift_mem hD hx u
  have ha := (S.step x hx u hu.1 0 le_rfl (by rw [(mem_minimizers.mp hu).2,add_zero])).1
  have hb := (le_abs_self _).trans (S.lip _ ((tangent d).add_mem hh hz) _ hh)
  rw [add_sub_cancel_left] at hb
  linarith only [ha,hb]

end Cut
end Whittle
