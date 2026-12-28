/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VisibleUnique

/-! # Projecting a balanced state or state-action law to the unique visible invariant -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β c M : ℝ} {i : Branch}
    {μ : Measure (V d)} {ρ : Measure (V d × V d)}

theorem Support.SquareTail.project (ht : SquareTail μ c M) (hc : 0 < c) (C : Cut d)
    (D : Arm d) : SquareTail (μ.map (C.proj D)) c M := by
  have hi : Integrable (fun x => sqWeight c (C.proj D x)) μ ∧
      (∫ x, sqWeight c (C.proj D x) ∂μ) ≤ M := by
    have hb (x) : sqWeight c (C.proj D x) ≤ sqWeight c x :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (C.norm_proj D x) 2) hc.le)
    have hj := ht.1.mono_nonneg ((sqWeight_cont d c).comp (C.proj D).continuous).aestronglyMeasurable
      (ae_of_all _ fun _ => (sqWeight_pos _ _).le) (ae_of_all _ hb)
    exact ⟨hj,(integral_mono hj ht.1 hb).trans ht.2⟩
  change Integrable (sqWeight c) (μ.map (C.proj D)) ∧ (∫ x, sqWeight c x ∂μ.map (C.proj D)) ≤ M
  rw [integrable_map_measure (sqWeight_cont d c).aestronglyMeasurable
      (C.proj D).continuous.aemeasurable,
    integral_map (C.proj D).continuous.aemeasurable (sqWeight_cont d c).aestronglyMeasurable]
  exact hi

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem project_invariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → V d} {T : Ω × V d → V d} (hx : Measurable X) (ht : Measurable T)
    (he : (P.prod (C.noise D)).map T = P.map X)
    (hm : ∀ᵐ p ∂P.prod (C.noise D), C.proj D (T p) =
      C.nextY D ν β i (C.proj D (X p.1)) p.2) :
    C.YInvariant D ν β i ((P.map X).map (C.proj D)) := by
  have hc := (C.proj D).continuous.measurable
  have ha : carriedBy (C.visible D) ((P.map X).map (C.proj D)) :=
    (ae_map_iff hc.aemeasurable (C.visible D).isClosed_of_finiteDimensional.measurableSet).mpr
      (ae_of_all _ fun _ => C.proj_mem _ _)
  have hprob : IsProbabilityMeasure ((P.map X).map (C.proj D)) :=
    ⟨by rw [Measure.map_apply hc MeasurableSet.univ,Set.preimage_univ,
      Measure.map_apply hx MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  refine ⟨hprob,ha,?_⟩
  rw [← C.visible_eq D ν β i ha,Cut.visibleEvolution]
  have hq := Measure.map_prod_map P (C.noise D) (hc.comp hx) measurable_id
  rw [Measure.map_id] at hq
  rw [Measure.map_map hc hx,hq,Measure.map_map (H.step_cont β).measurable
    ((hc.comp hx).prodMap measurable_id),← Measure.map_map hc hx,← he,Measure.map_map hc ht]
  apply Measure.map_congr
  filter_upwards [hm] with p hp
  change C.nextY D ν β i (C.proj D (C.proj D (X p.1))) p.2 = C.proj D (T p)
  rw [Cut.proj_proj,hp]

theorem project_opt (H' : i = .optimum) (hρ : ρ ∈ C.occupations D ν β) :
    C.YInvariant D ν β i (ρ.fst.map (C.proj D)) := by
  subst i
  have := hρ.1
  have hs : (ρ.prod (C.noise D)).map (C.successor D) = ρ.map Prod.fst := hρ.2.2.2
  apply H.project_invariant measurable_fst (C.successor_cont D).measurable hs
  obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρ.2.2.1] with p hp
  have hh := hp.2
  rw [(T.optimal H.2.1 H.1 H.2.2.2 β).minima_projection H.2.1 H.1.1 hp.1] at hh
  rw [Cut.successor,map_add,Cut.nextY,H.mean_face hp.1 hh]

theorem project_priority (H' : i = .priority) (hμ : C.WInvariant D β μ) :
    C.YInvariant D ν β i (μ.map (C.proj D)) := by
  subst i
  have := hμ.1
  have hs : (μ.prod (C.noise D)).map (fun z => C.f D β z.1 + z.2) = μ.map id := by
    rw [Measure.map_id]
    exact hμ.2.2
  have ht := H.project_invariant measurable_id (C.step_cont D β).measurable hs
    (β := β) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.2.1] with p hp
      rw [map_add,Cut.nextY,Cut.priority_mean,C.proj_f H.1.1 hp]
      rfl)
  rwa [Measure.map_id] at ht

end Support.BranchData
end Whittle
