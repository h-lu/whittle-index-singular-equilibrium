/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FixedMarginal

/-! # Propagating a measurable selector from the stationary visible law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ} {σ : Selector d}
    {μ : Measure (V d)}

def graphLaw (σ : Selector d) (μ : Measure (V d)) := μ.map (fun x => (id x, σ x))

theorem graphLaw_prob [IsProbabilityMeasure μ] (hσ : Measurable σ) :
    IsProbabilityMeasure (graphLaw σ μ) :=
  ⟨by rw [graphLaw,Measure.map_apply (measurable_id.prodMk hσ) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

theorem graphLaw_fst (hσ : Measurable σ) (μ : Measure (V d)) :
    (graphLaw σ μ).fst = μ := by
  rw [graphLaw,Measure.fst_map_prodMk measurable_id hσ,Measure.map_id]

namespace Cut

def advance (C : Cut d) (D : Arm d) (σ : Selector d) (p : V d × V d) :=
  C.drift D p.1 (σ p.1) + p.2

theorem advance_meas (C : Cut d) (D : Arm d) (hσ : Measurable σ) :
    Measurable (C.advance D σ) :=
  ((C.drift_cont D).measurable.comp (measurable_fst.prodMk (hσ.comp measurable_fst))).add
    measurable_snd

theorem graphLaw_step (C : Cut d) (D : Arm d) (hσ : Measurable σ) (μ : Measure (V d)) :
    ((graphLaw σ μ).prod (C.noise D)).map (C.successor D) =
      (μ.prod (C.noise D)).map (C.advance D σ) := by
  have h := Measure.map_prod_map μ (C.noise D) (measurable_id.prodMk hσ) measurable_id
  rw [Measure.map_id] at h
  rw [graphLaw,h,Measure.map_map (C.successor_cont D).measurable
    ((measurable_id.prodMk hσ).prodMap measurable_id)]
  rfl

def traceLaw (C : Cut d) (D : Arm d) (ν β : ℝ) (σ : Selector d) : ℕ → Measure (V d)
  | 0 => projectedLaw C D ν β .optimum
  | n+1 => ((C.traceLaw D ν β σ n).prod (C.noise D)).map (C.advance D σ)

end Cut

namespace Support.BranchData
variable (H : BranchData C D ν .optimum) (hσ : C.LinearSelects D ν β σ)
include H hσ

theorem trace_info (n) :
    let P := C.traceLaw D ν β σ n
    IsProbabilityMeasure P ∧ carriedBy (tangent d) P ∧
      P.map (C.proj D) = projectedLaw C D ν β .optimum := by
  have hi := H.invariant β
  induction n with
  | zero =>
    rw [Cut.traceLaw]
    exact ⟨hi.1,hi.2.1.mono fun _ hy => Cut.visible_mem hy,
      (Measure.map_congr (g := id) (hi.2.1.mono fun _ hy => Cut.proj_self hy)).trans Measure.map_id⟩
  | succ n ih =>
    dsimp only [Cut.traceLaw]
    obtain ⟨hp,ht,he⟩ := ih
    have hm := C.advance_meas D hσ.1.1
    refine ⟨⟨by rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩,?_,?_⟩
    · apply (ae_map_iff hm.aemeasurable (tangent d).isClosed_of_finiteDimensional.measurableSet).mpr
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
        Measure.quasiMeasurePreserving_snd.ae (H.2.1.centered H.1.1).2.1] with p hx hz
      exact (tangent d).add_mem (C.drift_mem H.1.1 hx _) hz
    have hc := (C.proj D).continuous.measurable
    have he' := Measure.map_prod_map (C.traceLaw D ν β σ n) (C.noise D) hc measurable_id
    rw [Measure.map_id,he] at he'
    rw [Measure.map_map hc hm,← hi.fixed,Cut.visibleEvolution,he',
      Measure.map_map (H.step_cont β).measurable (hc.prodMap measurable_id)]
    apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with p hp
    have hu : σ p.1 ∈ C.face D ν β .optimum (C.proj D p.1) := by
      rw [← (hσ.2 p.1 hp).1]
      exact hσ.1.2 _ (C.proj_tangent _ _)
    change C.proj D (C.drift D p.1 (σ p.1) + p.2) =
      C.nextY D ν β .optimum (C.proj D (C.proj D p.1)) p.2
    rw [map_add,Cut.proj_proj,Cut.nextY,H.mean_face hp hu]

theorem trace_graph (n) :
    (graphLaw σ (C.traceLaw D ν β σ n)).map (fun z => (C.proj D z.1,z.2)) =
      graphLaw σ (projectedLaw C D ν β .optimum) := by
  obtain ⟨_,ht,he⟩ := H.trace_info hσ n
  have hc := (C.proj D).continuous.measurable
  have hg := measurable_id.prodMk hσ.1.1
  have hm : Measurable (fun z : V d × V d => (C.proj D z.1,z.2)) :=
    (hc.comp measurable_fst).prodMk measurable_snd
  rw [graphLaw,graphLaw,Measure.map_map hm hg,
    ← he,Measure.map_map hg hc]
  exact Measure.map_congr (ht.mono fun x hx => Prod.ext rfl (hσ.2 x hx).1.symm)

end Support.BranchData
end Whittle
