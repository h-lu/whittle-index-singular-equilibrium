/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VisibleNoise
public import Whittle.Support.Correction

/-! # A continuous extension of both projected transitions along the invisible fibers -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ} {i : Branch}
    {μ : Measure (V d)} {x u : V d}

theorem Cut.priority_mean (C : Cut d) (D : Arm d) (ν β : ℝ) (x : V d) :
    C.projectedMean D ν β .priority x = C.proj D (C.f D β x) := by
  have he : Classical.epsilon (fun u => u ∈ C.face D ν β .priority x) = C.w β x :=
    Classical.epsilon_spec (p := fun u => u ∈ C.face D ν β .priority x) ⟨_,rfl⟩
  rw [projectedMean,he,f]

namespace Support.BranchData

variable (H : BranchData C D ν i)
include H

theorem mean_cont :
    Continuous (fun z : ℝ × V d => C.projectedMean D ν z.1 i (C.proj D z.2)) := by
  cases i with
  | priority =>
    simp only [Cut.priority_mean]
    have hp : Continuous (fun z : ℝ × V d => (z.1,C.proj D z.2)) :=
      continuous_fst.prodMk ((C.proj D).continuous.comp continuous_snd)
    have ht := (C.proj D).continuous.comp ((C.f_cont D).comp hp)
    simpa only [Function.comp_def] using ht
  | optimum =>
    obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
    exact (T.mean_cost_cont H.2.1 H.1 H.2.2.2 H.2.2.1).snd

theorem mean_face (hx : x ∈ tangent d) (hu : u ∈ C.face D ν β i (C.proj D x)) :
    C.projectedMean D ν β i (C.proj D x) = C.proj D (C.drift D x u) := by
  cases i with
  | priority =>
    rw [Cut.priority_mean,show u = C.w β (C.proj D x) from hu,C.proj_drift H.1.1 hx]
    rfl
  | optimum =>
    obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
    exact ((T.optimal H.2.1 H.1 H.2.2.2 β).common_projected H.2.1 H.1 H.2.2.2 H.2.2.1 hx hu).2.symm

end Support.BranchData

namespace Cut
def visibleStep (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (z : V d × V d) :=
  C.nextY D ν β i (C.proj D z.1) z.2

def visibleEvolution (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (μ : Measure (V d)) :=
  (μ.prod (C.noise D)).map (C.visibleStep D ν β i)

theorem visible_eq (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch)
    (hc : carriedBy (C.visible D) μ) :
    C.visibleEvolution D ν β i μ =
      (μ.prod (C.noise D)).map (fun z => C.nextY D ν β i z.1 z.2) := by
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc] with z hz
  rw [visibleStep,proj_self hz]

theorem YInvariant.fixed (hi : C.YInvariant D ν β i μ) : C.visibleEvolution D ν β i μ = μ :=
  (C.visible_eq D ν β i hi.2.1).trans hi.2.2

end Cut

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem visible_cont :
    Continuous (fun z : ℝ × V d × V d => C.visibleStep D ν z.1 i z.2) :=
  (H.mean_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).add
    ((C.proj D).continuous.comp (continuous_snd.comp continuous_snd))

theorem step_cont (β : ℝ) : Continuous (C.visibleStep D ν β i) := by
  have hc : Continuous (fun z : V d × V d => (β,z)) := continuous_const.prodMk continuous_id
  have ht := H.visible_cont.comp hc
  simpa only [Function.comp_def] using ht

theorem evolve_total (β : ℝ) (μ : Measure (V d)) :
    C.visibleEvolution D ν β i μ Set.univ = μ Set.univ := by
  rw [Cut.visibleEvolution,Measure.map_apply (H.step_cont β).measurable MeasurableSet.univ,
    Set.preimage_univ,← Set.univ_prod_univ,Measure.prod_prod,measure_univ (μ := C.noise D),mul_one]

theorem evolve_apply (β : ℝ) (μ : Measure (V d)) {A : Set (V d)} (ha : MeasurableSet A) :
    C.visibleEvolution D ν β i μ A =
      ∫⁻ y, C.arrival D (C.projectedMean D ν β i (C.proj D y)) A ∂μ := by
  rw [Cut.visibleEvolution,Measure.map_apply (H.step_cont β).measurable ha,
    Measure.prod_apply (ha.preimage (H.step_cont β).measurable)]
  apply lintegral_congr
  intro y
  rw [Cut.arrival,Measure.map_apply (C.arrival_meas D _) ha]
  rfl

end Support.BranchData
end Whittle
