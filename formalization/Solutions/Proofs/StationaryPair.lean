/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RowBalance

/-! # Full stationary pairs for the priority and optimal branches -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ} {i : Branch}
    {ρ : Measure (V d × V d)}

namespace Cut

structure StationaryPair (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch)
    (ρ : Measure (V d × V d)) : Prop where
  prob : IsProbabilityMeasure ρ
  face : ∀ᵐ z ∂ρ, z.1 ∈ tangent d ∧ z.2 ∈ C.face D ν β i (C.proj D z.1)
  fixed : (ρ.prod (C.noise D)).map (C.successor D) = ρ.fst
  projection : ρ.fst.map (C.proj D) = projectedLaw C D ν β i
  tail : ∃ c M, 0 < c ∧ SquareTail ρ.fst c M

theorem w_measurable (C : Cut d) (β : ℝ) : Measurable (C.w β) :=
  (C.w_cont.comp (continuous_const.prodMk continuous_id)).measurable

theorem StationaryPair.stationary_test (h : C.StationaryPair D ν β i ρ)
    {f : V d → ℝ} (hf : Continuous f) (hi : Integrable f ρ.fst) :
    Integrable (C.after D f) ρ ∧ (∫ z, C.after D f z ∂ρ) = ∫ z, f z.1 ∂ρ := by
  have := h.prob
  have hm := (C.successor_cont D).aemeasurable (μ := ρ.prod (C.noise D))
  have hj := ((integrable_map_measure hf.aestronglyMeasurable hm).mp (h.fixed.symm ▸ hi))
  refine ⟨hj.integral_prod_left,?_⟩
  rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    show ρ.map Prod.fst = ρ.fst from rfl,← h.fixed,integral_map hm hf.aestronglyMeasurable]
  exact (integral_prod _ hj).symm

end Cut

namespace Support.BranchData

theorem opt_pair (H : BranchData C D ν .optimum) (hρ : ρ ∈ C.occupations D ν β) :
    C.StationaryPair D ν β .optimum ρ := by
  obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
  have G := T.optimal H.2.1 H.1 H.2.2.2 β
  obtain ⟨c,M,hc,_,ht⟩ := H.2.1.occupation_tails H.1 H.2.2.2 (show 0 < |β|+1 by positivity)
  refine ⟨hρ.1,?_,hρ.2.2.2,H.invariant_unique (H.project_opt rfl hρ) (H.invariant _),
    c,M,hc,ht _ (le_add_of_nonneg_right zero_le_one) ρ hρ⟩
  filter_upwards [hρ.2.2.1] with z hz
  have hu := hz.2
  rw [G.minima_projection H.2.1 H.1.1 hz.1] at hu
  exact ⟨hz.1,hu⟩

theorem priority_pair (H : BranchData C D ν .priority) (β : ℝ) :
    C.StationaryPair D ν β .priority (graphLaw (C.w β) (C.mu D β)) := by
  obtain ⟨c,M,hc,_,ht⟩ := H.2.1.stationary_square H.1 H.2.2.2.1 (|β|+1)
  obtain ⟨hi,hq⟩ := ht β (le_add_of_nonneg_right zero_le_one)
  have := hi.1
  have hm := C.w_measurable β
  refine ⟨graphLaw_prob hm,?_,?_,?_,?_⟩
  · have hs : MeasurableSet {z : V d × V d | z.1 ∈ tangent d ∧
        z.2 ∈ C.face D ν β .priority (C.proj D z.1)} :=
      ((tangent d).isClosed_of_finiteDimensional.measurableSet.preimage measurable_fst).inter
        (measurableSet_eq_fun measurable_snd (hm.comp ((C.proj D).continuous.measurable.comp measurable_fst)))
    apply (ae_map_iff (measurable_id.prodMk hm).aemeasurable hs).mpr
    exact hi.2.1.mono fun _ hx => ⟨hx,C.w_proj D hx β⟩
  · rw [C.graphLaw_step D hm,graphLaw_fst hm]
    exact hi.2.2
  · rw [graphLaw_fst hm]
    exact H.invariant_unique (H.project_priority rfl hi) (H.invariant β)
  · rw [graphLaw_fst hm]
    exact ⟨c,M,hc,hq⟩

end Support.BranchData
end Whittle
