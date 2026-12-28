/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SecondBounds

/-! # Integrability, attainment and comparison at a common strict price -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ}

theorem priority_integrable (H : BranchData C D ν .priority) (β : ℝ) :
    Integrable (C.wIntegrand D ν β) (C.mu D β) := by
  have hi := ((H.priority_pair β).cost_formula H).1
  exact (integrable_map_measure hi.aestronglyMeasurable
    (measurable_id.prodMk (C.w_measurable β)).aemeasurable).mp hi

theorem least_second (H : BranchData C D ν .optimum) (β : ℝ) :
    IsLeast (C.secondValues D ν β) (C.SOpt D ν β) := by
  obtain ⟨σ,hσ⟩ := H.linear_selector β
  obtain ⟨ρ,hρ,_,he⟩ := (Proofs.lifting _ _ _ _ H β).2 σ hσ
  refine ⟨⟨ρ,hρ,he.symm⟩,?_⟩
  rintro _ ⟨η,hη,rfl⟩
  have h := H.opt_pair hη
  change _ ≤ ∫ z, C.correctionCost D ν β .optimum z ∂η
  rw [H.optimal_mean,(h.cost_formula H).2]
  exact le_add_of_nonneg_right (integral_nonneg_of_ae
    (h.face.mono fun _ hz => H.linearGap_nonneg hz.2))

theorem compare_second (H : BranchData C D ν .optimum) (hu : D.Uniform C.q C.p)
    (he : C.JW D ν β = C.JOpt D ν β) :
    C.SOpt D ν β ≤ C.SW D ν β ∧ (C.EndpointUnique D → C.SW D ν β = C.SOpt D ν β) := by
  have hw := H.priority_selects hu he
  constructor
  · rw [H.priority_difference hu he]
    apply le_add_of_nonneg_right
    apply integral_nonneg_of_ae
    filter_upwards [(H.2.1.stationary H.1 hu β).2.1] with x hx
    exact H.linearGap_nonneg (H.minimum_face hx (hw.2 _ hx))
  intro ha
  obtain ⟨σ,hσ⟩ := H.linear_selector β
  refine (H.priority_criterion hu he).mpr ⟨hw,?_⟩
  intro x hx
  have hv := hσ.1.2 _ hx
  rw [H.endpoint_unique hu he ha hx,Set.mem_singleton_iff] at hv
  exact ⟨(C.w_proj D hx β).symm,hv ▸ (hσ.2 x hx).2⟩

end Support.BranchData
end Whittle
