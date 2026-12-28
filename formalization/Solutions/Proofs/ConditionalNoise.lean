/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TrialState

/-! # Joint innovations, covariance and the original labeled product law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Draw Support Trial

theorem Proofs.conditionalNoise : ConditionalNoiseGoal := by
  intro d D C hS h b m l hf
  have hp := simple (m := m) (l := l) hS.1
  refine ⟨fun y => (xi_packed h hf y).trans (combine C D b y).symm,
    independent C hS.1 b m l,?_,?_,?_,?_,?_⟩
  · rw [← actual_cov C D hf]
    exact dispersion_psd hp _
  · rw [Trial.xi_law h hf,← actual_cov C D hf]
    exact weighted_cov hp _
  · rw [part_law,← retained_cov C D hf]
    exact weighted_cov hp _
  · rw [part_law,← changed_cov]
    exact weighted_cov hp _
  · rintro x a rfl rfl g
    exact xi_step C hS.1 x a g

end Whittle
