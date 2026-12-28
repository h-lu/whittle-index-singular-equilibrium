/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HighCharge

/-! # Identification of all optimal divisions of the increases -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance
variable {ν β : ℝ} {x u : V 4}

theorem mean_high (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) (hx : x ∈ tangent 4) :
    cut.smooth arm (cut.v arm ν β) x = cut.smooth arm (potential ν β) x -
      potential ν β 0 := by
  obtain ⟨L,hL⟩ := potential_lip ν β
  rw [← hL.smooth_sub]
  exact integral_congr_ae ((singular.centered stochastic).2.1.mono fun z hz =>
    (identify_high hν β).2 _ ((tangent 4).add_mem hx hz))

theorem residual_eq (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) (hx : x ∈ tangent 4) (u : V 4) :
    cut.residual arm ν β x u = comparison ν β x u := by
  rw [Cut.residual,Cut.objective,mean_high hν β (cut.drift_mem stochastic hx u),
    ← (identify_high hν β).1,priority_charge hν,(identify_high hν β).2 _ hx,comparison]
  ring

theorem high_minimizers (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) (hx : x ∈ tangent 4)
    (u : V 4) :
    u ∈ cut.minimizers arm ν β x ↔
      u ∈ cut.actions β x ∧ u 0 = excess β (x 0) ∧ u 2 = 0 := by
  change _ ∧ cut.residual arm ν β x u = 0 ↔ _
  rw [residual_eq hν β hx]
  exact and_congr_right fun hu => (comparison_min hν hx hu).2

theorem high_priority (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) (hx : x ∈ tangent 4) :
    cut.w β x ∈ cut.minimizers arm ν β x :=
  ⟨singular.w_mem β x,(residual_eq hν β hx _).trans (comparison_w hν hx β)⟩

theorem high_alternative (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) (hx : x ∈ tangent 4) :
    raiseC β x ∈ cut.minimizers arm ν β x := by
  rw [high_minimizers hν β hx,quota]
  refine ⟨⟨fun i => ?_,?_⟩,rfl,rfl⟩
  · fin_cases i <;> norm_num [raiseC]
  norm_num [raiseC]
  linarith only [show max (β-x 0) 0 = β-x 0+max (x 0-β) 0 from shortage_identity _ _]

end Variance
end Whittle
