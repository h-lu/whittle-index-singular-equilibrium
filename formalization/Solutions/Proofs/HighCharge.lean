/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HighBellman

/-! # The priority charge and optimal bias from balanced occupations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance
variable {ν β : ℝ} {x u : V 4}

theorem priority_charge (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) :
    cut.JW arm ν β = charge ν β := by
  have hm := singular.stationary standard uniform β
  have := hm.1
  have hw := singular.wCost_int standard uniform ν β
  obtain ⟨L,hL⟩ := potential_lip ν β
  have hv : Integrable (potential ν β) (cut.mu arm β) :=
    hL.comp_int measurable_id (singular.mu_first standard uniform β)
  have he : evolveW cut arm β (cut.mu arm β) = cut.mu arm β := hm.2.2
  obtain ⟨hq,ha⟩ := Cut.evolve_integral (show Integrable (potential ν β)
    (evolveW cut arm β (cut.mu arm β)) by rwa [he])
  rw [he] at ha
  have ht : (∫ x, cut.wCost arm ν β x + cut.Q arm β (potential ν β) x ∂cut.mu arm β) =
      ∫ x, charge ν β + potential ν β x ∂cut.mu arm β := by
    apply integral_congr_ae
    filter_upwards [hm.2.1] with x hx
    exact sub_eq_zero.mp (comparison_w hν hx β)
  rw [integral_add hw hq,integral_add (integrable_const _) hv,integral_const,
    probReal_univ,one_smul,← ha] at ht
  exact add_right_cancel ht

/-- Integrability, balance, and full projected support force the difference of the
two biases to be constant. Balance also identifies the optimal charge. -/
theorem identify_high (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) :
    cut.JW arm ν β = cut.JOpt arm ν β ∧
    ∀ x ∈ tangent 4, cut.v arm ν β x = potential ν β x - potential ν β 0 := by
  obtain ⟨T⟩ := singular.trackingData standard ν
  have G := T.optimal singular standard (strict ν hν) β
  have hj := G.gain_nonneg singular standard uniform
  rw [priority_charge hν] at hj
  obtain ⟨μ,hμ,ha⟩ := G.occupation singular standard (strict ν hν)
  have := hμ.1
  obtain ⟨L,hL⟩ := potential_lip ν β
  let w := fun x => potential ν β x - cut.v arm ν β x
  have hw : cut.Factors arm w := by
    intro x hx
    unfold w
    rw [potential_factors _ _ x hx,G.normal.factor x hx]
  have hl := hL.difference G.normal.lip
  have he : ∀ᵐ z ∂μ, charge ν β - cut.JOpt arm ν β + w z.1 ≤
      cut.smooth arm w (cut.drift arm z.1 z.2) := by
    filter_upwards [hμ.2.2.1,ha] with z hu hq
    have hv := (comparison_min hν hu.1 hu.2).1
    simp only [Cut.bell,one_mul,comparison,Cut.smooth] at hv hq
    rw [Cut.smooth,integral_sub (hL.shift cut arm _) (G.normal.lip.shift cut arm _)]
    unfold w
    linarith only [hv,hq]
  have ht : ∀ᵐ z ∂μ, w z.1 ≤ cut.smooth arm w (cut.drift arm z.1 z.2) :=
    he.mono fun _ hz => (le_add_of_nonneg_left (sub_nonneg.mpr hj)).trans hz
  constructor
  · obtain ⟨z,hz,heq⟩ := (he.and (hμ.harmonic hl ht)).exists
    rw [heq] at hz
    rw [priority_charge hν]
    linarith only [hz,hj]
  intro x hx
  have hh := hμ.constant singular stochastic rank hl hw ht x hx
  rw [G.normal.zero,sub_zero] at hh
  linarith only [hh]

end Variance
end Whittle
