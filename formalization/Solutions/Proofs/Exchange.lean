/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ExchangeChoice

/-! # Integration of the exchange cost against the stationary product law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance

def weight (β : ℝ) (p : ℝ × ℝ) : ℝ :=
  max (β-p.1) 0 * deriv (deriv (smoothHigh β)) (move β p.1 + p.2)

theorem weight_cont (β : ℝ) : Continuous (weight β) :=
  ((continuous_const.sub continuous_fst).max continuous_const).mul
    ((high_second_diff β).continuous.comp (((move_cont β).comp continuous_fst).add continuous_snd))

theorem weight_int (β : ℝ) : Integrable (weight β) ((mu β).prod rowNoise) := by
  obtain ⟨A,hA⟩ := high_bound β
  exact times_bounded ((deficit_int β).comp_fst rowNoise)
    ((high_second_diff β).continuous.comp
      (((move_cont β).comp continuous_fst).add continuous_snd)).measurable ⟨A,fun _ => hA _⟩

theorem weight_integral (β : ℝ) :
    (∫ x, weight β (coord x) ∂cut.mu arm β) = ∫ z, integrand β z ∂mu β := by
  rw [← integral_map coord_cont.aemeasurable (weight_cont β).aestronglyMeasurable,
    scalar_projection,integral_prod _ (weight_int β)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [weight,integrand,integral_const_mul,(H_second β _).2]

theorem exchange_gap {ν : ℝ} (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) :
    cut.SW arm ν β - cut.SOpt arm ν β = coefficient β := by
  rw [(data hν).priority_difference uniform (identify_high hν β).1,add_sub_cancel_left,
    coefficient,← weight_integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(singular.stationary standard uniform β).2.1] with x hx
  simp only [priority_gap hν hx β,weight,coord,add_comm (dot eta x)]
  ring

end Variance
open Variance

theorem Proofs.exchange : ExchangeGoal :=
  ⟨exchange_change,exchange_killed,fun _ hν β =>
    ⟨priority_charge hν β,(identify_high hν β).1,exchange_gap hν β,select_C hν β,
      fun _ hx => ⟨high_minimizers hν β hx,exchange_cost hν β hx⟩⟩⟩

end Whittle
