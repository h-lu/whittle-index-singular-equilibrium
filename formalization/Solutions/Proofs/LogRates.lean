/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogOptimal
public import Solutions.Proofs.LogOrbit

/-! # Two-sided logarithmic WIP loss and gain for every initial law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace LogArm
variable {b : Budget} {π : CountLaw 4}

def wReward (b : Budget) (m : Counts 4) := countReward arm b m (wCounts b m)

theorem w_sandwich (hb : lattice b) (H : arm.StationaryW b π) :
    (1/4) * (∫ m, short b m ∂π.toMeasure) ≤ cut.q - ∫ m, wReward b m ∂π.toMeasure ∧
    cut.q - (∫ m, wReward b m ∂π.toMeasure) ≤ 3 * ∫ m, short b m ∂π.toMeasure := by
  have h (m) (hm : ValidCounts b m) :
      (1/4) * short b m ≤ cut.q - wReward b m ∧ cut.q - wReward b m ≤ 3 * short b m := by
    rw [wReward,← count_reward_eq arm hm,hb.alpha,one_div,inv_mul_eq_div]
    exact priority_bound _ hm.simplex
  have hi (f : Counts 4 → ℝ) := H.onSet.integrable f
  have he : ∫ m, cut.q - wReward b m ∂π.toMeasure =
      cut.q - ∫ m, wReward b m ∂π.toMeasure := by
    rw [integral_sub (integrable_const _) (hi _),integral_const,probReal_univ,one_smul]
  rw [← he,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_ae (hi _) (hi _)
    filter_upwards [H.onSet.ae] with m hm
    exact (h m (mem_countSet.mp hm)).1
  · apply integral_mono_ae (hi _) (hi _)
    filter_upwards [H.onSet.ae] with m hm
    exact (h m (mem_countSet.mp hm)).2

theorem w_rate : TwoSided lattice invLog arm.lossW := by
  obtain ⟨r,c,C,hr,_,hc,hC,n₀,h⟩ := all_excursions
  refine ⟨1/4 * c * r,3*C,by positivity,by positivity,n₀,?_⟩
  intro b hn hb ι
  obtain ⟨π,H,hv⟩ := Arm.w_transfer stochastic ι
  obtain ⟨hl,hu⟩ := (h b hn hb).2.2.1 π H
  obtain ⟨hs,ht⟩ := w_sandwich hb H
  rw [Arm.lossW,hv,hb.alpha,relaxed]
  constructor
  · have hh := (mul_le_mul_of_nonneg_right hl hr.le).trans (excursion_le_short H)
    rw [show 1/4 * c * r * invLog b = 1/4 * (c * invLog b * r) by ring]
    exact (mul_le_mul_of_nonneg_left hh (by norm_num)).trans hs
  · rw [mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem gain_rate : TwoSided lattice invLog arm.gain := by
  obtain ⟨c,C,hc,hC,n₁,H⟩ := w_rate
  obtain ⟨_,A,_,_,n₂,K⟩ := opt_rates.1
  have hl : 0 < c/2 := by positivity
  obtain ⟨n₃,L⟩ := t_small (A := A) hl
  refine ⟨c/2,C,hl,hC,max n₁ (max n₂ n₃),?_⟩
  intro b hn hb ι
  obtain ⟨h₁,h₂⟩ := H b (by omega) hb ι
  have hu := (K b (by omega) hb ι).2.trans (L b (by omega))
  obtain ⟨h₃,_,h₄⟩ := Arm.gap_bounds stochastic b ι
  constructor <;> linarith

end LogArm
end Whittle
