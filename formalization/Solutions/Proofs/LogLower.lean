/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogRare

/-! # An inverse-logarithmic lower bound on all stationary excursion probabilities -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (log)
open Support Support.Logarithmic
namespace LogArm

theorem stationary_lower {r : ℝ} (hr : r < 1/768) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → lattice b →
      ∀ π, arm.StationaryW b π → c * invLog b ≤ π.toMeasure.real (excess r b) := by
  obtain ⟨c,hc,n₁,H⟩ := hit_clock
  have hK := count_pos
  let u := c / countBound / 2
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨n₂,ht⟩ := t_small (A := rareBound) hu
  refine ⟨u,hu,max n₁ n₂,?_⟩
  intro b hn hb π hπ
  let m := ⌈clockBound * log b.N⌉₊
  let P := fun q => r ≤ shortage (proportions b q) ∨ proportions b q 1 < r
  have he := invariant_union hπ P m (H b (le_trans (le_max_left _ _) hn) hb r)
  have hi : 0 ≤ ∫ q, indR (P q) ∂π.toMeasure := integral_nonneg fun _ => indR_nn _
  have hl := b.log_pos
  have h := he.trans (mul_le_mul (count_le b) (hit_upper hπ hr) hi (mul_pos hK hl).le)
  have hd : 2 * (u * invLog b) ≤ π.toMeasure.real (excess r b) + rareBound * b.t := by
    unfold u invLog
    rw [show 2 * (c / countBound / 2 * (log b.N)⁻¹) =
      c / (countBound * log b.N) by ring,div_le_iff₀ (mul_pos hK hl),mul_comm]
    exact h
  linarith [ht b (le_trans (le_max_right _ _) hn)]

theorem excursion_le_short {r : ℝ} {π : CountLaw 4} {b : Budget}
    (hπ : arm.StationaryW b π) :
    π.toMeasure.real (excess r b) * r ≤ ∫ m, short b m ∂π.toMeasure := by
  classical
  have hm : MeasurableSet (excess r b) := (Set.to_countable _).measurableSet
  have h (m : Counts 4) : (if m ∈ excess r b then r else 0) ≤ short b m := by
    split
    next hx => exact le_trans (show r ≤ shortage (proportions b m) from hx) (le_max_left _ _)
    next => exact le_max_right _ _
  exact (Trajectory.integral_if (ρ := π.toMeasure) hm r).symm.trans_le
    (integral_mono (hπ.onSet.integrable _) (hπ.onSet.integrable _) h)

end LogArm
end Whittle
