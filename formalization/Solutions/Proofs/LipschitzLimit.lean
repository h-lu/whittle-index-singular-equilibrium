/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.MeanError
public import Solutions.Proofs.StationaryContinuity

/-! # Transferring weak limits by uniform Lipschitz test estimates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {P Q : ℕ → Measure (V d)} {μ ν : Measure (V d)}

theorem WeightedTest.of_lipschitz {g : V d → ℝ}
    (hb : ∃ C, ∀ x y, dist (g x) (g y) ≤ C) (hl : ∃ L, LipschitzWith L g) :
    ∃ K : ℝ, WeightedTest g K ∧ ∀ x, |g x| ≤ K := by
  obtain ⟨B,hb⟩ := hb
  obtain ⟨L,hl⟩ := hl
  have hp := (dist_nonneg.trans (hb 0 0))
  let K := B + |g 0| + L
  have hK : 0 ≤ K := by unfold K; positivity
  have hg (x) : |g x| ≤ K := by
    have ht := hb x 0
    rw [Real.dist_eq] at ht
    have he := abs_add_le (g x-g 0) (g 0)
    rw [sub_add_cancel] at he
    unfold K
    linarith [L.coe_nonneg]
  refine ⟨K,⟨hK,hl.continuous,fun x => (hg x).trans
    (le_mul_of_one_le_right hK (le_add_of_nonneg_right (norm_nonneg _))),?_⟩,hg⟩
  intro x y
  have ht := hl.dist_le_mul x y
  rw [Real.dist_eq,dist_eq_norm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    ((show (L : ℝ) ≤ K by unfold K; linarith [abs_nonneg (g 0)]).trans
      (le_mul_of_one_le_right hK (size_one x y))) (norm_nonneg _))

theorem WeakL.link (h : WeakL P μ) (h' : WeakL Q ν)
    (he : ∀ (g : V d → ℝ) K, WeightedTest g K → (∀ x, |g x| ≤ K) →
      Tendsto (fun i => (∫ x, g x ∂P i) - ∫ x, g x ∂Q i) atTop (𝓝 0)) : μ = ν := by
  have ht : Tendsto (fun i => bundle (P i) (h.2.1 i)) atTop (𝓝 (bundle ν h'.1)) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    intro g hb hl
    obtain ⟨K,hg,hB⟩ := WeightedTest.of_lipschitz hb hl
    have hu := (he g K hg hB).add (h'.2.2 g hg.cont ⟨_,hB⟩)
    simp only [sub_add_cancel,zero_add] at hu
    exact hu
  exact h.unique (of_tendsto ht)

theorem small_difference {f g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (he : ∀ᶠ i in atTop, |f i| ≤ g i) : Tendsto f atTop (𝓝 0) :=
  (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun _ => abs_nonneg _) he)

end Whittle
