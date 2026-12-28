/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WeakCompact

/-! # Passing closed subspace constraints and nonnegative moment bounds to a weak limit -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {P : ℕ → Measure E} {μ : Measure E} {g : E → ℝ} {M : ℝ}

theorem bounded_int [IsFiniteMeasure μ] (hg : Continuous g) (hb : ∀ x, |g x| ≤ M) :
    Integrable g μ := by
  apply Integrable.of_bound hg.aestronglyMeasurable M
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x

omit [BorelSpace E] [NormedAddCommGroup E] in
theorem int_bound [IsProbabilityMeasure μ] (hb : ∀ x, |g x| ≤ M) :
    |∫ x, g x ∂μ| ≤ M := by
  have ht := norm_integral_le_of_norm_le_const (μ := μ) (f := g)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one,one_mul] using ht

theorem weak_lower (h : WeakL P μ) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) (hM : 0 ≤ M)
    (hi : ∀ i, Integrable g (P i)) (hb : ∀ i, ∫ x, g x ∂P i ≤ M) :
    Integrable g μ ∧ ∫ x, g x ∂μ ≤ M := by
  let f (n : ℕ) (x : E) := min (g x) n
  have hc (n) : Continuous (f n) := hg.min continuous_const
  have hp (n) (x : E) : 0 ≤ f n x := le_min (hn x) (by positivity)
  have hu (n) (x) : |f n x| ≤ (n:ℝ) :=
    (abs_of_nonneg (hp n x)).le.trans (min_le_right _ _)
  have := h.1
  have hd (n) : ∫ x, f n x ∂μ ≤ M := by
    refine le_of_tendsto (h.2.2 _ (hc n) ⟨_,hu n⟩) (Eventually.of_forall ?_)
    intro i
    have := h.2.1 i
    exact (integral_mono (bounded_int (hc n) (hu n)) (hi i) (fun _ => min_le_left _ _)).trans (hb i)
  have he (x) : ENNReal.ofReal (g x) = ⨆ n, ENNReal.ofReal (f n x) := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n,hn⟩ := exists_nat_ge (g x)
    exact le_iSup_of_le n (le_of_eq (by unfold f; rw [min_eq_left hn]))
  have hr : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal M := by
    simp_rw [he]
    rw [lintegral_iSup (f := fun n x => ENNReal.ofReal (f n x))
      (fun n => (hc n).measurable.ennreal_ofReal) (fun n m hnm x =>
        ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hnm)))]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (bounded_int (hc n) (hu n)) (ae_of_all _ (hp n))]
    exact ENNReal.ofReal_le_ofReal (hd n)
  have ht : Integrable g μ := ⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr (hr.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨ht,(ENNReal.ofReal_le_ofReal_iff hM).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ hn)]

variable {d : ℕ} {Q : ℕ → Measure (V d)} {ρ : Measure (V d)} {c : ℝ}

theorem WeakL.square (h : WeakL Q ρ) (hM : 0 ≤ M) (hs : ∀ i, SquareTail (Q i) c M) :
    SquareTail ρ c M :=
  weak_lower h (sqWeight_cont d c) (fun x => (sqWeight_pos _ x).le)
    hM (fun i => (hs i).1) (fun i => (hs i).2)

theorem WeakL.carried (h : WeakL Q ρ) {K : Submodule ℝ (V d)} (hk : ∀ i, carriedBy K (Q i)) :
    carriedBy K ρ := by
  have := h.1
  let g := fun x => min ‖Kᗮ.starProjection x‖ 1
  have hg : Continuous g := Kᗮ.starProjection.continuous.norm.min continuous_const
  have hn (x) : 0 ≤ g x := le_min (norm_nonneg _) zero_le_one
  have hb (x) : |g x| ≤ 1 := (abs_of_nonneg (hn x)).le.trans (min_le_right _ _)
  have he (x) : g x = 0 ↔ x ∈ K := by
    unfold g
    have hx : Kᗮ.starProjection x = 0 ↔ x ∈ K := by
      rw [Submodule.starProjection_apply_eq_zero_iff,Submodule.orthogonal_orthogonal]
    rw [← hx]
    exact ⟨fun ht => norm_eq_zero.mp ((min_eq_iff.mp ht).resolve_right fun h => one_ne_zero h.1).1,
      fun ht => by rw [ht,norm_zero,min_eq_left zero_le_one]⟩
  have ht (i) : ∫ x, g x ∂Q i = 0 := by
    rw [← integral_zero (V d) ℝ]
    apply integral_congr_ae
    filter_upwards [hk i] with x hx
    exact (he x).mpr hx
  have hz : ∫ x, g x ∂ρ = 0 :=
    tendsto_nhds_unique (h.2.2 g hg ⟨_,hb⟩) (by simp only [ht]; exact tendsto_const_nhds)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn)
    (bounded_int hg hb)).mp hz] with x hx
  exact (he x).mp hx

end Whittle
