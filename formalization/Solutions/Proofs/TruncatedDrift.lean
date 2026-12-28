/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WeakClosed

/-! # Exponential moments from a stationary contraction without an integrable initial weight -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g p : Ω → ℝ} {r : ℝ}

theorem bounded_positive {M : ℝ} (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hb : ∀ x, f x ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun x =>
    (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (hn x)).trans_le (hb x)))

theorem drift_truncated (hf : Measurable f) (hg : Measurable g) (hn : ∀ x, 0 ≤ f x)
    (hn' : ∀ x, 0 ≤ g x) (he : μ.map f = μ.map g) (hp : Integrable p μ)
    (hp' : ∀ x, 0 ≤ p x) (hr : r < 1)
    (hd : ∀ᵐ x ∂μ, g x ≤ r * f x + (1-r) * p x) (n : ℕ) :
    ∫ x, (if f x ≤ n then f x else 0) ∂μ ≤ ∫ x, p x ∂μ := by
  let F := fun x => if f x ≤ n then f x else 0
  let cap := fun x : ℝ => min x n
  have hs : Measurable F := Measurable.ite (measurableSet_le hf measurable_const) hf measurable_const
  have hi : Integrable F μ := bounded_positive hs (fun x => by unfold F; split; exact hn _; rfl)
    (M := n) (fun x => by unfold F; split; assumption; positivity)
  have hm : Measurable cap := measurable_id.min measurable_const
  have hj : Integrable (fun x => cap (f x)) μ := bounded_positive (hm.comp hf)
    (fun x => le_min (hn x) (Nat.cast_nonneg n)) (fun x => min_le_right _ (n:ℝ))
  have hk : Integrable (fun x => cap (g x)) μ := bounded_positive (hm.comp hg)
    (fun x => le_min (hn' x) (Nat.cast_nonneg n)) (fun x => min_le_right _ (n:ℝ))
  have ht : (∫ x, cap (f x) ∂μ) = ∫ x, cap (g x) ∂μ := by
    rw [← integral_map hf.aemeasurable hm.aestronglyMeasurable,he,
      integral_map hg.aemeasurable hm.aestronglyMeasurable]
  have hv : ∫ x, cap (g x) + (1-r)*F x ∂μ ≤ ∫ x, cap (f x) + (1-r)*p x ∂μ := by
    refine integral_mono_ae (hk.add (hi.const_mul _)) (hj.add (hp.const_mul _)) ?_
    filter_upwards [hd] with x hx
    change cap (g x) + (1-r)*F x ≤ cap (f x) + (1-r)*p x
    unfold cap F
    split
    next h =>
      rw [min_eq_left h]
      linarith only [hx,min_le_left (g x) (n:ℝ)]
    next h =>
      rw [min_eq_right (le_of_not_ge h),mul_zero,add_zero]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hr.le) (hp' x)))
  rw [integral_add hk (hi.const_mul _),integral_add hj (hp.const_mul _),
    integral_const_mul,integral_const_mul,ht,add_le_add_iff_left] at hv
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr hr)).mp hv

theorem stationary_drift (hf : Measurable f) (hg : Measurable g) (hn : ∀ x, 0 ≤ f x)
    (hn' : ∀ x, 0 ≤ g x) (he : μ.map f = μ.map g) (hp : Integrable p μ)
    (hp' : ∀ x, 0 ≤ p x) (hr : r < 1) (hd : ∀ᵐ x ∂μ, g x ≤ r * f x + (1-r) * p x) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ ∫ x, p x ∂μ := by
  let F := fun (n : ℕ) x => if f x ≤ n then f x else 0
  have hm (n) : Measurable (F n) :=
    Measurable.ite (measurableSet_le hf measurable_const) hf measurable_const
  have hk (n) (x) : 0 ≤ F n x := by unfold F; split; exact hn _; rfl
  have hi (n) : Integrable (F n) μ := bounded_positive (hm n) (hk n) (M := n)
    (fun x => by unfold F; split; assumption; positivity)
  have hu (x) : ENNReal.ofReal (f x) = ⨆ n, ENNReal.ofReal (F n x) := by
    apply le_antisymm
    · obtain ⟨n,h⟩ := exists_nat_ge (f x)
      exact le_iSup_of_le n (by unfold F; rw [ite_eq_left h])
    exact iSup_le fun n => ENNReal.ofReal_le_ofReal (by unfold F; split; rfl; exact hn _)
  have hb : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal (∫ x, p x ∂μ) := by
    simp_rw [hu]
    have hmono : Monotone (fun n x => ENNReal.ofReal (F n x)) := by
      intro n m hnm x
      apply ENNReal.ofReal_le_ofReal
      by_cases h : f x ≤ n
      · exact le_of_eq (by unfold F; rw [ite_eq_left h,ite_eq_left (h.trans (Nat.cast_le.mpr hnm))])
      rw [show F n x = 0 from ite_eq_right h]
      exact hk m x
    rw [lintegral_iSup (fun n => (hm n).ennreal_ofReal) hmono]
    refine iSup_le fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hk n))]
    exact ENNReal.ofReal_le_ofReal (drift_truncated hf hg hn hn' he hp hp' hr hd n)
  have ht : Integrable f μ := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ hn)] at hb
  exact ⟨ht,(ENNReal.ofReal_le_ofReal_iff (integral_nonneg hp')).mp hb⟩

end Whittle
