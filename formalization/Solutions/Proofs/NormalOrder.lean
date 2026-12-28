/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianRange
public import Mathlib.Probability.CDF
public import Whittle.Support.Sampling

/-! # Ordered normal quantiles realizing a bounded count distribution -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Set
namespace Quantile

abbrev normal := gaussianReal 0 1
abbrev Φ := cdf normal

theorem primitive {f : ℝ → ℝ} (hf : Integrable f normal) :
    Continuous (fun y => ∫ x in Iic y, f x ∂normal) := by
  let : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (hf.integrableOn (s := Iic (x+1))).continuousOn_Iic_primitive_Iic.continuousAt
    (Iic_mem_nhds (by linarith))

theorem Φ_cont : Continuous Φ := by
  have he (x : ℝ) : Φ x = ∫ _y in Iic x, (1 : ℝ) ∂normal := by
    rw [Φ,cdf_eq_real,setIntegral_const,smul_eq_mul,mul_one]
  exact (primitive (integrable_const 1)).congr fun x => (he x).symm

theorem Φ_strict : StrictMono Φ := by
  let := normal_open
  intro x y hxy
  have hp : 0 < normal.real (Ioc x y) :=
    ENNReal.toReal_pos (((isOpen_Ioo.measure_pos normal (nonempty_Ioo.mpr hxy)).trans_le
      (measure_mono Ioo_subset_Ioc_self)).ne') (measure_ne_top _ _)
  have he : Iic y = Iic x ∪ Ioc x y := by
    ext t
    simp only [mem_Iic,mem_union,mem_Ioc]
    grind
  rw [Φ,cdf_eq_real,cdf_eq_real,he,measureReal_union (by
    exact disjoint_left.mpr fun t ht hu => hu.1.not_ge ht) measurableSet_Ioc]
  exact lt_add_of_pos_right _ hp

theorem level {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    normal.real {x | Φ x ≤ u} = u := by
  rcases h0.eq_or_lt with rfl|h0
  · have hp (x : ℝ) : 0 < Φ x := (cdf_nonneg normal _).trans_lt
      (Φ_strict (show x-1 < x by linarith))
    simp [fun x => (hp x).not_ge]
  rcases h1.eq_or_lt with rfl|h1
  · simp [Φ,cdf_le_one]
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot normal).eventually (gt_mem_nhds h0)).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop normal).eventually (lt_mem_nhds h1)).exists
  obtain ⟨t,rfl⟩ := intermediate_value_univ a b Φ_cont ⟨le_of_lt ha,le_of_lt hb⟩
  rw [show {x | Φ x ≤ Φ t} = Iic t by ext x; exact Φ_strict.le_iff_le,Φ,cdf_eq_real]

theorem realize {n : ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hn : μ.real (Iic n) = 1) :
    ∃ k : ℝ → ℕ, Monotone k ∧ (∀ x, k x ≤ n) ∧ normal.map k = μ := by
  classical
  have he (x : ℝ) : ∃ i, Φ x ≤ μ.real (Iic i) :=
    ⟨n,hn.symm ▸ cdf_le_one normal x⟩
  let k := fun x => Nat.find (he x)
  have hi (x i) : k x ≤ i ↔ Φ x ≤ μ.real (Iic i) :=
    ⟨fun hx => (Nat.find_spec (he x)).trans (measureReal_mono (Iic_subset_Iic.mpr hx)),
      Nat.find_min' (he x)⟩
  have hm : Monotone k := fun x y hxy =>
    (hi x _).mpr ((Φ_strict.monotone hxy).trans (Nat.find_spec (he y)))
  refine ⟨k,hm,fun x => (hi x n).mpr (by rw [hn]; exact cdf_le_one _ _),?_⟩
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply hm.measurable measurableSet_Iic,
    show k ⁻¹' Iic a = {x | Φ x ≤ μ.real (Iic a)} by ext x; exact hi _ _]
  have hp := level (measureReal_nonneg (μ := μ) (s := Iic a))
    (by simp)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hp

end Quantile
end Whittle
