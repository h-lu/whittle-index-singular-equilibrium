/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VisibleKernel

/-! # Uniqueness of every projected invariant law and positivity on every visible ball -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open MeasureTheory.Measure
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ} {i : Branch}
    {μ ρ τ η : Measure (V d)} {r : ℝ}
variable (H : BranchData C D ν i)
include H

theorem positive (hi : C.YInvariant D ν β i μ)
    (y : V d) (hy : y ∈ C.visible D) (r : ℝ) (hr : 0 < r) :
    0 < μ (Metric.ball y r) := by
  have := hi.1
  by_contra! hn
  have hz : ∀ᵐ x ∂C.visibleEvolution D ν β i μ, x ∉ Metric.ball y r := by
    rw [hi.fixed,ae_iff]
    simp only [not_not]
    exact le_zero_iff.mp hn
  have hv := ae_of_ae_map (H.step_cont β).measurable.aemeasurable hz
  obtain ⟨x,hx⟩ := (Measure.ae_ae_of_ae_prod hv).exists
  have hp := H.2.2.1.arrival_pos H.2.1 H.1.1 (C.mean_mem D ν β i (C.proj D x)) hy hr
  apply hp.ne'
  rw [Cut.arrival,Measure.map_apply (C.arrival_meas D _) measurableSet_ball]
  rw [ae_iff] at hx
  simp only [not_not] at hx
  exact hx

theorem mass_window (β : ℝ) (hμ : 0 < μ Set.univ) :
    ∃ R : ℝ, 0 ≤ R ∧ 0 < μ {x | ‖C.projectedMean D ν β i (C.proj D x)‖ ≤ R} := by
  let f := fun x => C.projectedMean D ν β i (C.proj D x)
  have hf : Continuous f := by
    have ht := H.mean_cont.comp (show Continuous (fun x : V d => (β,x)) by fun_prop)
    simpa only [Function.comp_def,f] using ht
  obtain ⟨R,hR,hp⟩ := bound_truncation (μ := μ.map f)
    (by rwa [Measure.map_apply hf.measurable MeasurableSet.univ,Set.preimage_univ]) 0
  simp only [sub_zero] at hp
  rw [Measure.map_apply hf.measurable (isClosed_le continuous_norm continuous_const).measurableSet] at hp
  exact ⟨R,hR,hp⟩

theorem lower (β : ℝ) (μ : Measure (V d)) {R : ℝ} (hr : r ≤ R)
    (he : ∀ m ∈ C.visible D, ‖m‖ ≤ R → η ≤ C.arrival D m) :
    μ {x | ‖C.projectedMean D ν β i (C.proj D x)‖ ≤ r} • η ≤ C.visibleEvolution D ν β i μ := by
  let f := fun x => C.projectedMean D ν β i (C.proj D x)
  let s := {x | ‖f x‖ ≤ r}
  have hf : Continuous f := by
    have ht := H.mean_cont.comp (show Continuous (fun x : V d => (β,x)) by fun_prop)
    simpa only [Function.comp_def,f] using ht
  have hs : MeasurableSet s := (isClosed_le hf.norm continuous_const).measurableSet
  apply Measure.le_iff.mpr
  intro A ha
  rw [H.evolve_apply β μ ha,smul_apply,smul_eq_mul,mul_comm,
    ← Measure.restrict_apply_univ (μ := μ) s,← lintegral_const]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := s)) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  exact he _ (C.mean_mem _ _ _ _ _) (le_trans hx hr) A

theorem common_residue [IsFiniteMeasure μ] (hi : C.YInvariant D ν β i μ)
    (hρ : ρ ≤ μ) {R : ℝ} (hr : r ≤ R)
    (he : ∀ m ∈ C.visible D, ‖m‖ ≤ R → η ≤ C.arrival D m)
    {a : ℝ≥0∞} (ha : a ≤ (μ-ρ) {x | ‖C.projectedMean D ν β i (C.proj D x)‖ ≤ r}) :
    a • η + C.visibleEvolution D ν β i ρ ≤ μ := by
  have := finite_of_le hρ
  have := finite_of_le (show μ - ρ ≤ μ from Measure.sub_le)
  have hl : a • η ≤ C.visibleEvolution D ν β i (μ-ρ) :=
    le_trans (fun A => mul_le_mul_left ha (η A)) (H.lower β _ hr he)
  refine (add_le_add_left hl (C.visibleEvolution D ν β i ρ)).trans_eq ?_
  conv_rhs => rw [← hi.fixed]
  simp only [Cut.visibleEvolution]
  rw [← Measure.map_add _ _ (H.step_cont β).measurable,← Measure.add_prod,
    Measure.sub_add_cancel_of_le hρ]

theorem invariant_unique (hi : C.YInvariant D ν β i μ) (hj : C.YInvariant D ν β i τ) :
    μ = τ := by
  have := hi.1
  have := hj.1
  by_contra hne
  let ρ := μ ⊓ τ
  have h₁ : ρ ≤ μ := inf_le_left
  have h₂ : ρ ≤ τ := inf_le_right
  have := finite_of_le h₁
  obtain ⟨r,hr,ha⟩ := H.mass_window β (positive_difference hne h₁ h₂)
  obtain ⟨s,_,hb⟩ := H.mass_window β (positive_difference (Ne.symm hne) h₂ h₁)
  obtain ⟨σ,_,hp,_,he⟩ := H.2.2.1.arrival_minor H.2.1 H.1.1 (hr.trans (le_max_left r s))
  let a := min ((μ-ρ) {x | ‖C.projectedMean D ν β i (C.proj D x)‖ ≤ r})
    ((τ-ρ) {x | ‖C.projectedMean D ν β i (C.proj D x)‖ ≤ s})
  have hc : a • σ + C.visibleEvolution D ν β i ρ ≤ ρ :=
    le_inf (H.common_residue hi h₁ (le_max_left r s) he (min_le_left _ _))
      (H.common_residue hj h₂ (le_max_right r s) he (min_le_right _ _))
  have hh := hc Set.univ
  rw [add_apply,smul_apply,smul_eq_mul,H.evolve_total] at hh
  have ht := ENNReal.mul_pos (lt_min ha hb).ne' hp.ne'
  exact ht.not_ge ((ENNReal.add_le_add_iff_right
    (measure_ne_top ρ Set.univ)).mp (hh.trans_eq (zero_add _).symm))

end Support.BranchData
end Whittle
