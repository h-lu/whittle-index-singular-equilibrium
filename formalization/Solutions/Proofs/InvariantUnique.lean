/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StationaryOrder

/-! # The common component forces uniqueness on the whole tangent space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {β : ℝ} {μ ν ρ : Measure (V d)}

theorem stationary_lower (hμ : evolveW C D β μ = μ) (n : ℕ) {η : Measure (V d)}
    {s : Set (V d)} (hs : MeasurableSet s) (h : ∀ᵐ x ∂μ, x ∈ s → η ≤ C.trans D β n x) :
    μ s • η ≤ μ := by
  apply Measure.le_iff.mpr
  intro A hA
  have he := C.evolve_iter D β μ n hA
  rw [Function.iterate_fixed hμ n] at he
  rw [smul_apply,smul_eq_mul,mul_comm,he,← Measure.restrict_apply_univ (μ := μ) s,
    ← lintegral_const]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := s)) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem hs] with x hx hx'
  exact hx hx' A

theorem stationary_residue (hμ : C.WInvariant D β μ) (hρ : evolveW C D β ρ = ρ)
    (hle : ρ ≤ μ) (hc : ∀ᵐ x ∂μ, x ∈ C.slice D β)
    {n : ℕ} {r : ℝ} {η : Measure (V d)}
    (h : ∀ x, x-C.origin D β ∈ C.reachable D → ‖x-C.origin D β‖ ≤ r → η ≤ C.trans D β n x)
    {c : ℝ≥0∞} {u : ℝ} (hu : u ≤ r) (hm : c ≤ (μ-ρ) {x | ‖x-C.origin D β‖ ≤ u}) :
    c • η + ρ ≤ μ := by
  have := hμ.1
  have := finite_of_le hle
  have he := evolve_sub (C := C) (D := D) (β := β) hμ.2.2 hρ hle
  have hs : MeasurableSet {x | ‖x-C.origin D β‖ ≤ u} :=
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have ht : (μ-ρ) {x | ‖x-C.origin D β‖ ≤ u} • η ≤ μ-ρ := by
    apply stationary_lower he n hs
    filter_upwards [hc.filter_mono (ae_mono (show μ-ρ ≤ μ from Measure.sub_le))] with x hx
    exact fun H => h x hx (le_trans H hu)
  have ht' : c • η ≤ μ - ρ := fun A => (mul_le_mul_left hm (η A)).trans (ht A)
  exact (add_le_add_left ht' ρ).trans_eq (Measure.sub_add_cancel_of_le hle)

theorem Cut.Singular.invariant_unique (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (hμ : C.WInvariant D β μ) (hν : C.WInvariant D β ν) : μ = ν := by
  have := hμ.1
  have := hν.1
  by_contra hne
  let ρ := μ ⊓ ν
  have h₁ : ρ ≤ μ := inf_le_left
  have h₂ : ρ ≤ ν := inf_le_right
  have := finite_of_le h₁
  have he : evolveW C D β ρ = ρ := evolve_inf hμ.2.2 hν.2.2
  obtain ⟨r,hr,ha⟩ := bound_truncation (positive_difference hne h₁ h₂) (C.origin D β)
  obtain ⟨s,_,hb⟩ := bound_truncation (positive_difference (Ne.symm hne) h₂ h₁) (C.origin D β)
  obtain ⟨n,_,η,hp,hm⟩ := h.common hS β (hr.trans (le_max_left r s)) (C.origin D β)
  have hf := le_inf (stationary_residue hμ he h₁ (h.slice_ae hS hu hμ)
    hm (le_max_left r s) (min_le_left _ ((ν-ρ) {x | ‖x-C.origin D β‖ ≤ s})))
    (stationary_residue hν he h₂ (h.slice_ae hS hu hν)
      hm (le_max_right r s) (min_le_right _ _))
  have hc := hf Set.univ
  rw [add_apply,smul_apply,smul_eq_mul] at hc
  have ht := ENNReal.mul_pos (lt_min ha hb).ne' hp.ne'
  exact ht.not_ge ((ENNReal.add_le_add_iff_right
    (measure_ne_top ρ Set.univ)).mp (hc.trans_eq (zero_add _).symm))

end Whittle
