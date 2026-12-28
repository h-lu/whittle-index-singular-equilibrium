/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.AverageIdentification

/-! # The full vanishing-discount limit after lower-average comparison -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ} {x : V d}

namespace TrackingData
variable (T : C.TrackingData D ν) (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
include T h hS hs

theorem rho_limit (β : ℝ) :
    Tendsto (discountedRho C D ν β) (𝓝[<] 1) (𝓝 (C.JOpt D ν β)) := by
  intro s hs'
  by_contra hn
  have hf : ∃ᶠ θ in 𝓝[<] (1:ℝ), discountedRho C D ν β θ ∉ s := by
    intro he
    apply hn
    exact he.mono fun _ ha => not_not.mp ha
  obtain ⟨t,ht,he⟩ := exists_seq_forall_of_frequently
    (hf.and_eventually (show ∀ᶠ θ in 𝓝[<] (1:ℝ), θ ∈ Set.Ioo (0:ℝ) 1 from
      Ioo_mem_nhdsLT zero_lt_one))
  have hm (n : ℕ) := (he n).2
  obtain ⟨J,φ,hφ,hj⟩ := T.scalar_subseq h hS hs β hm
  have ha := (ht.mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop
  obtain ⟨g,ψ,hψ,_,hg⟩ := T.compact h hS hs β (t := t ∘ φ) (fun n => hm _) ha
  have H := T.cluster h hS hs (t := (t ∘ φ) ∘ ψ) (fun n => hm _)
    (ha.comp hψ.tendsto_atTop) hg (hj.comp hψ.tendsto_atTop)
  rw [H.identify h hS hs] at hs'
  obtain ⟨n,hn'⟩ := ((hj.comp hψ.tendsto_atTop).eventually hs').exists
  exact (he _).1 hn'

theorem opt_bound (hb : |β| ≤ R) :
    0 ≤ C.JOpt D ν β ∧ C.JOpt D ν β ≤ T.topCost R := by
  have he : ∀ᶠ θ in 𝓝[<] (1:ℝ), θ ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have hl := T.rho_limit h hS hs β
  exact ⟨ge_of_tendsto hl (he.mono fun _ hθ => (T.rho_bound h hS hs hθ hb).1),
    le_of_tendsto hl (he.mono fun _ hθ => (T.rho_bound h hS hs hθ hb).2)⟩

theorem opt_lip : LipschitzWith ⟨T.Q,T.q_nonneg⟩ (C.JOpt D ν) := by
  have hb (β γ) : C.JOpt D ν β - C.JOpt D ν γ ≤ T.Q*|β-γ| := by
    apply le_of_tendsto ((T.rho_limit h hS hs β).sub (T.rho_limit h hS hs γ))
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with θ hθ
    exact T.rho_diff h hS hs hθ β γ
  apply LipschitzWith.of_dist_le_mul
  intro β γ
  rw [Real.dist_eq,Real.dist_eq]
  have he := hb γ β
  rw [abs_sub_comm] at he
  exact abs_le.mpr ⟨by change -(T.Q*|β-γ|) ≤ _; linarith, hb _ _⟩

theorem discounted_finite (β : ℝ) (hx : x ∈ tangent d) (θ : ℝ) (ht : θ ∈ Set.Ioo (0:ℝ) 1) :
    C.discounted D ν β θ x < ⊤ := by
  rw [T.discounted_eq h hS hs ht β hx]
  exact ENNReal.ofReal_lt_top

end TrackingData
end Cut

theorem Proofs.discounted : DiscountedGoal := by
  intro d D C ν hS h hs R hR
  obtain ⟨T⟩ := h.trackingData hS ν
  refine ⟨⟨T.K,T.k_nonneg⟩,T.topCost R,T.topCost_pos hR.le,?_⟩
  intro β hb
  refine ⟨T.rho_limit h hS hs β,?_⟩
  intro θ ht
  have H := T.normalized h hS hs ht β
  have he := T.bias_relative h hS hs ht β
  have hh := T.rho_bound h hS hs ht hb
  refine ⟨hh.1,hh.2,H.convex.congr he,?_,?_⟩
  · apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro x hx y hy
    change ‖C.relative D ν β θ x-C.relative D ν β θ y‖ ≤ T.K*‖x-y‖
    rw [← he hx,← he hy,Real.norm_eq_abs]
    exact H.lip.bound _ _
  · intro x hx
    refine ⟨?_,T.discounted_finite h hS hs β hx θ ht,T.discounted_equation h hS hs ht β x hx⟩
    intro z hz
    rw [← he ((tangent d).add_mem hx (Cut.invisible_mem hz)),← he hx,H.coset hx hz]

end Whittle
