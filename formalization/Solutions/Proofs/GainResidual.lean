/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GainBounds

/-! # Projected support and the exact Bellman residual formula -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K : ℝ}
    {μ : Measure (V d)} {g : V d → ℝ}

theorem Singular.zero_projected (h : C.Singular D) (hD : D.Stochastic)
    (hr : C.Rank D) (hi : C.WInvariant D β μ) (hg : Continuous g)
    (hf : C.Factors D g) (hz : g =ᵐ[μ] 0) (x : V d) (hx : x ∈ tangent d) : g x = 0 := by
  have := hi.1
  have hz' : ∀ᵐ y ∂evolveW C D β μ, g y = 0 := by
    rw [show evolveW C D β μ = μ from hi.2.2]
    exact hz
  have hm := ae_of_ae_map (C.step_cont D β).measurable.aemeasurable hz'
  obtain ⟨y,hy,hy'⟩ := (hi.2.1.and (Measure.ae_ae_of_ae_prod hm)).exists
  let m := C.f D β y
  obtain ⟨u,hu⟩ := hr _ (C.proj_mem D (x-m))
  let z := linear (C.cov D) u
  have he : g x = g (m+z) :=
    hf.eq hx ((tangent d).add_mem (C.f_mem hD β hy) (C.cov_mem hD u))
      (by rw [map_add,show C.proj D z = _ from hu,map_sub]; abel)
  rw [he]
  by_contra hn
  have ho : IsOpen {a | g (m+a) ≠ 0} :=
    isOpen_ne_fun (hg.comp (continuous_const.add continuous_id)) continuous_const
  obtain ⟨r,hr',hb⟩ := Metric.isOpen_iff.mp ho z hn
  have hp : 0 < C.noise D (Metric.ball z r) :=
    gaussian_ball (h.cov_psd hD) z ⟨u,rfl⟩ r hr'
  exact hp.ne' (measure_mono_null hb (ae_iff.mp hy'))

namespace Candidate
variable (H : C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β))
include H

theorem residual_cont : Continuous (fun x => C.residual D ν β x (C.w β x)) :=
  ((C.wCost_fixed D ν β).add ((H.normal.lip.smooth C D).cont.comp
    (C.continuous_f D β))).sub (continuous_const.add H.normal.lip.cont)

theorem residual_projection (h : C.Singular D) (hD : D.Stochastic) :
    C.Factors D (fun x => C.residual D ν β x (C.w β x)) := by
  intro x hx
  have hs := H.normal.factor.smooth h hD (C.f_mem hD β hx)
    (C.f_mem hD β (C.proj_tangent D x)) (C.proj_f hD hx β)
  change dot _ _ + C.smooth D _ (C.f D β x) - (_ + C.v D ν β x) =
    dot _ _ + C.smooth D _ (C.f D β (C.proj D x)) - _
  rw [hs,C.w_proj D hx,H.normal.factor x hx]

theorem gain_integral (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p) :
    Integrable (fun x => C.residual D ν β x (C.w β x)) (C.mu D β) ∧
    C.gainCoefficient D ν β = ∫ x, C.residual D ν β x (C.w β x) ∂C.mu D β := by
  have hm := h.stationary hS hu β
  have := hm.1
  have hw := h.wCost_int hS hu ν β
  have hv : Integrable (C.v D ν β) (C.mu D β) :=
    H.normal.lip.comp_int measurable_id (h.mu_first hS hu β)
  have he : evolveW C D β (C.mu D β) = C.mu D β := hm.2.2
  obtain ⟨hq,ha⟩ := evolve_integral (show Integrable (C.v D ν β)
    (evolveW C D β (C.mu D β)) by rwa [he])
  rw [he] at ha
  refine ⟨(hw.add hq).sub ((integrable_const _).add hv),?_⟩
  change C.JW D ν β - C.JOpt D ν β = ∫ x,
    C.wCost D ν β x + C.Q D β (C.v D ν β) x - (C.JOpt D ν β + C.v D ν β x) ∂C.mu D β
  rw [integral_sub (f := fun x => C.wCost D ν β x + C.Q D β (C.v D ν β) x)
    (g := fun x => C.JOpt D ν β + C.v D ν β x)
    (hw.add hq) ((integrable_const _).add hv),integral_add hw hq,
    integral_add (integrable_const _) hv,integral_const,probReal_univ,one_smul,← ha,JW]
  ring

theorem gain_nonneg (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p) :
    C.JOpt D ν β ≤ C.JW D ν β := by
  apply sub_nonneg.mp
  rw [← gainCoefficient,(H.gain_integral h hS hu).2]
  apply integral_nonneg_of_ae
  filter_upwards [(h.stationary hS hu β).2.1] with x hx
  exact H.residual_nonneg hx (h.w_mem β x)

theorem gain_eq (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (hr : C.Rank D) : C.JW D ν β = C.JOpt D ν β ↔
    ∀ x ∈ tangent d, C.w β x ∈ C.minimizers D ν β x := by
  have hi := h.stationary hS hu β
  have hn : 0 ≤ᵐ[C.mu D β] fun x => C.residual D ν β x (C.w β x) :=
    hi.2.1.mono fun x hx => H.residual_nonneg hx (h.w_mem β x)
  obtain ⟨hi',he⟩ := H.gain_integral h hS hu
  rw [← sub_eq_zero,← gainCoefficient,he,integral_eq_zero_iff_of_nonneg_ae hn hi']
  exact ⟨fun hz x hx => ⟨h.w_mem β x,h.zero_projected hS.1 hr hi H.residual_cont
    (H.residual_projection h hS.1) hz x hx⟩,fun ha => hi.2.1.mono fun x hx => (ha x hx).2⟩

end Candidate
end Cut
end Whittle
