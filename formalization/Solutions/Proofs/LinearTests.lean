/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StationaryContinuity

/-! # Linear tests of the invariant Gaussian law and the price-change identity -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν ξ β : ℝ} {x u : V d} {μ : Measure (V d)}

theorem integrable_dot (hi : Integrable (fun x => ‖x‖) μ) (v : V d) :
    Integrable (dot v) μ := by
  apply (hi.const_mul ‖v‖).mono' (dot_continuous v).aestronglyMeasurable
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact abs_dot _ _

namespace Cut

theorem Singular.mu_first (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (β : ℝ) : Integrable (fun x => ‖x‖) (C.mu D β) := by
  obtain ⟨_,_,hc,_,hh⟩ := h.stationary_square hS hu |β|
  exact (((hh β le_rfl).2).first hc).1

theorem Singular.Q_dot (h : C.Singular D) (hD : D.Stochastic) (β : ℝ) (v : V d) :
    C.Q D β (dot v) = fun x => dot v (C.f D β x) := by
  have hi : Integrable (dot v) (C.noise D) := integrable_dot IsGaussian.integrable_id.norm v
  have he : ∫ z, dot v z ∂C.noise D = 0 := by
    simp only [dot_inner]
    change ∫ z, innerSL ℝ v z ∂C.noise D = 0
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      (h.centered hD).2.2.2.1,map_zero]
  funext x
  simp only [Q,dot_add]
  rw [integral_add (integrable_const _) hi,he,integral_const]
  simp

theorem Singular.stationary_dot (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (β : ℝ) (v : V d) :
    Integrable (fun x => dot v (C.f D β x)) (C.mu D β) ∧
      ∫ x, dot v x ∂C.mu D β = ∫ x, dot v (C.f D β x) ∂C.mu D β := by
  have hI := h.stationary hS hu β
  have := hI.1
  have he : evolveW C D β (C.mu D β) = C.mu D β := hI.2.2
  have hi : Integrable (dot v) (evolveW C D β (C.mu D β)) := by
    rw [he]
    exact integrable_dot (h.mu_first hS hu β) v
  have ht := evolve_integral hi
  rwa [he,h.Q_dot hS.1] at ht

theorem Singular.cost_change (h : C.Singular D) (hS : D.Standard) (hv : ν ∈ C.prices D)
    (hξ : ξ ∈ C.prices D) (hx : x ∈ tangent d) (hu : u ∈ C.actions β x) :
    let v := (D.gh ξ).2 - (D.gh ν).2
    dot (C.cost D ξ) u - dot (C.cost D ν) u =
      (ξ-ν)*β + (dot v x - dot v (C.drift D x u)) := by
  intro v
  have he : C.cost D ξ - C.cost D ν = (ξ-ν) • gamma C D := by
    ext i
    exact h.cost_diff hS hv hξ i
  have ht : dot v (C.drift D x u - x) = -(ξ-ν) * psi C D (C.drift D x u - x) := by
    rw [dot_comm]
    unfold v
    rw [dot_sub]
    exact bias_change hS (h.evaluates hS hv) (h.evaluates hS hξ)
      ((tangent d).sub_mem (C.drift_mem hS.1 hx u) hx)
  rw [dot_sub] at ht
  rw [dot_comm _ u,dot_comm (C.cost D ν),← dot_sub,he,dot_smul,dot_comm u,
    C.gamma_drift hS hx hu]
  linarith

theorem k_change (C : Cut d) (D : Arm d) (ν ξ β : ℝ) :
    C.k D ξ β - C.k D ν β = (ξ-ν)*β := by
  rcases le_total 0 β with he|he
  · rw [k,k,max_eq_left he,max_eq_right (neg_nonpos.mpr he)]
    ring
  · rw [k,k,max_eq_right he,max_eq_left (neg_nonneg.mpr he)]
    ring

end Cut
end Whittle
