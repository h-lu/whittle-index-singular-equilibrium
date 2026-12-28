/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LinearTests

/-! # The stationary price cancels and the coefficient has one-sided formulas -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν ξ β : ℝ} {μ : Measure (V d)}

theorem wCost_cont (C : Cut d) (D : Arm d) (ν : ℝ) :
    Continuous (fun z : ℝ × V d => C.wCost D ν z.1 z.2) :=
  (dot_continuous _).comp C.w_cont

theorem wCost_fixed (C : Cut d) (D : Arm d) (ν β : ℝ) : Continuous (C.wCost D ν β) := by
  simpa only [Function.comp_def] using (C.wCost_cont D ν).comp
    (show Continuous (fun x : V d => (β,x)) by fun_prop)

theorem wCost_le (C : Cut d) (D : Arm d) (ν β : ℝ) (x : V d) :
    |C.wCost D ν β x| ≤ ‖C.cost D ν‖ * (2 * (‖C.H‖ * ‖x‖ + |β|)) := by
  refine (abs_dot _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa using C.w_bound β 0 x 0

theorem wCost_int (C : Cut d) (D : Arm d) (ν β : ℝ) [IsFiniteMeasure μ]
    (hi : Integrable (fun x => ‖x‖) μ) : Integrable (C.wCost D ν β) μ := by
  have hb := (((hi.const_mul ‖C.H‖).add (integrable_const |β|)).const_mul 2).const_mul ‖C.cost D ν‖
  refine hb.mono' (C.wCost_fixed D ν β).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact C.wCost_le D ν β x

theorem Singular.wCost_int (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (ν β : ℝ) : Integrable (C.wCost D ν β) (C.mu D β) := by
  have := (h.stationary hS hu β).1
  exact C.wCost_int D ν β (h.mu_first hS hu β)

theorem Singular.lead_change (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hν : ν ∈ C.prices D) (hξ : ξ ∈ C.prices D) :
    C.leadW D ν = C.leadW D ξ := by
  funext β
  have hi := h.stationary hS hu β
  have := hi.1
  let v := (D.gh ξ).2 - (D.gh ν).2
  obtain ⟨ht,he⟩ := h.stationary_dot hS hu β v
  have hv := integrable_dot (h.mu_first hS hu β) v
  have hj : C.JW D ξ β - C.JW D ν β = (ξ-ν)*β := by
    rw [JW,JW,← integral_sub (h.wCost_int hS hu ξ β) (h.wCost_int hS hu ν β)]
    calc
      _ = ∫ x, (ξ-ν)*β + (dot v x - dot v (C.f D β x)) ∂C.mu D β := by
        apply integral_congr_ae
        filter_upwards [hi.2.1] with x hx
        exact h.cost_change hS hν hξ hx (h.w_mem β x)
      _ = _ := by
        have hh : Integrable (fun x => dot v x - dot v (C.f D β x)) (C.mu D β) := hv.sub ht
        rw [integral_add (integrable_const _) hh,integral_sub hv ht,he,integral_const]
        simp
  rw [leadW,leadW]
  linarith [C.k_change D ν ξ β]

theorem wCost_eq (C : Cut d) (D : Arm d) (ν β : ℝ) (x : V d) :
    C.wCost D ν β x =
      C.cost D ν C.j * max (dot C.H x - β) 0 + C.cost D ν C.ell * max (β - dot C.H x) 0 := by
  simp only [wCost,w,dot_add,dot_smul,dot_e]
  ring

theorem Singular.lead_pos_side (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hν : ν ∈ C.prices D) (hβ : 0 ≤ β) :
    C.leadW D ν β = slope C D C.j * (D.index C.j - D.index C.ell) *
      ∫ x, max (dot C.H x - β) 0 ∂C.mu D β := by
  have hv := h.ell_price hS
  rw [h.lead_change hS hu hν hv,leadW,k,max_eq_right (neg_nonpos.mpr hβ),JW]
  simp only [wCost_eq,h.j_cost hS hv,h.ell_cost hS hv,sub_self,mul_zero,zero_mul,
    add_zero,sub_zero,integral_const_mul]

theorem Singular.lead_neg_side (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hν : ν ∈ C.prices D) (hβ : β ≤ 0) :
    C.leadW D ν β = slope C D C.ell * (D.index C.j - D.index C.ell) *
      ∫ x, max (β - dot C.H x) 0 ∂C.mu D β := by
  have hv := h.j_price hS
  rw [h.lead_change hS hu hν hv,leadW,k,max_eq_right hβ,JW]
  simp only [wCost_eq,h.j_cost hS hv,h.ell_cost hS hv,sub_self,mul_zero,zero_mul,
    zero_add,sub_zero,integral_const_mul]

end Cut

theorem Proofs.priceIndependence : PriceIndependenceGoal := by
  intro d D C hS h hu ν hv ξ he
  exact ⟨h.lead_change hS hu hv he,fun _ =>
    ⟨h.lead_pos_side hS hu hv,h.lead_neg_side hS hu hv⟩⟩

end Whittle
