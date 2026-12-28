/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StationaryPrice
public import Whittle.Support.Orders

/-! # Summable deterministic costs and price independence of the ray test -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {x : V d} {ν ξ : ℝ}

theorem Singular.deterministic_sum (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hx : x ∈ tangent d) :
    Summable fun n : ℕ => ‖(C.f D 0)^[n] x‖ := by
  obtain ⟨k,L,P,a,hg⟩ := h.gauge hS hu
  have he (n : ℕ) : C.gauge D k ((C.f D 0)^[n] x) ≤ a^n * C.gauge D k x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ht := hg.perturbed _ (C.f_pow_mem hS.1 0 hx n) 0 0
      simp only [add_zero,abs_zero,norm_zero,mul_zero] at ht
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact ht.trans (mul_le_mul_of_nonneg_left ih hg.nonneg)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => (hg.lower _).trans (he n))
    ((summable_geometric_of_lt_one hg.nonneg hg.lt).mul_right _)

theorem Singular.ray_sum (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (ν : ℝ) (hx : x ∈ tangent d) : Summable (C.deterministicCosts D ν x) := by
  refine Summable.of_norm_bounded
    ((((h.deterministic_sum hS hu hx).mul_left ‖C.H‖).mul_left 2).mul_left ‖C.cost D ν‖) ?_
  intro n
  rw [deterministicCosts,Real.norm_eq_abs]
  simpa only [abs_zero,add_zero] using C.wCost_le D ν 0 ((C.f D 0)^[n] x)

theorem Singular.DW_diff (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (hv : ν ∈ C.prices D) (hξ : ξ ∈ C.prices D) (hx : x ∈ tangent d) :
    C.DW D ξ x - C.DW D ν x = dot ((D.gh ξ).2 - (D.gh ν).2) x := by
  let v := (D.gh ξ).2 - (D.gh ν).2
  let y := fun n : ℕ => (C.f D 0)^[n] x
  have he (n) : C.deterministicCosts D ξ x n - C.deterministicCosts D ν x n =
      dot v (y n) - dot v (y (n+1)) := by
    have ht := h.cost_change hS hv hξ (C.f_pow_mem hS.1 0 hx n) (h.w_mem 0 (y n))
    simp only [mul_zero,zero_add] at ht
    simp only [y,Function.iterate_succ_apply']
    exact ht
  have hz : Tendsto y atTop (𝓝 0) := (h.deterministic_sum hS hu hx).of_norm.tendsto_atTop_zero
  have hl := ((h.ray_sum hS hu ξ hx).hasSum.sub (h.ray_sum hS hu ν hx).hasSum).tendsto_sum_nat
  simp only [he,sum_range_sub' (fun n => dot v (y n))] at hl
  have ht := (tendsto_const_nhds (x := dot v (y 0))).sub (((dot_continuous v).tendsto 0).comp hz)
  rw [dot_inner v 0,inner_zero_right,sub_zero] at ht
  exact tendsto_nhds_unique hl ht

end Cut

theorem Proofs.rayPrice : RayPriceGoal := by
  intro d D C hS h hu ν hv ξ he x hx
  refine ⟨h.ray_sum hS hu ν hx,?_⟩
  intro u ha
  have h1 := h.DW_diff hS hu hv he hx
  have h2 := h.DW_diff hS hu hv he (C.drift_mem hS.1 hx u)
  have h3 := h.cost_change hS hv he hx ha
  dsimp only at h3
  linarith

end Whittle
