/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FrequencyWeight

/-! # Integrable pointwise remainder after exponentiation on the small-frequency region -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Whittle.Fourier
namespace Support.Lattice
variable {d k : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}
    {v : V d} {W : ℝ}

theorem log_correction (C : Cut d) (hD : D.Stochastic) (hf : Feasible b m l)
    (hv : 2*‖v‖ ≤ W) (hw : 1 ≤ W) (ht : b.t*W ≤ 1/4)
    (he : 3*(2*‖v‖)^5+‖mixRow C D cum4 (C.X b m - C.U b m l) v‖ ≤ W) :
    let w := C.X b m - C.U b m l
    let r := logSum C D b m l v - normalLog C D v
    Complex.exp (logSum C D b m l v) = charFun (partLaw C D b m l false) v ∧
    ‖r - (b.t * firstLog C D w v + (b.t:ℂ)^2*secondLog C D w v)‖ ≤ (b.t*W)^3 := by
  have hp := b.t_pos
  have hu : 2*‖b.t • v‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left hv hp.le,ht]
  refine ⟨exp_sum_log C hD b m l v hu,?_⟩
  rw [sub_sub,← add_assoc]
  have hr := log_error C hD hf _ hu
  dsimp only at hr
  rw [← sub_sub] at hr
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hr le_rfl).trans ?_)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,mul_pow]
  have h₀ := mul_le_mul_of_nonneg_left (he.trans (le_self_pow₀ hw (show 3 ≠ 0 by decide)))
    (pow_nonneg hp.le 3)
  linarith only [h₀]

theorem perturbed_product {x y r a b : ℂ} {A z : ℝ} (hz : 0 ≤ z)
    (ha : ‖a‖ ≤ z) (hb : ‖b‖ ≤ z^2)
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A)
    (he : z ≤ 1/4 → x = y * Complex.exp r ∧ ‖r-(a+b)‖ ≤ z^3) :
    ‖x-y*multiplier a b‖ ≤ A*(200*z^3) := by
  rcases le_total (1/4) z with hu|hu
  · exact large_exp hu ha hb hx hy
  obtain ⟨ht,hr⟩ := he hu
  rw [ht,← mul_sub,norm_mul]
  exact mul_le_mul hy ((small_exp hz hu ha hb hr).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))) (norm_nonneg _)
    ((norm_nonneg _).trans hy)

end Support.Lattice
end Whittle
