/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RowLogarithm

/-! # Exponentiating a second-order perturbation under a shared Gaussian envelope -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support.Lattice
variable {z : ℝ} {a b r : ℂ}

def multiplier (a b : ℂ) := 1+a+(b+a^2/2)

theorem exp_remainder (hr : ‖r‖ ≤ 1) :
    ‖Complex.exp r - (1+r+r^2/2)‖ ≤ ‖r‖^3 := by
  have he := Complex.exp_bound hr (show 0 < 3 by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  exact he.trans (mul_le_of_le_one_right (by positivity) (by norm_num))

theorem small_exp (hz : 0 ≤ z) (hu : z ≤ 1/4) (ha : ‖a‖ ≤ z)
    (hb : ‖b‖ ≤ z^2) (hr : ‖r-(a+b)‖ ≤ z^3) :
    ‖Complex.exp r - multiplier a b‖ ≤ 20*z^3 := by
  have h₃ : z^3 ≤ z^2 := pow_le_pow_of_le_one hz (by linarith) (by decide)
  have hd : ‖r-a‖ ≤ 2*z^2 := by
    have he := norm_sub_le_norm_sub_add_norm_sub r (a+b) a
    rw [add_sub_cancel_left] at he
    linarith only [he,hr,h₃,hb]
  have ht : ‖r‖ ≤ 2*z := by
    have hh := norm_le_norm_sub_add r a
    nlinarith only [hh,hd,ha,mul_le_mul_of_nonneg_right hu hz]
  have hq : ‖(r^2-a^2)/2‖ ≤ 3*z^3 := by
    rw [norm_div,Complex.norm_ofNat,sq_sub_sq,norm_mul,div_le_iff₀ (by norm_num)]
    have hs : ‖r+a‖ ≤ 3*z := (norm_add_le _ _).trans (by linarith only [ht,ha])
    exact (mul_le_mul hs hd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h₀ := (exp_remainder (ht.trans (by linarith))).trans
    (pow_le_pow_left₀ (norm_nonneg _) ht 3)
  rw [show Complex.exp r - multiplier a b = Complex.exp r - (1+r+r^2/2) +
    (r-(a+b)) + (r^2-a^2)/2 by unfold multiplier; ring]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₀ hr)) hq).trans ?_)
  nlinarith only [pow_nonneg hz 3]

theorem large_exp {A : ℝ} {x y : ℂ} (hu : 1/4 ≤ z) (ha : ‖a‖ ≤ z) (hb : ‖b‖ ≤ z^2)
    (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A) :
    ‖x-y*multiplier a b‖ ≤ A*(200*z^3) := by
  have hz : 0 < z := by linarith
  have hA := (norm_nonneg _).trans hx
  have hp : ‖multiplier a b‖ ≤ 1+z+(z^2+z^2) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add norm_one.le ha)) ((norm_add_le _ _).trans (add_le_add hb ?_)))
    rw [norm_div,Complex.norm_ofNat,norm_pow]
    exact (div_le_self (by positivity) (by norm_num)).trans (pow_le_pow_left₀ (norm_nonneg _) ha 2)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add hx (mul_le_mul hy hp (norm_nonneg _) hA)).trans ?_
  rw [← mul_one A, mul_one A]
  have h₂ := mul_le_mul_of_nonneg_right hu hz.le
  have h₃ := mul_le_mul_of_nonneg_right hu (sq_nonneg z)
  have hn : 1+(1+z+(z^2+z^2)) ≤ 200*z^3 := by nlinarith only [hu,h₂,h₃]
  simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hn hA

end Support.Lattice
end Whittle
