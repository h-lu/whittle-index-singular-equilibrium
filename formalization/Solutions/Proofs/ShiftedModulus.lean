/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HybridLaw

/-! # Controlling shifted tests inside the ball and on its complement -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_pos exp_le_exp)
variable {d : ℕ} {x y m : V d} {g : V d → ℝ} {c A K L r : ℝ}

theorem one_add_norm_le (x y : V d) :
    1+‖x+y‖ ≤ (1+‖x‖)*(1+‖y‖) := by
  nlinarith only [norm_add_le x y,mul_nonneg (norm_nonneg x) (norm_nonneg y)]

theorem TangentTail.integral {μ : Measure (V d)} {M : ℝ} (h : TangentTail μ c M) (hc : 0 < c)
    (hg : Continuous g) (hb : ∀ z, |g z| ≤ A*(1+‖z‖)^2) (ha : 0 ≤ A) (m : V d) :
    Integrable (fun z => g (m+z)) μ := by
  refine ((h.tail.polynomial hc 2).1.const_mul (A*(1+‖m‖)^2)).mono'
    (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,mul_assoc,← mul_pow]
  exact (hb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (one_add_norm_le _ _) 2) ha)

theorem TangentLip.shift_poly (h : TangentLip g (fun r => A*(1+r)^2)) (ha : 0 ≤ A)
    (hm : m ∈ tangent d) (hx : x ∈ tangent d) (hy : y ∈ tangent d) :
    |g (m+x) - g (m+y)| ≤
      4*A*(1+‖m‖)^2*(quadWeight x+quadWeight y)*‖x-y‖ := by
  let r := (1+‖m‖)*(1+max ‖x‖ ‖y‖)
  have hp : 1 ≤ r := one_le_mul_of_one_le_of_one_le (by simp)
    (le_add_of_nonneg_right ((norm_nonneg x).trans (le_max_left _ _)))
  have hb (z : V d) (hz : ‖z‖ ≤ max ‖x‖ ‖y‖) : 1+‖m+z‖ ≤ r :=
    (one_add_norm_le _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) (by positivity))
  let s := max 1 (max ‖m+x‖ ‖m+y‖)
  have hh := h s (le_max_left _ _) _ ((tangent d).add_mem hm hx) _
    ((tangent d).add_mem hm hy) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _))
  dsimp only at hh
  rw [add_sub_add_left_eq_sub] at hh
  have he : 1+s ≤ 2*r := by
    have hs : s ≤ r := max_le hp (max_le (by linarith [hb x (le_max_left _ _)])
      (by linarith [hb y (le_max_right _ _)]))
    linarith
  have hh' : (1+max ‖x‖ ‖y‖)^2 ≤ quadWeight x+quadWeight y := by
    unfold quadWeight
    rcases max_choice ‖x‖ ‖y‖ with he'|he' <;> rw [he'] <;> nlinarith [sq_nonneg (1+‖x‖),
      sq_nonneg (1+‖y‖)]
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hp' : 0 ≤ s := one_pos.le.trans (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) ha).trans ?_
  unfold r
  rw [mul_pow,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh' (by positivity))
  exact le_of_eq (by ring)

theorem tail_quad (hc : 0 < c) (hr : 1 ≤ r) (hx : r ≤ ‖x‖) :
    (1+‖x‖)^2 ≤ exp (4/(c/2))*exp (-(c/2)*r^2)*sqWeight c x := by
  refine (pow_sq_weight (half_pos hc) 2 x).trans ?_
  rw [sqWeight,sqWeight,← Real.exp_add,← Real.exp_add,← Real.exp_add,exp_le_exp]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hx 2) hc.le]

end Whittle
