/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TaylorScale

/-! # Uniform choices of constants in the two sampling estimates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos exp_le_exp)
variable {P L K G c t s r : ℝ}

theorem polynomial_sampling (hP : 0 < P) (hL : 0 ≤ L) (ht : 0 < t) (hs : 1 ≤ s)
    (y : ℝ) (hy : 1+y ≤ K*s) (hy' : 0 ≤ y) :
    P*(4*L*(1+y)^2*(t*s)+0+t*s^3) ≤ P*(4*L*K^2+1)*t*s^3 := by
  have hs' := zero_lt_one.trans_le hs
  have hh : 4*L*(1+y)^2*(t*s) ≤ 4*L*(K*s)^2*(t*s) := by gcongr
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hh le_rfl) le_rfl) hP.le).trans_eq ?_
  ring

theorem exponential_sampling (hP : 0 < P) (hL : 0 < L) (hK : 0 < K) (hG : 0 ≤ G) :
    ∃ M : ℝ, 0 < M ∧ ∀ c t s r : ℝ, 0 < t → 1 ≤ s → s ≤ r →
      P*(expQuad L ((K+1)*r)*(t*s)+G*exp (-c*r^2)+t*s^3) ≤
        M*t*exp (M*r^2)+M*exp (-c*r^2) := by
  let M := P*(L+1)+P*G+(L*(K+1)^2+3)
  have h₁ : P*(L+1) ≤ M := by unfold M; linarith [mul_nonneg hP.le hG, mul_nonneg hL.le (sq_nonneg (K+1))]
  have h₂ : P*G ≤ M := by unfold M; linarith [mul_nonneg hP.le (add_nonneg hL.le zero_le_one), mul_nonneg hL.le (sq_nonneg (K+1))]
  have h₃ : L*(K+1)^2+3 ≤ M := le_add_of_nonneg_left (by positivity)
  refine ⟨M,by unfold M; positivity,?_⟩
  intro c t s r ht hs hsr
  have hr := hs.trans hsr
  have hs' := zero_lt_one.trans_le hs
  have he : s ≤ exp (1*r^2) := by
    have h := poly_gauss hr 1
    rw [pow_one,Nat.cast_one] at h
    linarith
  have hn : s^3 ≤ exp (M*r^2) := by
    refine (pow_le_pow_left₀ hs'.le (show s ≤ 1+r by linarith) 3).trans
      ((poly_gauss hr 3).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))))
    norm_num
    exact le_trans (le_add_of_nonneg_left (by positivity)) h₃
  have hx : expQuad L ((K+1)*r) * s ≤ L*exp (M*r^2) := by
    rw [expQuad,mul_assoc,mul_pow,← mul_assoc L ((K+1)^2)]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_) hL.le
    rw [← Real.exp_add,← add_mul,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ ht.le)
    (exp_pos (M*r^2)).le
  have hd := mul_le_mul_of_nonneg_right h₂ (exp_pos (-c*r^2)).le
  nlinarith only [hb,hd,mul_le_mul_of_nonneg_left hx (mul_pos hP ht).le,
    mul_le_mul_of_nonneg_left hn (mul_pos hP ht).le]

end Whittle
