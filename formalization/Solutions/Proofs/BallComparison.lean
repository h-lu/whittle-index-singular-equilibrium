/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ShiftedModulus

/-! # Gaussian tail remainder for a test with exponentially growing local Lipschitz constants -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_pos exp_le_exp)
variable {d : ℕ} {x y m : V d} {g : V d → ℝ} {c A K L r : ℝ}

def tailConstant (c A K : ℝ) := 2*A*(1+K)^2*exp (4/(c/2))

theorem tailConstant_nonneg (ha : 0 ≤ A) (c K : ℝ) : 0 ≤ tailConstant c A K := by
  unfold tailConstant
  positivity

theorem tail_shift (hc : 0 < c) (ha : 0 ≤ A) (hg : ∀ z, |g z| ≤ A*(1+‖z‖)^2)
    (hr : 1 ≤ r) (hk : 0 ≤ K) (hm : ‖m‖ ≤ K*r) (hx : r ≤ ‖x‖) (hy : ‖y‖ ≤ ‖x‖) :
    |g (m+x) - g (m+y)| ≤ tailConstant c A K*exp (-(c/2)*r^2)*sqWeight c x := by
  have hb (z : V d) (hz : ‖z‖ ≤ ‖x‖) :
      |g (m+z)| ≤ A*((1+K)*(1+‖x‖))^2 := by
    refine (hg _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) ha)
    linarith only [norm_add_le m z,hm,hz,hk,mul_le_mul_of_nonneg_left hx hk]
  refine (abs_sub _ _).trans ((add_le_add (hb x le_rfl) (hb y hy)).trans ?_)
  have hh := mul_le_mul_of_nonneg_left (tail_quad hc hr hx)
    (show 0 ≤ 2*A*(1+K)^2 by positivity)
  unfold tailConstant
  nlinarith only [hh]

theorem TangentLip.shift_exp (h : TangentLip g (expQuad L)) (hl : 0 < L) (hc : 0 < c)
    (ha : 0 ≤ A) (hg : ∀ z, |g z| ≤ A*(1+‖z‖)^2) (hr : 1 ≤ r)
    (hk : 0 ≤ K) (hm' : ‖m‖ ≤ K*r) (hm : m ∈ tangent d)
    (hx : x ∈ tangent d) (hy : y ∈ tangent d) :
    |g (m+x) - g (m+y)| ≤
      expQuad L ((K+1)*r)*(quadWeight x+quadWeight y)*‖x-y‖ +
        tailConstant c A K*exp (-(c/2)*r^2)*(sqWeight c x+sqWeight c y) := by
  have hb := tailConstant_nonneg ha c K
  have hx' := sqWeight_pos c x
  have hy' := sqWeight_pos c y
  have hw : 1 ≤ quadWeight x + quadWeight y := by
    unfold quadWeight
    nlinarith [norm_nonneg x,sq_nonneg (1+‖y‖)]
  have he := expQuad_pos hl ((K+1)*r)
  by_cases ht : ‖x‖ ≤ r ∧ ‖y‖ ≤ r
  · have hp : 1 ≤ (K+1)*r := one_le_mul_of_one_le_of_one_le (by linarith) hr
    have hs := h _ hp _ ((tangent d).add_mem hm hx) _ ((tangent d).add_mem hm hy)
      (by linarith [norm_add_le m x,ht.1]) (by linarith [norm_add_le m y,ht.2])
    rw [add_sub_add_left_eq_sub] at hs
    exact hs.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right he.le hw) (norm_nonneg _)) (by positivity))
  refine le_add_of_nonneg_of_le (mul_nonneg
    (mul_nonneg he.le (zero_le_one.trans hw)) (norm_nonneg _)) ?_
  rcases le_total ‖y‖ ‖x‖ with hu|hu
  · have hv : r ≤ ‖x‖ := le_of_not_ge fun hv => ht ⟨hv,hu.trans hv⟩
    refine (tail_shift hc ha hg hr hk hm' hv hu).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy'.le) (by positivity)
  have hv : r ≤ ‖y‖ := le_of_not_ge fun hv => ht ⟨hu.trans hv,hv⟩
  rw [abs_sub_comm]
  refine (tail_shift hc ha hg hr hk hm' hv hu).trans ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx'.le) (by positivity)

end Whittle
