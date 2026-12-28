/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StationaryMoment

/-! # All invariant tails and first moments with a quota shift -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos exp_le_exp exp_neg)
namespace Concentration
variable {d : ℕ} {D : Arm d} {b : Budget} {π : CountLaw d} {p : V d} {q c C : ℝ}

theorem scalar_first (hc : 0 < c) (x : ℝ) : x ≤ (1+1/c) * exp (c*x^2) := by
  have hl := Real.add_one_le_exp (c*x^2)
  have h₁ : 1 ≤ exp (c*x^2) := le_trans (le_add_of_nonneg_left (by positivity)) hl
  have h₂ : x^2 ≤ exp (c*x^2) / c := (le_div_iff₀ hc).mpr (by linarith)
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  linarith [sq_nonneg (x-1/2)]

theorem first_estimate (b : Budget) (hc : 0 < c) (x : ℝ) :
    x ≤ b.t * (1+1/c) * mg c b x := by
  have h := scalar_first hc (Real.sqrt b.N * max x 0)
  rw [mul_pow,Real.sq_sqrt b.N_real.le,← mul_assoc] at h
  rw [Budget.t,mul_assoc,inv_mul_eq_div,le_div_iff₀ b.sqrt_pos,mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_left x 0) b.sqrt_pos.le).trans h

namespace ShiftBound
variable (h : ShiftBound D q p c C) (H : D.StationaryW b π)
include h H

theorem tail (u : ℝ) (hu : 0 ≤ u) :
    π.toMeasure.real {m | ‖proportions b m - p‖ > C*|b.alpha-q| + u} ≤ C * exp (-c * b.N * u^2) := by
  let A := {m | ‖proportions b m - p‖ > C*|b.alpha-q| + u}
  have hm : MeasurableSet A := (Set.to_countable A).measurableSet
  have he (m) : A.indicator (fun _ => exp (c*b.N*u^2)) m ≤ tailTest b p q c C m := by
    by_cases ha : m ∈ A
    · rw [Set.indicator_of_mem ha]
      have hl : u ≤ ‖proportions b m-p‖ - C*|b.alpha-q| :=
        by change C*|b.alpha-q| + u < ‖proportions b m-p‖ at ha; linarith
      have hg := mg_mono h.1.le b hl
      rwa [mg,max_eq_left hu] at hg
    · rw [Set.indicator_of_notMem ha]
      exact (exp_pos _).le
  rw [neg_mul,neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  have hh := (integral_mono (H.onSet.integrable _) (H.onSet.integrable _) he).trans (h.2.2 b π H)
  rw [integral_indicator_const _ hm,smul_eq_mul] at hh
  exact hh

theorem mean :
    ∫ m, ‖proportions b m - p‖ ∂π.toMeasure ≤
      C*|b.alpha-q| + b.t * (1+1/c) * C := by
  have he (m) : ‖proportions b m-p‖ ≤ C*|b.alpha-q| +
      b.t * (1+1/c) * tailTest b p q c C m :=
    sub_le_iff_le_add'.mp (first_estimate b h.1 _)
  have hh := integral_mono (H.onSet.integrable _) (H.onSet.integrable _) he
  rw [integral_add (integrable_const _) (H.onSet.integrable _),integral_const,probReal_univ,
    one_smul,integral_const_mul] at hh
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left (h.2.2 b π H)
    (mul_nonneg b.t_pos.le (by have := h.1; positivity))) _)

end ShiftBound
end Concentration
end Whittle
