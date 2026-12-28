/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Arm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # A uniform exponential-square estimate from two-sided moment generating functions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Real
namespace Concentration
variable {X : Type*} [Fintype X] {w x : X → ℝ}

theorem bounded_mgf (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (hb : ∀ i, |x i| ≤ 1) (hz : ∑ i, w i * x i = 0) (u : ℝ) :
    ∑ i, w i * exp (u * x i) ≤ exp (u^2 / 2) := by
  have he (i) : exp (u * x i) ≤
      exp u * ((1+x i)/2) + exp (-u) * ((1-x i)/2) := by
    obtain ⟨hl,hh⟩ := abs_le.mp (hb i)
    have h := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ (-u))
      (show 0 ≤ (1+x i)/2 by linarith) (show 0 ≤ (1-x i)/2 by linarith)
      (by ring)
    simp only [smul_eq_mul] at h
    rw [show (1+x i)/2*u+(1-x i)/2*(-u) = u*x i by ring] at h
    exact h.trans_eq (by ring)
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (he i) (hw i)).trans ?_
  refine le_trans ?_ (cosh_le_exp_half_sq u)
  have hi (i) : w i * (exp u * ((1+x i)/2) + exp (-u) * ((1-x i)/2)) =
      w i * cosh u + w i * x i * ((exp u-exp (-u))/2) := by rw [cosh_eq]; ring
  simp_rw [hi]
  rw [sum_add_distrib,← sum_mul,← sum_mul,ht,hz,zero_mul,add_zero,one_mul]

def slice (k : ℕ) (x : ℝ) :=
  exp (1/4 - 3*k/4) * (exp (√k * x) + exp (-√k * x))

theorem slice_bound (x : ℝ) : exp (x^2 / 4) ≤ slice ⌊x^2⌋₊ x := by
  let k := ⌊x^2⌋₊
  have hl : √k ≤ |x| := sqrt_le_iff.mpr ⟨abs_nonneg _,by
    rw [sq_abs]; exact Nat.floor_le (sq_nonneg _)⟩
  have hh : (k : ℝ) ≤ √k * |x| := by
    exact (le_of_eq (Real.mul_self_sqrt (Nat.cast_nonneg k)).symm).trans
      (mul_le_mul_of_nonneg_left hl (sqrt_nonneg _))
  have hu : x^2 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h : exp (√k * |x|) ≤ exp (√k*x) + exp (-√k*x) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h,mul_neg,← neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos (1/4-3*k/4)).le)
  rw [← exp_add,exp_le_exp]
  linarith

def squareBound : ℝ := 2 * exp (1/4) * (1 / (1 - exp (-1/4)))

theorem squareBound_pos : 0 < squareBound := by
  have h : exp (-1/4) < 1 := exp_lt_one_iff.mpr (by norm_num)
  exact mul_pos (by positivity) (div_pos one_pos (sub_pos.mpr h))

theorem square_mgf (hw : ∀ i, 0 ≤ w i)
    (h : ∀ u : ℝ, ∑ i, w i * exp (u * x i) ≤ exp (u^2 / 2)) :
    ∑ i, w i * exp ((x i)^2/4) ≤ squareBound := by
  let n := (∑ i, ⌊(x i)^2⌋₊) + 1
  have hx (i) : exp ((x i)^2/4) ≤ ∑ k ∈ range n, slice k (x i) := by
    apply (slice_bound _).trans
    exact single_le_sum (f := fun k => slice k (x i)) (fun k _ => by unfold slice; positivity)
      (mem_range.mpr (Nat.lt_succ_of_le (single_le_sum (f := fun j => ⌊(x j)^2⌋₊)
        (fun _ _ => Nat.zero_le _) (mem_univ i))))
  have hk (k : ℕ) : ∑ i, w i * slice k (x i) ≤ 2 * exp (1/4) * exp (-1/4)^k := by
    have hl := add_le_add (h √k) (h (-√k))
    rw [neg_sq,Real.sq_sqrt (Nat.cast_nonneg k)] at hl
    refine le_trans ?_ (le_of_eq (show exp (1/4-3*k/4) * (exp (k/2) + exp (k/2)) =
        2 * exp (1/4) * exp (-1/4)^k by
      rw [← exp_nat_mul,mul_add,← two_mul,← exp_add, mul_assoc 2,← exp_add]
      ring_nf))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (exp_pos (1/4-3*k/4)).le)
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun i _ => le_of_eq (by unfold slice; ring)
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw i)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (s := range n) fun k _ => hk k).trans ?_
  rw [← mul_sum,squareBound]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num : -(1:ℝ)/4 < 0))),
    geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

end Concentration
end Whittle
