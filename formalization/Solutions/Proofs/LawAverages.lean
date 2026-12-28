/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WeakClosed

/-! # Cesàro averages of laws and telescoping of bounded tests -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {E : Type*} [MeasurableSpace E] {P : ℕ → Measure E}

def meanLaw (P : ℕ → Measure E) (n : ℕ) : Measure E :=
  ((n:ℝ≥0∞)+1)⁻¹ • ∑ i ∈ range (n+1), P i

theorem meanLaw_prob (hp : ∀ i, IsProbabilityMeasure (P i)) (n : ℕ) :
    IsProbabilityMeasure (meanLaw P n) := by
  constructor
  rw [meanLaw,smul_apply,smul_eq_mul,_root_.sum_apply]
  simp only [measure_univ,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

theorem meanLaw_int (n : ℕ) {g : E → ℝ} (hi : ∀ i, Integrable g (P i)) :
    Integrable g (meanLaw P n) ∧
      (∫ x, g x ∂meanLaw P n) = (1/((n:ℝ)+1)) * ∑ i ∈ range (n+1), ∫ x, g x ∂P i := by
  refine ⟨(integrable_finsetSum_measure.mpr fun i _ => hi i).smul_measure
      (ENNReal.inv_ne_top.mpr (by positivity)),?_⟩
  rw [meanLaw,integral_smul_measure,integral_finsetSum_measure (fun i _ => hi i),
    ENNReal.toReal_inv,ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_natCast,
    ENNReal.toReal_one,smul_eq_mul,one_div]

theorem meanLaw_ae {p : E → Prop} (h : ∀ i, ∀ᵐ x ∂P i, p x) (n : ℕ) :
    ∀ᵐ x ∂meanLaw P n, p x :=
  Measure.ae_smul_measure (ae_finsetSum_measure_iff.mpr fun i _ => h i) _

theorem meanLaw_square {d : ℕ} {P : ℕ → Measure (V d)} {c M : ℝ}
    (h : ∀ i, SquareTail (P i) c M) (n : ℕ) : SquareTail (meanLaw P n) c M := by
  obtain ⟨hi,he⟩ := meanLaw_int n (fun i => (h i).1)
  refine ⟨hi,?_⟩
  rw [he,one_div,inv_mul_le_iff₀ (by positivity)]
  simpa using sum_le_sum (s := range (n+1)) (fun i _ => (h i).2)

theorem meanLaw_balance {g f : E → ℝ} (hi : ∀ i, Integrable g (P i))
    (hj : ∀ i, Integrable f (P i)) (he : ∀ i, ∫ x, f x ∂P i = ∫ x, g x ∂P (i+1))
    {B : ℝ} (hb : ∀ i, |∫ x, g x ∂P i| ≤ B) :
    Tendsto (fun n => (∫ x, f x ∂meanLaw P n) - ∫ x, g x ∂meanLaw P n) atTop (𝓝 0) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (B+B)
  rw [zero_mul] at ht
  refine squeeze_zero_norm (fun n => ?_) ht
  rw [(meanLaw_int n hj).2,(meanLaw_int n hi).2,← mul_sub,← sum_sub_distrib]
  simp_rw [he]
  rw [sum_range_sub (fun i => ∫ x, g x ∂P i),Real.norm_eq_abs,abs_mul,abs_of_pos
    (show (0:ℝ) < 1 / ((n:ℝ)+1) by positivity)]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hb _) (hb _))) (by positivity)

end Whittle
