/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.DiscrepancyCap

/-! # Averaging the uniform cap over exceptional actions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos)
variable {b : Budget} {A B c K : ℝ}

theorem Budget.rare_cap (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (b : Budget) :
    A*exp (-c*b.N)*(B/b.t) ≤ A*(1/(c/2))^2*B*b.t^2 := by
  have ht := b.t_pos
  have he := pow_le_pow_left₀ (exp_pos _).le (b.exp_le_sq (half_pos hc)) 2
  rw [sq (exp _),← Real.exp_add,show -(c/2)*b.N + -(c/2)*b.N = -c*b.N by ring] at he
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hA)
    (div_nonneg hB ht.le)).trans ?_
  rw [show A*(1/(c/2)*b.t^2)^2*(B/b.t) = A*(1/(c/2))^2*B*b.t^2*b.t by field_simp]
  exact mul_le_of_le_one_right (by positivity) b.t_le_one

theorem OnSet.rare_average {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Countable Y] {p : PMF Y} {s : Finset Y} {E : Set Y} {f g : Y → ℝ}
    (H : OnSet p s) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c)
    (he : p.toMeasure.real E ≤ A*exp (-c*b.N)) (hg : ∀ y, 0 ≤ g y)
    (hi : (∫ y, g y ∂p.toMeasure) ≤ K)
    (hf : ∀ y ∈ s, |f y| ≤ B/b.t)
    (hl : ∀ y ∈ s, y ∉ E → |f y| ≤ g y) :
    |∫ y, f y ∂p.toMeasure| ≤ K + A*(1/(c/2))^2*B*b.t^2 := by
  have hm : ∀ᵐ y ∂p.toMeasure, |f y| ≤ g y + E.indicator (fun _ => B/b.t) y := by
    filter_upwards [H.ae] with y hy
    by_cases h : y ∈ E
    · rw [Set.indicator_of_mem h]
      exact (hf y hy).trans (le_add_of_nonneg_left (hg y))
    rw [Set.indicator_of_notMem h,add_zero]
    exact hl y hy h
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (H.integrable _)
    (H.integrable _) hm).trans ?_)
  rw [integral_add (H.integrable _) (H.integrable _),
    integral_indicator_const _ (Set.to_countable _).measurableSet,smul_eq_mul]
  exact add_le_add hi ((mul_le_mul_of_nonneg_right he (div_nonneg hB b.t_pos.le)).trans
    (b.rare_cap hA hB hc))

end Whittle
