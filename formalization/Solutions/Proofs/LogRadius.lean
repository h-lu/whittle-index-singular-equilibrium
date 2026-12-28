/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PrioritySecond

/-! # Logarithmic truncation and a uniform positive power saving -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp log exp_pos exp_le_exp)
variable {t r A B a c s y z v δ : ℝ}

namespace Transfer

def rate (δ t : ℝ) := t*t^δ

theorem rate_pos (δ : ℝ) (ht : 0 < t) : 0 < rate δ t := by unfold rate; positivity

theorem rate_mono {δ' : ℝ} (ht : 0 < t) (hu : t ≤ 1) (h : δ' ≤ δ) :
    rate δ t ≤ rate δ' t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht hu h) ht.le

theorem sq_le_rate (ht : 0 < t) (hu : t ≤ 1) (h : δ ≤ 1) : t^2 ≤ rate δ t := by
  simpa only [rate,Real.rpow_one,sq] using rate_mono ht hu h

theorem rate_eq (δ : ℝ) (ht : 0 < t) : t*rate δ t = t^(natReal 2+δ) := by
  rw [Real.rpow_add ht,rate,natReal]
  norm_num [Real.rpow_two,sq,mul_assoc]

theorem radius (hA : 0 < A) (hc : 0 < c) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ r : ℝ, 0 ≤ r ∧
      radiusError A c t r ≤ 2*A*rate δ t ∧ exp (-(a/8)*r^2) ≤ t^δ := by
  let δ := min (1/2) (min (c/(2*A)) ((a/8)/(2*A)))
  have hδ : δ ≤ 1/2 := min_le_left _ _
  refine ⟨δ,by unfold δ; positivity,by linarith,?_⟩
  intro t ht hu
  let r := Real.sqrt (-log t/(2*A))
  have hl := Real.log_nonpos ht.le hu
  have hr : r^2 = -log t/(2*A) :=
    Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hl) (by positivity))
  have he (u : ℝ) (h : δ ≤ u/(2*A)) : exp (-u*r^2) ≤ t^δ := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge ht hu h)
    rw [Real.rpow_def_of_pos ht,hr]
    exact le_of_eq (congrArg exp (by ring))
  have hp : t*exp (A*r^2) ≤ t^δ := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge ht hu hδ)
    rw [Real.rpow_def_of_pos ht,← Real.exp_log ht,← Real.exp_add,hr,Real.log_exp]
    exact le_of_eq (congrArg exp (by field_simp; ring))
  refine ⟨r,Real.sqrt_nonneg _,?_,he _ ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hq := he c ((min_le_right _ _).trans (min_le_left _ _))
  rw [radiusError_eq,rate]
  linarith only [mul_le_mul_of_nonneg_left hp (mul_pos hA ht).le,
    mul_le_mul_of_nonneg_left hq (mul_pos hA ht).le]

theorem cut_tail (ha : 0 < a) (hr : 0 ≤ r) (hs : r ≤ s) (hy : s ≤ 2*y) :
    s ≤ 2*(1+1/(a/2))*exp (-(a/8)*r^2)*exp (a*y^2) := by
  refine hy.trans ((mul_le_mul_of_nonneg_left (Concentration.scalar_first (half_pos ha) y)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [← mul_assoc,mul_assoc _ (exp _),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (hs.trans hy) 2) ha.le]

end Transfer
end Whittle
