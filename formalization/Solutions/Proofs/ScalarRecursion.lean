/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HighKernel

/-! # Lipschitz contraction and Gaussian integrability for the scalar recursion -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance
open scoped NNReal

theorem d_pos : 0 < d1 := by norm_num [d1]
theorem d_lt : d1 < 1 := by norm_num [d1]
theorem lip_pos : 0 < lip := by norm_num [lip,d1]

structure LineLip (f : ℝ → ℝ) (L : ℝ) : Prop where
  nn : 0 ≤ L
  bound : ∀ x y, |f x - f y| ≤ L*|x-y|

theorem move_lip (β : ℝ) : LineLip (move β) d1 := by
  refine ⟨d_pos.le,fun x y => ?_⟩
  rw [move,move,← mul_sub,abs_mul,abs_of_pos d_pos]
  refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ _).trans_eq ?_) d_pos.le
  rw [sub_sub_sub_cancel_left,abs_sub_comm]

theorem excess_lip (β : ℝ) : LineLip (excess β) 1 := by
  refine ⟨zero_le_one,fun x y => ?_⟩
  rw [one_mul]
  exact (abs_max_sub_max_le_abs _ _ _).trans_eq (by rw [sub_sub_sub_cancel_right])

variable {f : ℝ → ℝ} {L M β : ℝ}

namespace LineLip
variable (h : LineLip f L)
include h

theorem continuous : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L,h.nn⟩) fun x y =>
    by rw [Real.dist_eq,Real.dist_eq]; exact h.bound x y).continuous

theorem linear (x : ℝ) : |f x| ≤ |f 0| + L*|x| := by
  have he := h.bound x 0
  rw [sub_zero] at he
  linarith only [(abs_sub_abs_le_abs_sub (f x) (f 0)).trans he]

theorem comp {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → ℝ} (hg : Integrable g μ) : Integrable (fun x => f (g x)) μ := by
  refine ((integrable_const |f 0|).add (hg.abs.const_mul L)).mono'
    (h.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  exact (Real.norm_eq_abs _).trans_le (h.linear _)

theorem shift {μ : Measure ℝ} [IsGaussian μ] (m : ℝ) :
    Integrable (fun x => f (m+x)) μ :=
  h.comp ((integrable_const _).add IsGaussian.integrable_id)

theorem scaled (m : ℝ) : Integrable (fun x => f (m+sigma*x)) normal := by
  have hi : Integrable id normal := IsGaussian.integrable_id (μ := gaussianReal 0 1)
  exact h.comp ((integrable_const _).add (hi.const_mul sigma))

theorem smooth {μ : Measure ℝ} [IsGaussian μ] :
    LineLip (fun m => ∫ x, f (m+x) ∂μ) L := by
  refine ⟨h.nn,fun x y => ?_⟩
  rw [← integral_sub (h.shift x) (h.shift y)]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((h.shift x).sub (h.shift y)).abs
    (integrable_const (L*|x-y|)) (fun z => (h.bound _ _).trans_eq ?_)).trans_eq ?_)
  · rw [add_sub_add_right_eq_sub]
  rw [integral_const,probReal_univ,one_smul]

theorem step (β : ℝ) : LineLip (Q β f) (L*d1) := by
  refine ⟨mul_nonneg h.nn d_pos.le,fun x y => ?_⟩
  rw [Q,Q,← integral_sub (h.scaled _) (h.scaled _)]
  refine abs_integral_le_integral_abs.trans ((integral_mono ((h.scaled _).sub (h.scaled _)).abs
    (integrable_const (L*d1*|x-y|)) (fun z => ?_)).trans_eq ?_)
  · refine (h.bound _ _).trans ?_
    rw [add_sub_add_right_eq_sub,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((move_lip β).bound x y) h.nn
  rw [integral_const,probReal_univ,one_smul]

theorem steps (β : ℝ) (n : ℕ) : LineLip ((Q β)^[n] f) (L*d1^n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ,← mul_assoc]
    exact ih.step β

end LineLip

theorem Q_bound (β : ℝ) (hf : ∀ x, |f x| ≤ M) (n : ℕ) (x : ℝ) :
    |(Q β)^[n] f x| ≤ M := by
  induction n generalizing x with
  | zero => exact hf _
  | succ n ih =>
    rw [Function.iterate_succ_apply',Q,← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun y =>
      (Real.norm_eq_abs _).trans_le (ih _)) |>.trans_eq (by simp)

end Variance
end Whittle
