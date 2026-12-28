/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Likelihood
public import Mathlib.Algebra.QuadraticDiscriminant

/-! # Quadratic integral estimates and a uniform Gaussian translation bound -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos)
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {A B : ℝ}

theorem integral_pair_sq (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, (f x)^2 ∂μ) * (∫ x, (g x)^2 ∂μ) := by
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hj := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hk : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hd : discrim (∫ x, (f x)^2 ∂μ) (2 * ∫ x, f x * g x ∂μ) (∫ x, (g x)^2 ∂μ) ≤ 0 := by
    apply discrim_le_zero
    intro r
    have humm : Integrable (fun a => f a ^ 2 * (r * r) + 2 * (f a * g a * r)) μ :=
      (hi.mul_const _).add ((hk.mul_const r).const_mul 2)
    rw [mul_assoc 2,← integral_mul_const,← integral_mul_const,← integral_const_mul,
      ← integral_add (hi.mul_const _) ((hk.mul_const r).const_mul 2),
      ← integral_add humm hj]
    apply integral_nonneg
    intro x
    simp only [Pi.zero_apply]
    nlinarith [sq_nonneg (r*f x + g x)]
  unfold discrim at hd
  linarith

theorem integral_pair_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf' : (∫ x, (f x)^2 ∂μ) ≤ A^2)
    (hg' : (∫ x, (g x)^2 ∂μ) ≤ B^2) :
    |∫ x, f x * g x ∂μ| ≤ A * B := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg hA hB) (by decide : 2 ≠ 0)).mp
  rw [sq_abs,mul_pow]
  exact (integral_pair_sq hf hg).trans (mul_le_mul hf' hg'
    (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))

namespace Gaussian
variable {I : Type*} [Fintype I]

theorem ratio_bound (u : I → ℝ) (hu : ‖u‖ ≤ 1) :
    (∫ x, (ratio u x - 1)^2 ∂γ I) ≤
      (Real.sqrt (exp (Fintype.card I) * Fintype.card I) * ‖u‖)^2 := by
  let q := ∑ i, (u i)^2
  have hq : q ≤ (Fintype.card I : ℝ)*‖u‖^2 := calc
    _ ≤ ∑ _i : I, ‖u‖^2 := Finset.sum_le_sum fun i _ => by
      simpa only [Real.norm_eq_abs,sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u i) 2
    _ = _ := by simp
  have hn := hq.trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg u) hu))
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-q)) (exp_pos q).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  rw [(ratio_variance u).2,mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
  exact (show exp q - 1 ≤ exp q * q from by linarith).trans
    (mul_le_mul (Real.exp_le_exp.mpr hn) hq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (exp_pos _).le)

theorem translate_le (u : I → ℝ) (hu : ‖u‖ ≤ 1) {F : (I → ℝ) → ℝ}
    (hf : MemLp F 2 (γ I)) (hA : 0 ≤ A) (hb : (∫ x, (F x)^2 ∂γ I) ≤ A^2) :
    |(∫ x, F (u+x) ∂γ I) - ∫ x, F x ∂γ I| ≤
      Real.sqrt (exp (Fintype.card I) * Fintype.card I) * ‖u‖ * A := by
  have hr := (memLp_two_iff_integrable_sq
    ((ratio_cont u).sub (continuous_const (y := (1 : ℝ)))).aestronglyMeasurable).mpr
    (ratio_variance u).1
  have hp := integral_pair_le hr hf (by positivity) hA (ratio_bound u hu) hb
  have hm := (memLp_two_iff_integrable_sq (ratio_cont u).aestronglyMeasurable).mpr
    (ratio_sq_int u)
  rw [← ratio_integration,← integral_sub
    (show Integrable (fun x => ratio u x * F x) (γ I) from hm.integrable_mul hf)
    (hf.integrable (by norm_num))]
  simpa only [Pi.sub_apply,sub_mul,one_mul] using hp

end Gaussian
end Whittle
