/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianRange

/-! # Characteristic functions for sums of independent innovations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Fourier
open Finset
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def phase (t x : V d) : ℂ := Complex.exp (dot t x * Complex.I)

theorem phase_cont (t : V d) : Continuous (phase t) :=
  (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (dot_continuous t)).mul continuous_const))

@[simp] theorem phase_zero (t : V d) : phase t 0 = 1 := by
  simp [phase,dot]

theorem phase_add (t x y : V d) : phase t (x+y) = phase t x * phase t y := by
  simp [phase,dot_add,add_mul,Complex.exp_add]

theorem phase_sub (t x y : V d) : phase t (x-y) = phase t x * phase t (-y) := by
  rw [sub_eq_add_neg,phase_add]

theorem phase_sum {I : Type*} (t : V d) (s : Finset I) (g : I → V d) :
    phase t (∑ i ∈ s, g i) = ∏ i ∈ s, phase t (g i) := by
  simp [phase,dot_sum,sum_mul,Complex.exp_sum]

theorem phase_smul (t x : V d) (a : ℝ) : phase t (a • x) = phase (a • t) x := by
  rw [phase,phase,dot_comm (a • t),dot_smul,dot_smul,dot_comm t]

theorem phase_nsmul (t x : V d) (n : ℕ) : phase t ((n : ℝ) • x) = phase t x ^ n := by
  simp only [phase,dot_smul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul]

theorem phase_int [IsFiniteMeasure μ] {F : Ω → V d} (hF : Measurable F) (t : V d) :
    Integrable (fun ω => phase t (F ω)) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    (((phase_cont t).measurable.comp hF).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  exact (Complex.norm_exp_ofReal_mul_I _).le

theorem cf (ν : Measure (V d)) (t : V d) :
    charFun ν t = ∫ x, phase t x ∂ν := by
  simp only [charFun_apply,phase,dot_comm t,dot_inner]

theorem cf_map {F : Ω → V d} (hF : Measurable F) (t : V d) :
    charFun (μ.map F) t = ∫ ω, phase t (F ω) ∂μ := by
  rw [cf,integral_map hF.aemeasurable (phase_cont t).aestronglyMeasurable]

theorem test_eq [IsFiniteMeasure μ] {F : Ω → V d} (hF : Measurable F)
    {ν : Measure (V d)} [IsFiniteMeasure ν]
    (h : ∀ t, (∫ ω, phase t (F ω) ∂μ) = charFun ν t) :
    μ.map F = ν := by
  apply Measure.ext_of_charFun
  exact funext fun t => (cf_map hF t).trans (h t)

def quad (S : Mat d) (t : V d) := dot t (linear S t)

theorem quad_smul (a : ℝ) (S : Mat d) (t : V d) :
    quad (a • S) t = a * quad S t := by rw [quad,linear_smul,dot_smul,quad]

theorem quad_arg (S : Mat d) (a : ℝ) (t : V d) :
    quad S (a • t) = a^2 * quad S t := by
  rw [quad,map_smul,dot_smul,dot_comm,dot_smul,dot_comm,quad]
  ring

theorem gaussian_cf {S : Mat d} (hs : S.PosSemidef) (t : V d) :
    charFun (multivariateGaussian 0 S) t = Complex.exp (-(quad S t : ℂ)/2) := by
  rw [charFun_multivariateGaussian hs,quad,mat_quad]
  simp [neg_div]

theorem gaussian_test {S : Mat d} (hs : S.PosSemidef) {F : Ω → V d}
    (hm : Measurable F) (he : μ.map F = multivariateGaussian 0 S) (t : V d) (a : ℝ) :
    (∫ ω, phase t (a • F ω) ∂μ) = Complex.exp (-((a : ℂ)^2 * quad S t)/2) := by
  simp_rw [phase_smul]
  rw [← cf_map hm,he,gaussian_cf hs,quad_arg,Complex.ofReal_mul,Complex.ofReal_pow]

theorem normal_test (t v : V d) (a : ℝ) :
    (∫ x, phase t ((a*x) • v) ∂gaussianReal 0 1) =
    Complex.exp (-((a : ℂ)^2 * (dot t v : ℂ)^2)/2) := by
  have hm := charFun_gaussianReal (μ := 0) (v := 1) (a * dot t v)
  rw [charFun_apply_real] at hm
  simp only [phase,dot_smul,Complex.ofReal_mul]
  simp only [Complex.ofReal_mul,Complex.ofReal_zero,NNReal.coe_one,Complex.ofReal_one,
    mul_zero,zero_mul,one_mul,zero_sub,mul_pow] at hm
  rw [neg_div]
  convert hm using 1
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  ring

end Fourier
end Whittle
