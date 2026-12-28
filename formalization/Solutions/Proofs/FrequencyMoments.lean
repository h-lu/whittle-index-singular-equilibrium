/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FrequencyApprox
public import Solutions.Proofs.ProfileMoments
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! # Polynomially weighted frequency integrals -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos)
namespace Support.Lattice
variable {d k : ℕ} {C : Cut d} {D : Arm d} {R : Roots d k} {c : ℝ}

theorem int_gauss (hc : 0 < c) (k : ℕ) :
    Integrable (fun s : V k => exp (-c*‖s‖^2)) := by
  have hi := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (c:ℂ)) hc 0 (0 : V k)).norm
  simpa [Complex.norm_exp,← Complex.ofReal_pow] using hi

theorem int_gauss_pow (hc : 0 < c) (k n : ℕ) :
    Integrable (fun s : V k => (1+‖s‖)^n*exp (-c*‖s‖^2)) := by
  refine ((int_gauss (half_pos hc) k).const_mul (exp ((n:ℝ)^2/(c/2)))).mono_nonneg
    (by fun_prop) (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun s => ?_)
  refine (mul_le_mul_of_nonneg_right (pow_sq_weight (half_pos hc) n s)
    (exp_pos _).le).trans_eq ?_
  rw [sqWeight,mul_assoc,← Real.exp_add]
  ring_nf

theorem cont_scaled (μ : Measure (V k)) [IsFiniteMeasure μ] : Continuous (scaledCF μ) :=
  continuous_charFun.comp (show Continuous (fun s : V k => (2*Real.pi) • s) by fun_prop)

theorem Roots.Valid.normal_moments (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D)
    (n : ℕ) : Integrable (fun s => ‖s‖^n*‖R.normalCF C D s‖) := by
  obtain ⟨c,_,hc,_,hg,_⟩ := hR.decay hS h
  have hi : Continuous (R.normalCF C D) := cont_scaled _
  exact (int_gauss_pow hc k n).mono_nonneg (by fun_prop)
    (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun s =>
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _)
        (hg s) (norm_nonneg _) (by positivity))

theorem Roots.Valid.normal_int (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D) :
    Integrable (R.normalCF C D) := by
  rw [← integrable_norm_iff (show Continuous (R.normalCF C D) from cont_scaled _).aestronglyMeasurable]
  simpa using hR.normal_moments hS h 0

end Support.Lattice
end Whittle
