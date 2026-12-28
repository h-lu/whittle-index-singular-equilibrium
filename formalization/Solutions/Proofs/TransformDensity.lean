/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FrequencyMoments

/-! # Recovering the coordinate density from the normal characteristic function -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Whittle.Fourier
open scoped FourierTransform
namespace Support.Lattice
variable {d k : ℕ} {C : Cut d} {D : Arm d} {R : Roots d k} {φ : V k → ℝ}

theorem transform (f : V k → ℂ) (z : V k) :
    𝓕 f z = ∫ s, harmonic s (-z) * f s := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with s
  rw [harmonic_eq,dot_inner,inner_neg_right,neg_mul,neg_mul,mul_neg,smul_eq_mul]

theorem weighted_int {f : V k → ℂ} (hf : Integrable f) (z : V k) :
    Integrable (fun s => harmonic s (-z) * f s) := by
  refine hf.norm.mono' ((harmonic_cont _).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun s => ?_)
  simp [harmonic_norm]

theorem Roots.density.inverse (hφ : R.density C D φ) :
    𝓕⁻ (Complex.ofRealCLM ∘ φ) = R.normalCF C D := by
  funext s
  rw [Real.fourierInv_eq',normalCF,scaledCF,cf,hφ.2.2.2,
    integral_withDensity_eq_integral_toReal_smul
      (hφ.2.1.continuous.measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae
  filter_upwards with x
  change _ • (φ x:ℂ) = _ • harmonic s x
  rw [harmonic_eq,dot_comm,dot_inner,ENNReal.toReal_ofReal (hφ.1 x).le,Complex.real_smul,
    smul_eq_mul,mul_comm]

theorem Roots.Valid.fourier (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D)
    (hφ : R.density C D φ) : 𝓕 (R.normalCF C D) = Complex.ofRealCLM ∘ φ := by
  have hi := (hR.normal_int hS h).comp_neg
  rw [← hφ.inverse] at hi ⊢
  simp_rw [Real.fourierInv_eq_fourier_neg,neg_neg] at hi
  exact (Complex.ofRealCLM.continuous.comp hφ.2.1.continuous).fourier_fourierInv_eq
    hφ.2.2.1.ofReal hi

end Support.Lattice
end Whittle
