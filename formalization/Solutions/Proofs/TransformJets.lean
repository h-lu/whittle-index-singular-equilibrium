/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TransformSymbols
public import Solutions.Proofs.TensorMoments

/-! # Fourier symbols of the multilinear derivatives in root coordinates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Whittle.Fourier
open scoped FourierTransform
namespace Support.Lattice
variable {d k n : ℕ} {C : Cut d} {D : Arm d} {R : Roots d k} {φ : V k → ℝ}

def derivSymbol (w : Fin n → V k) (s : V k) :=
  ∏ i, -argI ((2*Real.pi) • s) (w i)

theorem symbol_eq (N : V k → ℂ) (w : Fin n → V k) (s : V k) :
    N s * derivSymbol w s = VectorFourier.fourierPowSMulRight (innerSL ℝ) N s n w := by
  rw [VectorFourier.fourierPowSMulRight_apply,Complex.real_smul,smul_eq_mul,derivSymbol]
  have he (i) : -argI ((2*Real.pi) • s) (w i) =
      -(2*Real.pi*Complex.I)*(((innerSL ℝ) s (w i)):ℂ) := by
    rw [argI,dot_comm,dot_smul,dot_comm _ s,dot_inner,innerSL_apply_apply]
    push_cast
    ring
  simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Complex.ofReal_prod]
  ring

theorem Roots.Valid.deriv_rep (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D)
    (hφ : R.density C D φ) (w : Fin n → V k) :
    Rep (R.normalCF C D) (derivSymbol w) (fun z => iteratedFDeriv ℝ n φ z w) := by
  have hm := (hR.normal_int hS h).aestronglyMeasurable
  have hi := VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ)
    (hR.normal_moments hS h n) hm
  simp only [Rep,symbol_eq]
  refine ⟨(ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => V k) ℂ w).integrable_comp hi,
    fun z => ?_⟩
  rw [← Real.fourier_continuousMultilinearMap_apply hi,
    ← Real.iteratedFDeriv_fourier (N := ⊤) (fun j _ => hR.normal_moments hS h j) hm le_top,
    hR.fourier hS h hφ,Complex.ofRealCLM.iteratedFDeriv_comp_left hφ.2.1.contDiffAt (by simp)]
  rfl

theorem Roots.Valid.pull_rep (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D)
    (hφ : R.density C D φ) (w : Fin n → V d) :
    Rep (R.normalCF C D) (fun s => ∏ i, -argI (R.freq s) (w i))
      (fun z => iteratedFDeriv ℝ n (φ ∘ R.coordinates) (R.lift z) w) := by
  refine (hR.deriv_rep hS h hφ (fun i => R.coordinates (w i))).congr ?_ ?_
  · intro s
    refine prod_congr rfl fun i _ => ?_
    rw [argI,argI,R.freq_dot,dot_comm,dot_smul,dot_comm _ s]
  intro z
  change _ = iteratedFDeriv ℝ n (φ ∘ R.readMap) (R.lift z) w
  rw [R.readMap.iteratedFDeriv_comp_right hφ.2.1 _ (by simp),
    show R.readMap (R.lift z) = z from hR.left z]
  rfl

end Support.Lattice
end Whittle
