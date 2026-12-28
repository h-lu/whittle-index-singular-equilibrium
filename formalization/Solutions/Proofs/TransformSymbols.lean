/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TransformDensity

/-! # Real combinations of Gaussian Fourier multipliers -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
open scoped FourierTransform
namespace Support.Lattice
variable {d k : ℕ} {C : Cut d} {D : Arm d} {R : Roots d k} {φ : V k → ℝ}

def Rep (N F : V k → ℂ) (g : V k → ℝ) : Prop :=
  Integrable (fun s => N s * F s) ∧ ∀ z, 𝓕 (fun s => N s * F s) z = (g z : ℂ)

namespace Rep
variable {N F G : V k → ℂ} {g h : V k → ℝ}

theorem congr (hf : Rep N F g) {G : V k → ℂ} {h : V k → ℝ}
    (he : ∀ s, F s = G s) (hg : ∀ z, g z = h z) : Rep N G h := by
  rwa [← funext he,← funext hg]

theorem one (hR : R.Valid C D) (hS : D.Standard) (hh : C.Singular D)
    (hφ : R.density C D φ) : Rep (R.normalCF C D) (fun _ => 1) φ := by
  simp only [Rep,mul_one,hR.fourier hS hh hφ]
  exact ⟨hR.normal_int hS hh,fun _ => rfl⟩

theorem add (hf : Rep N F g) (hg : Rep N G h) :
    Rep N (fun s => F s + G s) (fun z => g z + h z) := by
  simp only [Rep,mul_add]
  refine ⟨hf.1.add hg.1,fun z => ?_⟩
  rw [Complex.ofReal_add,← hf.2,← hg.2,transform,transform,transform]
  simp only [mul_add]
  exact integral_add (weighted_int hf.1 z) (weighted_int hg.1 z)

theorem mul (hf : Rep N F g) (a : ℝ) :
    Rep N (fun s => (a:ℂ) * F s) (fun z => a * g z) := by
  simp only [Rep,mul_left_comm (N _) (a:ℂ)]
  refine ⟨hf.1.const_mul _,fun z => ?_⟩
  rw [Complex.ofReal_mul,← hf.2,transform,transform,← integral_const_mul]
  simp only [mul_left_comm (harmonic _ _) (a:ℂ)]

theorem sub (hf : Rep N F g) (hg : Rep N G h) :
    Rep N (fun s => F s - G s) (fun z => g z - h z) := by
  simpa [sub_eq_add_neg] using hf.add (hg.mul (-1))

theorem div (hf : Rep N F g) (a : ℝ) :
    Rep N (fun s => F s / (a:ℂ)) (fun z => g z / a) := by
  simpa only [div_eq_inv_mul,Complex.ofReal_inv] using hf.mul a⁻¹

theorem sum {ι : Type*} [Fintype ι] {A : ι → V k → ℂ} {B : ι → V k → ℝ}
    (hf : ∀ i, Rep N (A i) (B i)) :
    Rep N (fun s => ∑ i, A i s) (fun z => ∑ i, B i z) := by
  simp only [Rep,mul_sum,Complex.ofReal_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => (hf i).1),fun z => ?_⟩
  simp only [transform,mul_sum]
  rw [integral_finsetSum _ (fun i _ => weighted_int (hf i).1 z)]
  exact sum_congr rfl fun i _ => (transform _ z).symm.trans ((hf i).2 z)

end Rep
end Support.Lattice
end Whittle
