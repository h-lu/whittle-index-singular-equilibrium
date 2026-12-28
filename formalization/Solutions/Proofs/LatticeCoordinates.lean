/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Solutions.Proofs.Gramian
public import Solutions.Proofs.RootNode
public import Solutions.Proofs.GaussianChange

/-! # Coordinates and smooth positive density on the actual threshold range -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos)
open Support.Lattice MatrixOrder
open scoped ContDiff
namespace Support.Lattice.Roots
variable {d k : ℕ} {D : Arm d} {C : Cut d} {R : Roots d k}

theorem density.unique {φ ψ : V k → ℝ} (hp : R.density C D φ) (hq : R.density C D ψ) :
    φ = ψ := by
  have he := hp.2.2.2.symm.trans hq.2.2.2
  have ha := (withDensity_eq_iff_of_sigmaFinite
    hp.2.1.continuous.measurable.ennreal_ofReal.aemeasurable
    hq.2.1.continuous.measurable.ennreal_ofReal.aemeasurable).mp he
  apply (Continuous.ae_eq_iff_eq volume hp.2.1.continuous hq.2.1.continuous).mp
  exact ha.mono fun z hz => (ENNReal.ofReal_eq_ofReal_iff (hp.1 z).le (hq.1 z).le).mp hz

theorem Valid.normal (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D) :
    ∃ (a : ℝ) (T : V k ≃L[ℝ] V k), 0 < a ∧
      R.density C D (fun z => a*exp (-‖T z‖^2/2)) := by
  obtain ⟨a,T,ha,he⟩ := Gaussian.image_density (hR.onto hS h)
  let φ := fun z => a*exp (-‖T z‖^2/2)
  have hp (z) : 0 < φ z := mul_pos ha (exp_pos _)
  have hs : ContDiff ℝ ∞ φ :=
    contDiff_const.mul (((ContDiff.norm_sq ℝ T.contDiff).neg.div_const _).exp)
  have he' : (C.noise D).map R.coordinates =
      volume.withDensity (fun z => ENNReal.ofReal (φ z)) := by
    change (C.noise D).map R.readMap = _
    rw [Cut.noise,gaussian_map,Measure.map_map R.readMap.continuous.measurable
      (linear (CFC.sqrt (C.cov D))).continuous_of_finiteDimensional.measurable]
    exact he
  have := Measure.isFiniteMeasure_map (C.noise D) R.coordinates
  exact ⟨a,T,ha,hp,hs,Gaussian.density_int hs.continuous hp he',he'⟩

theorem Valid.form {φ : V k → ℝ} (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D)
    (hφ : R.density C D φ) :
    ∃ (a : ℝ) (T : V k ≃L[ℝ] V k), 0 < a ∧ φ = fun z => a*exp (-‖T z‖^2/2) := by
  obtain ⟨a,T,ha,he⟩ := hR.normal hS h
  exact ⟨a,T,ha,hφ.unique he⟩

end Support.Lattice.Roots

theorem Proofs.coordinates : CoordinatesGoal := by
  intro d D C hS h
  obtain ⟨k,R,hR⟩ := choose_roots C D
  obtain ⟨_,_,_,hp⟩ := hR.normal hS h
  exact ⟨k,hR.dim_pos hS h,R,hR,hR.left,hR.in_range hS h,⟨_,hp⟩,
    fun b m l _ => hR.support hS h b m l⟩

end Whittle
