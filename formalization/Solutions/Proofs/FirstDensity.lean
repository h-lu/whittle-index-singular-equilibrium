/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TransformJets
public import Solutions.Proofs.TensorAverages

/-! # The negative sign in the skew correction before translation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Whittle.Fourier
namespace Support.Lattice.Roots.Valid
variable {d k : ℕ} {C : Cut d} {D : Arm d} {R : Roots d k} {φ : V k → ℝ}
    (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D) (hφ : R.density C D φ)
include hR hS h hφ

theorem raw2_rep {p : V d} (hp : simplex p) :
    Rep (R.normalCF C D) (fun s => raw 2 p (R.freq s))
      (fun z => contract2 (catCov p) (φ ∘ R.coordinates) (R.lift z)) := by
  refine (Rep.sum fun i => (hR.pull_rep hS h hφ (fun _ : Fin 2 => e i-p)).mul (p i)).congr
    ?_ (fun _ => cat2_deriv hp _ _)
  intro s
  simp only [prod_const,card_univ,Fintype.card_fin,neg_sq,raw]

theorem raw3_rep (p : V d) :
    Rep (R.normalCF C D) (fun s => -raw 3 p (R.freq s))
      (fun z => contract3 (catThird p) (φ ∘ R.coordinates) (R.lift z)) := by
  refine (Rep.sum fun i => (hR.pull_rep hS h hφ (fun _ : Fin 3 => e i-p)).mul (p i)).congr
    ?_ (fun _ => cat3_deriv _ _ _)
  intro s
  simp only [prod_const,card_univ,Fintype.card_fin,raw,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem first_rep (x u : V d) :
    Rep (R.normalCF C D) (fun s => firstLog C D (x-u) (R.freq s))
      (firstDensity C D R φ x u) := by
  have h₂ := (Rep.sum fun i => (hR.raw2_rep hS h hφ (hS.1.2 i (C.high i))).mul ((x-u) i)).div 2
  have h₃ := (Rep.sum fun i => (hR.raw3_rep hS h hφ (D.row i (C.high i))).mul (C.p i)).div 6
  refine (h₂.sub h₃).congr ?_ ?_
  · intro s
    simp only [firstLog,mixRow,cum2,cum3,rowP,mul_neg,sum_neg_distrib,neg_div,sub_neg_eq_add,
      sum_div,Complex.ofReal_ofNat,mul_div_assoc]
  intro z
  rw [firstDensity,← mix2_deriv,← mix3_deriv]
  rfl

end Support.Lattice.Roots.Valid
end Whittle
