/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.BiasDerivatives

/-! # The covariance and third-moment contractions as continuous linear maps -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support

abbrev Jet (d n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => V d) ℝ
abbrev CovFamily (d : ℕ) := State d → Mat d
abbrev ThirdTensor (d : ℕ) := State d → State d → State d → ℝ
variable {d : ℕ}

def secondForm (S : CovFamily d) : Jet d 2 →L[ℝ] V d →L[ℝ] ℝ :=
  (natReal 2)⁻¹ • ∑ i, ∑ j,
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => V d) ℝ ![e i,e j]).smulRight
      (∑ k, S k i j • EuclideanSpace.proj (𝕜 := ℝ) k)

def thirdForm (T : ThirdTensor d) : Jet d 3 →L[ℝ] ℝ :=
  (natReal 6)⁻¹ • ∑ i, ∑ j, ∑ k, T i j k •
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 => V d) ℝ ![e i,e j,e k]

theorem secondForm_apply (S : CovFamily d) (g : V d → ℝ) (x v : V d) :
    secondForm S (iteratedFDeriv ℝ 2 g x) v =
      contract2 (∑ k, v k • S k) g x / natReal 2 := by
  simp only [secondForm,smul_apply,sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousMultilinearMap.apply_apply,smul_eq_mul,
    contract2,Matrix.sum_apply,Matrix.smul_apply,div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  simp only [mul_comm (v _)]
  rfl

theorem thirdForm_apply (T : ThirdTensor d) (g : V d → ℝ) (x : V d) :
    thirdForm T (iteratedFDeriv ℝ 3 g x) = contract3 T g x / natReal 6 := by
  simp only [thirdForm,smul_apply,sum_apply,
    ContinuousMultilinearMap.apply_apply,smul_eq_mul,contract3,div_eq_inv_mul]

theorem contract2_add (A B : Mat d) (g : V d → ℝ) (x : V d) :
    contract2 (A+B) g x = contract2 A g x + contract2 B g x := by
  simp only [contract2,Matrix.add_apply,add_mul,sum_add_distrib]

namespace Cut
variable (C : Cut d) (D : Arm d)

theorem correction_forms (g : V d → ℝ) (x u : V d) :
    let G := C.projectedSmooth D g
    let m := C.drift D x u
    C.correction D g x u =
      secondForm (C.baseCov D) (iteratedFDeriv ℝ 2 G m) x +
      secondForm (C.deltaCov D) (iteratedFDeriv ℝ 2 G m) u +
      thirdForm (C.third D) (iteratedFDeriv ℝ 3 G m) := by
  simp only [correction,dotCov,contract2_add,add_div,secondForm_apply,thirdForm_apply]

end Cut

theorem Support.BranchData.correction_eq {C : Cut d} {D : Arm d} {ν β : ℝ} {i : Branch}
    {x u : V d} (H : BranchData C D ν i) (hx : x ∈ tangent d)
    (hu : u ∈ C.face D ν β i (C.proj D x)) :
    C.correction D (C.bias D ν β i) x u = C.stateRow D ν β i (C.proj D x) x +
      C.actionRow D ν β i (C.proj D x) u + C.skewTerm D ν β i (C.proj D x) := by
  rw [C.correction_forms]
  rw [H.bias_project β 2,H.bias_project β 3,← H.mean_face hx hu,
    secondForm_apply,secondForm_apply,thirdForm_apply]
  rfl

end Whittle
