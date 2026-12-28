/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CovarianceAlgebra
public import Solutions.Proofs.RuleGain
public import Whittle.Support.Orders

/-! # A two-sided fundamental inverse for each primitive rule -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Arm
variable {d : ℕ} {D : Arm d} {f : Rule d} {p : V d}

theorem linear_identity (x : V d) : linear (1 : Mat d) x = x := by
  ext i
  simp [linear_apply,Matrix.one_apply]

def fundamental (D : Arm d) (f : Rule d) : Mat d :=
  1 - D.transition f + Matrix.of (fun _ _ => 1)

theorem fundamental_apply (hD : D.Stochastic) (f : Rule d) (x : State d → ℝ) (i : State d) :
    (D.fundamental f).mulVec x i = x i - (single hD f).T x i + ∑ j, x j := by
  rw [fundamental,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
  simp only [Pi.add_apply,Pi.sub_apply]
  congr 1
  simp [Matrix.mulVec,dotProduct]

theorem fundamental_transpose (hs : simplex p) (he : linear (D.transition f).transpose p = p) :
    linear (D.fundamental f).transpose p = vec (fun _ => 1) := by
  ext i
  rw [linear_transpose_apply,fundamental]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.of_apply,mul_add,mul_sub,
    sum_add_distrib,sum_sub_distrib,mul_one,← linear_transpose_apply,he]
  simp [linear_identity,show ∑ j, p j = 1 from hs.2]

theorem fundamental_pair (hD : D.Stochastic) (hR : D.Recurrent) (f : Rule d) :
    ∃ Z, D.fundamental f * Z = 1 ∧ Z * D.fundamental f = 1 := by
  obtain ⟨p,⟨hs,he⟩,_⟩ := rule_law hD hR f
  have hi := fundamental_transpose hs he
  let s : State d := ⟨0,hD.1⟩
  have hz (x : State d → ℝ) (hx : (D.fundamental f).mulVec x = 0) : x = 0 := by
    have hm := linear_transpose_dot (D.fundamental f) p (vec x)
    rw [hi,show linear (D.fundamental f) (vec x) = 0 from congrArg vec hx] at hm
    have ht : ∑ i, x i = 0 := by simpa [dot] using hm
    have hc : (single hD f).T x = x := by
      funext i
      have ha := congrFun hx i
      rw [fundamental_apply hD,ht,add_zero] at ha
      exact (sub_eq_zero.mp ha).symm
    have ha := (hR.positive hD f).constant hc s
    rw [ha,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    rw [ha,(mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr hD.1.ne')]
    rfl
  have hu : IsUnit (D.fundamental f) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y h
    apply sub_eq_zero.mp
    exact hz (x-y) (by rw [Matrix.mulVec_sub,h,sub_self])
  obtain ⟨Z,hZ⟩ := isUnit_iff_exists_inv.mp hu
  exact ⟨Z,hZ,mul_eq_one_comm.mp hZ⟩

theorem fundamental_law (hD : D.Stochastic) (hR : D.Recurrent) {Z : Mat d}
    (hZ : D.fundamental f * Z = 1) :
    let q := linear Z.transpose (vec fun _ => 1)
    simplex q ∧ linear (D.transition f).transpose q = q := by
  obtain ⟨p,⟨hs,he⟩,_⟩ := rule_law hD hR f
  dsimp only
  rw [← fundamental_transpose hs he,← linear_mul,← Matrix.transpose_mul,hZ]
  rwa [Matrix.transpose_one,linear_identity,and_iff_right hs]

end Arm
end Whittle
