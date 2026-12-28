/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PrefixMatrix

/-! # The charged Poisson equation and the affine advantage with a common bias -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Arm
variable {d : ℕ} {D : Arm d} {f : Rule d} {Z : Mat d}

theorem fundamental_eq (hD : D.Stochastic) (hZ : D.fundamental f * Z = 1)
    (x : V d) (i : State d) :
    dot (linear Z.transpose (vec fun _ => 1)) x + linear Z x i =
      x i + dot (D.row i (f i)) (linear Z x) := by
  have he : (D.fundamental f).mulVec (linear Z x).ofLp = x.ofLp := by
    have hz := linear_mul (D.fundamental f) Z x
    rw [hZ,linear_identity] at hz
    exact congrArg (fun y : V d => y.ofLp) hz.symm
  have hh := congrFun he i
  rw [fundamental_apply hD] at hh
  rw [linear_transpose_dot]
  change (∑ j, (1 : ℝ)*linear Z x j) + linear Z x i =
    x i + (single hD f).T (linear Z x).ofLp i
  simp only [one_mul]
  linarith only [hh]

theorem affine_advantage (D : Arm d) (ν : ℝ) (h g : V d) (i : State d) :
    D.charged ν (h - ν • g) i true - D.charged ν (h - ν • g) i false =
      (D.r true i - D.r false i + dot (D.row i true - D.row i false) h) -
      ν * (1 + dot (D.row i true - D.row i false) g) := by
  have ha (x y z : V d) : dot (x-y) z = dot x z - dot y z := by
    simp only [dot_inner,inner_sub_left]
  simp only [charged,bit,ite_true,Bool.false_eq_true,ite_false,dot_sub,dot_smul,ha]
  ring

end Arm

theorem Proofs.prefix : PrefixGoal := by
  intro d D hD hR k _ f H r P L
  obtain ⟨Z,hZ,hZ'⟩ := Arm.fundamental_pair hD hR f
  have hp := Arm.fundamental_law hD hR hZ
  exact ⟨Z,hZ,hZ',hp.1,hp.2,fun ν i => ⟨Arm.fundamental_eq hD hZ (r-ν • H) i,by
    rw [map_sub,map_smul]
    exact D.affine_advantage ν _ _ i⟩⟩

end Whittle
