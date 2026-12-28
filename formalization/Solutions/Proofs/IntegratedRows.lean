/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoordinateConvolution

/-! # Contracting the integrated root-coordinate density on positive-probability outputs -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν β B : ℝ} {i : Branch} {a : V d}
    {S : Roots d k} {φ g : V k → ℝ}

def blend (C : Cut d) (D : Arm d) (S : Roots d k) (φ : V k → ℝ)
    (n : ℕ) (w : V d) (z : V k) := ∑ j, w j * rowDeriv S φ n (rowP C D j) z

theorem Test.row_int (hg : Test g B) (hp : Rapid φ) (S : Roots d k) (n : ℕ) (p : V d) :
    Integrable (fun z => rowDeriv S φ n p z * g z) := by
  simp only [rowDeriv,sum_mul,mul_assoc]
  exact integrable_finsetSum _ fun _ _ => (hg.diagonal_int hp _ _).const_mul _

theorem Test.blend_int (hg : Test g B) (hp : Rapid φ) (S : Roots d k) (C : Cut d) (D : Arm d)
    (n : ℕ) (w : V d) : Integrable (fun z => blend C D S φ n w z * g z) := by
  simp only [blend,sum_mul,mul_assoc]
  exact integrable_finsetSum _ fun _ _ => (hg.row_int hp _ _ _).const_mul _

namespace Roots.Valid
variable (hS : S.Valid C D) (H : BranchData C D ν i) (hφ : S.density C D φ)
    (ha : a ∈ tangent d) (hg : Test (shifted S (C.bias D ν β i) a) B)
include hS H hφ ha hg

theorem row_integral (n : ℕ) (j : State d) :
    let p := rowP C D j
    let G := C.projectedSmooth D (C.bias D ν β i)
    (∫ z, rowDeriv S φ n p z * shifted S (C.bias D ν β i) a z) =
      (-1:ℝ)^n * ∑ l, p l * diagonal n G a (e l-p) := by
  let p := rowP C D j
  have hp := hS.rapid H.1 H.2.1 hφ
  simp only [rowDeriv,sum_mul,mul_assoc,mul_sum]
  rw [integral_finsetSum _ (fun l _ => (hg.diagonal_int hp n _).const_mul (p l))]
  apply sum_congr rfl
  intro l _
  rw [integral_const_mul,hS.convolve_deriv H hφ ha hg]
  rcases (H.1.1.2 j (C.high j)).1 l |>.eq_or_lt with he|he
  · have hz : rowP C D j l = 0 := he.symm
    simp only [p,hz,zero_mul,mul_zero]
  have hv : S.writeMap (S.readMap (e l-p)) = e l-p :=
    (hS.in_range H.1 H.2.1 _).mp (row_support H.1 H.2.1 j l he)
  rw [show S.writeMap (S.readMap (e l-rowP C D j)) = _ from hv]
  ring

theorem blend_integral (n : ℕ) (w : V d) :
    let G := C.projectedSmooth D (C.bias D ν β i)
    (∫ z, blend C D S φ n w z * shifted S (C.bias D ν β i) a z) =
      (-1:ℝ)^n * ∑ j, w j *
        ∑ l, rowP C D j l * diagonal n G a (e l-rowP C D j) := by
  have hp := hS.rapid H.1 H.2.1 hφ
  simp only [blend,sum_mul,mul_assoc,mul_sum]
  rw [integral_finsetSum _ (fun j _ => (hg.row_int hp S n _).const_mul (w j))]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,hS.row_integral H hφ ha hg]
  simp only [mul_sum]
  exact sum_congr rfl fun l _ => by ring

theorem blend2 (x u : V d) :
    (∫ z, blend C D S φ 2 (x-u) z * shifted S (C.bias D ν β i) a z) =
      contract2 (minus C D x u) (C.projectedSmooth D (C.bias D ν β i)) a := by
  rw [hS.blend_integral H hφ ha hg,← mix2_deriv]
  simp only [rowP,cat2_deriv (H.1.1.2 _ _),Cut.baseCov,neg_sq,one_pow,one_mul]

theorem blend3 :
    (∫ z, blend C D S φ 3 C.p z * shifted S (C.bias D ν β i) a z) =
      -contract3 (C.third D) (C.projectedSmooth D (C.bias D ν β i)) a := by
  rw [hS.blend_integral H hφ ha hg,← mix3_deriv]
  simp only [rowP,cat3_deriv,show (-1:ℝ)^3 = -1 by norm_num,neg_one_mul]

end Roots.Valid
end Support.Lattice
end Whittle
