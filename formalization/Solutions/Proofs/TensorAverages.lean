/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TensorMoments

/-! # Diagonal moments of categorical outputs and their derivative contractions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice
variable {d : ℕ} {p : V d}

theorem sum_triples {α : Type*} [Fintype α] (g : (Fin 3 → α) → ℝ) :
    ∑ w, g w = ∑ i, ∑ j, ∑ k, g ![i,j,k] := by
  let E : α × α × α ≃ (Fin 3 → α) :=
    { toFun := fun z => ![z.1,z.2.1,z.2.2]
      invFun := fun w => (w 0,w 1,w 2)
      left_inv := fun _ => rfl
      right_inv := fun w => by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp E]
  simp only [Fintype.sum_prod_type]
  rfl

theorem cat2_deriv (hp : simplex p) (g : V d → ℝ) (x : V d) :
    ∑ i, p i * diagonal 2 g x (e i-p) = contract2 (catCov p) g x := by
  simp_rw [diagonal_coords,mul_sum]
  rw [sum_comm,sum_pairs,contract2]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← hp.cat_second,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_assoc]
  rw [show (fun k => e (![i,j] k)) = ![e i,e j] by funext k; fin_cases k <;> rfl]

theorem cat3_deriv (p : V d) (g : V d → ℝ) (x : V d) :
    ∑ i, p i * diagonal 3 g x (e i-p) = contract3 (catThird p) g x := by
  simp_rw [diagonal_coords,mul_sum]
  rw [sum_comm,sum_triples,contract3]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [catThird,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  simp only [Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    PiLp.sub_apply,mul_assoc]
  rw [show (fun t => e (![i,j,k] t)) = ![e i,e j,e k] by funext t; fin_cases t <;> rfl]
  rfl

theorem mix2_deriv (C : Cut d) (D : Arm d) (x u : V d) (g : V d → ℝ) (y : V d) :
    ∑ l, (x-u) l * contract2 (C.baseCov D l) g y = contract2 (minus C D x u) g y := by
  simp only [contract2,minus,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    PiLp.sub_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem mix3_deriv (C : Cut d) (D : Arm d) (g : V d → ℝ) (y : V d) :
    ∑ l, C.p l * contract3 (catThird (D.row l (C.high l))) g y =
      contract3 (C.third D) g y := by
  simp only [contract3,Cut.third,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

end Support.Lattice
end Whittle
