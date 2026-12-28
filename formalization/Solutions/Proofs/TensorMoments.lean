/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TaylorScale

/-! # Coordinate contractions of the actual switched-trial law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Lattice Finset
variable {d n : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}

theorem diagonal_coords (n : ℕ) (f : V d → ℝ) (x z : V d) :
    diagonal n f x z =
      ∑ w : Fin n → State d, (∏ j, z (w j)) * iteratedFDeriv ℝ n f x (fun j => e (w j)) := by
  have ht := (iteratedFDeriv ℝ n f x).map_sum (α := fun _ => State d)
    (fun _ i => z i • e i)
  simp only [coord_synthesis] at ht
  refine ht.trans (sum_congr rfl fun w _ => ?_)
  exact (iteratedFDeriv ℝ n f x).map_smul_univ (fun j => z (w j)) (fun j => e (w j))

theorem basis_derivative_le (n : ℕ) (f : V d → ℝ) (x : V d) (w : Fin n → State d) :
    |iteratedFDeriv ℝ n f x (fun j => e (w j))| ≤ ‖iteratedFDeriv ℝ n f x‖ := by
  simpa only [Real.norm_eq_abs,norm_e,prod_const_one,mul_one] using
    (iteratedFDeriv ℝ n f x).le_opNorm (fun j => e (w j))

theorem sum_pairs {α : Type*} [Fintype α] (g : (Fin 2 → α) → ℝ) :
    ∑ w, g w = ∑ i, ∑ j, g ![i,j] := by
  let E : α × α ≃ (Fin 2 → α) :=
    { toFun := fun z => ![z.1,z.2]
      invFun := fun w => (w 0,w 1)
      left_inv := fun _ => rfl
      right_inv := fun w => by funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp E,Fintype.sum_prod_type]
  rfl

theorem cut_cov_sum (C : Cut d) (D : Arm d) (x u : V d) :
    C.dotCov D x u = minus C D x u + plus C D u := by
  simp only [Cut.dotCov,Cut.deltaCov,minus,plus,smul_sub,sub_smul,sum_sub_distrib]
  abel

namespace Trial

theorem change_diagonal (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d)
    (n : ℕ) (f : V d → ℝ) (x : V d) :
    (∫ z, diagonal n f x z ∂partLaw C D b m l true) = ∑ w : Fin n → State d,
      (∫ z, ∏ j, z (w j) ∂partLaw C D b m l true) *
      iteratedFDeriv ℝ n f x (fun j => e (w j)) := by
  simp_rw [diagonal_coords,integral_finsetSum _ (fun _ _ => part_int _),integral_mul_const]

theorem change_cov_term (C : Cut d) (hD : D.Stochastic) (b : Budget) (m l : Counts d)
    (f : V d → ℝ) (x : V d) :
    (∫ z, diagonal 2 f x z ∂partLaw C D b m l true) =
      b.t*contract2 (plus C D (C.U b m l)) f x := by
  have hc := (part_centered C hD b m l true).2.2.2.2
  rw [changed_cov] at hc
  rw [change_diagonal,sum_pairs]
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hc,
    Matrix.smul_apply,smul_eq_mul,contract2,mul_sum,mul_assoc]
  apply sum_congr rfl
  intro i _
  refine sum_congr rfl fun j _ => ?_
  rw [show (fun k => e (![i,j] k)) = ![e i,e j] by funext k; fin_cases k <;> rfl]
  rfl

theorem change_skew (C : Cut d) (hD : D.Stochastic) (b : Budget) (m l : Counts d)
    (f : V d → ℝ) (x : V d) :
    |∫ z, diagonal 3 f x z ∂partLaw C D b m l true| ≤
      (d:ℝ)^3*(d*b.t^2*size (C.X b m) (C.U b m l) * ‖iteratedFDeriv ℝ 3 f x‖) := by
  rw [change_diagonal]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ =>
    d*b.t^2*size (C.X b m) (C.U b m l) * ‖iteratedFDeriv ℝ 3 f x‖) fun w _ => ?_).trans_eq ?_)
  · simp only [abs_mul,Fin.prod_univ_three]
    exact mul_le_mul (changed_third C hD b m l _ _ _) (basis_derivative_le _ _ _ w)
      (abs_nonneg _) (by have := size_pos (C.X b m) (C.U b m l); positivity)
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]

end Trial
end Whittle
