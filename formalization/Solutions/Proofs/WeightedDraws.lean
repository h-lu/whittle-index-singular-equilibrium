/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OptimalTails
public import Whittle.Support.Lattice

/-! # Square exponential concentration of arbitrary weighted categorical sums -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Concentration
open Real (exp exp_pos exp_le_exp)
namespace Draw
variable {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {p : I → V d} {a : I → ℝ}

theorem coord_mgf (hp : ∀ i, simplex (p i)) (ha : ∑ i, (a i)^2 ≤ 1)
    (k : State d) (u : ℝ) :
    ∑ y, joint (table p) y * exp (u * centered p a y k) ≤ exp (u^2/2) := by
  have hb (i : I) (j : State d) : |(e j-p i) k| ≤ 1 := by
    rw [PiLp.sub_apply,abs_le]
    have h1 := (hp i).coord_le k
    have h2 := (hp i).1 k
    have h3 := (e_simplex j).coord_le k
    have h4 := (e_simplex j).1 k
    constructor <;> linarith
  let g := fun i j => table p i j * exp (u * coord p a k i j)
  have ht (i) : ∑ j, g i j ≤ exp ((u*a i)^2/2) := by
    simpa only [g,coord,table,mul_assoc] using
      bounded_mgf (hp i).1 (show ∑ j, p i j = 1 from (hp i).2)
        (hb i) ((hp i).cat_zero k) (u*a i)
  simp only [centered_coord,mul_sum,Real.exp_sum,joint,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : I => State d) g]
  refine (prod_le_prod₀ (fun i _ => sum_nonneg fun j _ =>
    mul_nonneg ((hp i).1 j) (exp_pos _).le) (fun i _ => ht i)).trans ?_
  rw [← Real.exp_sum,exp_le_exp,← sum_div]
  simp only [mul_pow,← mul_sum]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg u) ha) (by norm_num)

omit [Fintype I] [DecidableEq I] in
theorem vector_exp (hd : 0 < d) (z : V d) :
    exp (rate d * ‖z‖^2) ≤ ∑ k, exp ((z k)^2/4) := by
  obtain ⟨k,hk,hmax⟩ := exists_max_image univ (fun k => (z k)^2) ⟨⟨0,hd⟩,mem_univ _⟩
  refine le_trans ?_ (single_le_sum (f := fun k => exp ((z k)^2/4)) (fun k _ => (exp_pos _).le) hk)
  rw [exp_le_exp]
  have hz : ‖z‖^2 ≤ d * (z k)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [State] using univ.sum_le_card_nsmul (fun j => (z j)^2) ((z k)^2) hmax
  exact (mul_le_mul_of_nonneg_left hz (rate_pos hd).le).trans_eq (by unfold rate; field_simp)

theorem weighted_tail (hd : 0 < d) (hp : ∀ i, simplex (p i)) (ha : ∑ i, (a i)^2 ≤ 1) :
    SquareTail (atoms (joint (table p)) (centered p a)) (rate d) (bound d) := by
  have hw := (table_rows hp).pos
  refine ⟨atoms.integrable _ _ _,?_⟩
  change (∫ z, sqWeight (rate d) z ∂atoms (joint (table p)) (centered p a)) ≤ _
  rw [atoms.integral hw]
  simp only [smul_eq_mul,sqWeight]
  refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (vector_exp hd (centered p a y)) (hw y)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact (sum_le_sum (fun k _ => square_mgf hw (coord_mgf hp ha k))).trans_eq
    (by simp [State,bound])

end Draw
end Whittle
