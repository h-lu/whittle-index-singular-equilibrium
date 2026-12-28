/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ProductConcentration

/-! # Variance of partial sums for independent categorical rows -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Draw
variable {I J : Type*} [Fintype I] [Fintype J]
def joint (p : I → J → ℝ) (y : I → J) := ∏ i, p i (y i)

structure Rows (p : I → J → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ p i j
  total : ∀ i, ∑ j, p i j = 1

variable {p : I → J → ℝ}

theorem Rows.pos (hp : Rows p) (y : I → J) : 0 ≤ joint p y :=
  prod_nonneg fun _ _ => hp.nonneg _ _

variable [DecidableEq I]

theorem Rows.sum (hp : Rows p) : ∑ y, joint p y = 1 := by
  unfold joint
  rw [← Fintype.prod_sum p]
  simp [hp.total]

theorem cross {i k : I} (hne : i ≠ k) (f g : J → ℝ) (hz : ∑ j, p i j * f j = 0) :
    ∑ y : I → J, joint p y * (f (y i) * g (y k)) = 0 := by
  classical
  let w := fun l j => p l j * ((if l = i then f j else 1) * if l = k then g j else 1)
  have hw (y : I → J) : ∏ l, w l (y l) = joint p y * (f (y i) * g (y k)) := by
    simp only [w,joint,prod_mul_distrib,Fintype.prod_ite_eq' i (fun l => f (y l)),
      Fintype.prod_ite_eq' k (fun l => g (y l))]
  simp_rw [← hw, ← Fintype.prod_sum w]
  exact prod_eq_zero (mem_univ i) (by simp [w,hne,hz])

theorem Rows.variance (hp : Rows p) (s : Finset I) (f : I → J → ℝ)
    (hz : ∀ i, ∑ j, p i j * f i j = 0) :
    ∑ y : I → J, joint p y * (∑ i ∈ s, f i (y i))^2 =
      ∑ i ∈ s, ∑ j, p i j * (f i j)^2 := by
  classical
  simp only [sq,sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · exact product_marginal p hp.total i (fun j => f i j * f i j)
  · intro k _ hk
    exact cross (Ne.symm hk) _ _ (hz i)

theorem Rows.partial (hp : Rows p) (s : Finset I) (f : I → J → ℝ)
    (hz : ∀ i, ∑ j, p i j * f i j = 0) {B : ℝ} (hb : ∀ i j, |f i j| ≤ B) :
    ∑ y : I → J, joint p y * (∑ i ∈ s, f i (y i))^2 ≤ s.card * B^2 := by
  rw [hp.variance s f hz]
  refine (sum_le_sum (g := fun _ => B^2) (fun i _ => ?_)).trans_eq (by simp)
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (sq_le_sq' (abs_le.mp (hb i j)).1 (abs_le.mp (hb i j)).2) (hp.nonneg i j)).trans_eq
      (by rw [← sum_mul,hp.total,one_mul])

variable {b : Budget}

theorem Rows.scaled (p : Fin b.N → J → ℝ) (hp : Rows p) (s : Finset (Fin b.N))
    (f : Fin b.N → J → ℝ) (hz : ∀ i, ∑ j, p i j * f i j = 0)
    {B : ℝ} (hb : ∀ i j, |f i j| ≤ B) :
    ∑ y : Fin b.N → J, joint p y * (b.t * ∑ i ∈ s, f i (y i))^2 ≤
      s.card * B^2 / b.N := by
  simp only [mul_pow,mul_left_comm (joint _ _) (b.t^2),← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hp.partial s f hz hb) (sq_nonneg b.t)).trans_eq ?_
  rw [Budget.t,inv_pow,Real.sq_sqrt b.N_real.le,div_eq_inv_mul]

end Draw
end Whittle
