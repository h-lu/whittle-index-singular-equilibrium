/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ChangedMoments

/-! # Signed third moments of a product law contain only same-trial terms -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Draw
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] {p : I → J → ℝ}

theorem cross3 {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (f g h : J → ℝ)
    (hz : ∑ l, p i l * f l = 0) :
    ∑ y : I → J, joint p y * (f (y i) * g (y j) * h (y k)) = 0 := by
  let w := fun m l => p m l * ((if m = i then f l else 1) *
    (if m = j then g l else 1) * (if m = k then h l else 1))
  have hw (y : I → J) :
      ∏ m, w m (y m) = joint p y * (f (y i) * g (y j) * h (y k)) := by
    simp only [w,joint,prod_mul_distrib,Fintype.prod_ite_eq' i (fun l => f (y l)),
      Fintype.prod_ite_eq' j (fun l => g (y l)),Fintype.prod_ite_eq' k (fun l => h (y l))]
  simp_rw [← hw,← Fintype.prod_sum w]
  exact prod_eq_zero (mem_univ i) (by simp [w,hij,hik,hz])

theorem Rows.center_cube (hp : Rows p) (f g h : I → J → ℝ)
    (hf : ∀ i, ∑ j, p i j * f i j = 0) (hg : ∀ i, ∑ j, p i j * g i j = 0)
    (hh : ∀ i, ∑ j, p i j * h i j = 0) :
    (∑ y, joint p y * ((∑ i, f i (y i)) * (∑ j, g j (y j)) * ∑ k, h k (y k))) =
      ∑ i, ∑ j, p i j * (f i j * g i j * h i j) := by
  have ex (a b c : I → ℝ) :
      (∑ i, a i) * (∑ j, b j) * (∑ k, c k) = ∑ i, ∑ j, ∑ k, a i * b j * c k := by
    rw [sum_mul_sum]
    simp_rw [sum_mul,mul_sum]
  simp_rw [ex,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · rw [sum_comm,sum_eq_single_of_mem i hi]
    · exact product_marginal p hp.total i (fun j => f i j * g i j * h i j)
    intro k _ hk
    simp_rw [mul_comm (f i _ * g i _) (h k _)]
    exact cross hk _ (fun j => f i j * g i j) (hh k)
  intro j _ hj
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  by_cases hik : i = k
  · subst k
    simp_rw [mul_comm (f i _) (g j _),mul_assoc (g j _)]
    exact cross hj _ (fun l => f i l * h i l) (hg j)
  exact cross3 hj.symm hik _ _ _ (hf i)

variable {d : ℕ} {q : I → V d}

theorem cubic_bound (hp : ∀ i, simplex (q i)) (a : I → ℝ) (i j k : State d) :
    |∫ z, z i * z j * z k ∂atoms (joint (table q)) (centered q a)| ≤
      ∑ l, |a l|^3 := by
  have hc (l : I) (r t : State d) : |coord q a t l r| ≤ |a l| := by
    rw [coord,abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    rw [PiLp.sub_apply,abs_le]
    have h1 := (hp l).coord_le t
    have h2 := (hp l).1 t
    have h3 := (e_simplex r).coord_le t
    have h4 := (e_simplex r).1 t
    constructor <;> linarith
  have ht := table_rows hp
  rw [atoms.integral ht.pos]
  simp only [smul_eq_mul,centered_coord]
  rw [ht.center_cube _ _ _ (coord_zero hp a i) (coord_zero hp a j) (coord_zero hp a k)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun r => table q l r * |a l|^3) fun r _ => ?_).trans_eq ?_)
  · simp only [abs_mul,abs_of_nonneg (ht.nonneg _ _),pow_succ,pow_zero,one_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul (hc _ _ _) (hc _ _ _) (abs_nonneg _) (abs_nonneg _))
        (hc _ _ _) (abs_nonneg _) (by positivity)) (ht.nonneg _ _)
  rw [← sum_mul,ht.total,one_mul]

end Draw

open Trial
variable {d : ℕ}

theorem Trial.changed_third {D : Arm d} (C : Cut d) (hD : D.Stochastic) (b : Budget)
    (m l : Counts d) (i j k : State d) :
    |∫ z, z i * z j * z k ∂partLaw C D b m l true| ≤
      d * b.t^2 * size (C.X b m) (C.U b m l) := by
  rw [part_law]
  refine (Draw.cubic_bound (simple hD) (weight C b.t true) _ _ _).trans ?_
  have ha (r : Slot m l) : |weight C b.t true r|^3 = b.t * (weight C b.t true r)^2 := by
    unfold weight
    split_ifs <;> simp [abs_of_pos b.t_pos] <;> ring
  simp_rw [ha,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (changed_energy C b m l) b.t_pos.le).trans_eq (by ring)

end Whittle
