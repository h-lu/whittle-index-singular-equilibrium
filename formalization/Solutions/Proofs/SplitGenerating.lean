/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Causal

/-! # Conditional binomial splitting by bivariate generating functions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Arm
variable {d : ℕ} {b : Budget} {D : Arm d} {i j : State d} {p : ℝ}

section
variable {R : Type*} [CommRing R] (φ : ℝ →+* R)

theorem weights_product (D : Arm d) (x : Pop d b) (a : Move b) (f : State d → R) :
    ∑ y, φ (D.step x a y) * ∏ l, f (y l) =
      ∏ l, ∑ k, φ (D.P (act a l) (x l) k) * f k := by
  rw [Fintype.prod_sum (κ := fun _ : Fin b.N => State d)
    (fun l k => φ (D.P (act a l) (x l) k) * f k)]
  simp only [step,map_prod,prod_mul_distrib]

theorem counts_prod (y : Pop d b) (i : State d) (t u : R) :
    ∏ l, (if y l = i then t else u) = t^(counts y i) * u^(b.N-counts y i) := by
  have h := card_filter_add_card_filter_not (s := univ) (fun l => y l = i)
  rw [card_univ,Fintype.card_fin] at h
  rw [prod_ite,prod_const,prod_const,counts,Nat.sub_eq_of_eq_add (h.symm.trans (Nat.add_comm _ _))]

theorem split_row (hD : D.Stochastic) (hne : i ≠ j)
    (hp : ∀ a k, D.P a k j = p * (1-D.P a k i)) (a : Bool) (k : State d) (t u : R) :
    ∑ r, φ (D.P a k r) * ((if r = j then u else 1) * (if r = i then t else 1)) =
      ∑ r, φ (D.P a k r) * (if r = i then t else φ p * u + (1 - φ p)) := by
  have ht : ∑ r, φ (D.P a k r) = 1 := by rw [← map_sum,hD.total,map_one]
  have hl (r : State d) : (if r = j then u else 1) * (if r = i then t else 1) =
      1 + (if r = j then u-1 else 0) + (if r = i then t-1 else 0) := by
    by_cases hi : r = i
    · simp [hi,hne]
    by_cases hj : r = j <;> simp [hi,hj,Ne.symm hne]
  have hr (r : State d) : (if r = i then t else φ p * u + (1 - φ p)) =
      φ p * u + (1 - φ p) + if r = i then t - (φ p * u + (1 - φ p)) else 0 := by
    split <;> ring
  simp_rw [hl,hr]
  simp only [mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,sum_ite_eq',mem_univ,
    ite_true,← sum_mul,ht,hp,map_mul,map_sub,map_one]
  ring

theorem split_gen (hD : D.Stochastic) (hne : i ≠ j)
    (hp : ∀ a k, D.P a k j = p * (1-D.P a k i)) (x : Pop d b) (a : Move b) (t u : R) :
    ∑ y, φ (D.step x a y) * (u ^ counts y j) * t ^ counts y i =
      ∑ y, φ (D.step x a y) * ((φ p * u + (1 - φ p)) ^ (b.N - counts y i)) *
        t ^ counts y i := by
  let f := fun r : State d => (if r = j then u else 1) * (if r = i then t else 1)
  let g := fun r : State d => if r = i then t else φ p * u + (1 - φ p)
  have he : ∑ y, φ (D.step x a y) * ∏ l, f (y l) =
      ∑ y, φ (D.step x a y) * ∏ l, g (y l) := by
    rw [weights_product,weights_product]
    exact prod_congr rfl fun _ _ => split_row φ hD hne hp _ _ t u
  simp only [f,g,prod_mul_distrib,counts_prod,one_pow,mul_one] at he
  simpa only [mul_assoc,mul_comm (t ^ _)] using he

end
end Arm
end Whittle
