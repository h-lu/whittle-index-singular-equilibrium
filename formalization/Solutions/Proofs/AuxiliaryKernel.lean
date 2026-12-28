/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinGroups

/-! # Factor the auxiliary kernel at the actual integer quota into three groups of trials -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Polynomial Variance
namespace Support.Coins
open Trials
variable {b : Budget} {n c : ℕ}

theorem types_prod (p q : ℝ) (m k : ℕ) :
    ∏ j ∈ range m, Trials.coin (if j < k then p else q) = types p q m (min k m) := by
  let t := min k m
  have ht : t ≤ m := min_le_right ..
  conv_lhs => rw [← Nat.add_sub_of_le ht,prod_range_add]
  rw [prod_eq_pow_card (b := Trials.coin p) (fun j hj => by
    rw [ite_eq_left (lt_of_lt_of_le (mem_range.mp hj) (min_le_left k m))])]
  rw [prod_eq_pow_card (b := Trials.coin q) (fun j hj => by
    have := mem_range.mp hj
    unfold t at *
    rw [ite_eq_right (by omega)])]
  rw [card_range,card_range]
  rfl

theorem product (b : Budget) (hn : n ≤ b.N) (hc : c ≤ b.N-n) :
    ∏ j, Trials.coin (coin b n c j) = firstC n (b.K-n) (b.N-n-(b.K-n)) c := by
  let F := fun j : ℕ => Trials.coin
    (if j < n then cut.q else (if j < n+c then pC else pB) + if j < b.K then d1 else 0)
  have hK := b.lt
  change (∏ j : Fin b.N, F j.val) = _
  rw [Fin.prod_univ_eq_prod_range]
  conv_lhs => rw [← Nat.add_sub_of_le hn,prod_range_add]
  have hh : b.K-n ≤ b.N-n := by omega
  rw [prod_eq_pow_card (b := Trials.coin cut.q) (fun j hj => by
    simp only [F,ite_eq_left (mem_range.mp hj : j < n)]),card_range]
  conv_lhs =>
    rhs
    rw [← Nat.add_sub_of_le hh,prod_range_add]
  have h₁ : ∏ j ∈ range (b.K-n), F (n+j) = types (pC+d1) (pB+d1) (b.K-n) (min c (b.K-n)) := by
    rw [← types_prod]
    refine prod_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    simp only [F,ite_eq_right (by omega : ¬ n+j < n),ite_eq_left (by omega : n+j < b.K)]
    split_ifs <;> first | rfl | omega
  have h₂ : ∏ j ∈ range (b.N-n-(b.K-n)), F (n+(b.K-n+j)) =
      types pC pB (b.N-n-(b.K-n)) (c-(b.K-n)) := by
    conv_rhs => rw [← min_eq_left (by omega : c-(b.K-n) ≤ b.N-n-(b.K-n)),← types_prod]
    refine prod_congr rfl fun j _ => ?_
    simp only [F,ite_eq_right (by omega : ¬ n+(b.K-n+j) < n),
      ite_eq_right (by omega : ¬ n+(b.K-n+j) < b.K),add_zero]
    split_ifs <;> first | rfl | omega
  rw [h₁,h₂,← mul_assoc]
  rfl

def aux (b : Budget) (n : ℕ) : ℝ[X] :=
  randomize (b.N-n) tau (firstC n (b.K-n) (b.N-n-(b.K-n)))

theorem QN_eq (hn : n ≤ b.N) (f : ℕ → ℝ) :
    QN b f n = avg (aux b n) f 0 := by
  rw [QN,aux,avg_randomize,bin_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [prod_coins,product b hn (by simpa using hc)]
  rfl

theorem aux_bound (hn : n ≤ b.N) : Bounded b.N (aux b n) := by
  have hK := b.lt
  apply randomize_bound tau_mem
  intro c hc
  have he : n + (b.K-n) + (b.N-n-(b.K-n)) = b.N := by omega
  have H : Bounded (n+(b.K-n)+(b.N-n-(b.K-n))) (firstC n (b.K-n) (b.N-n-(b.K-n)) c) := by
    apply first_bound
    omega
  rwa [he] at H

end Support.Coins
end Whittle
