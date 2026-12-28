/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinBounds
public import Solutions.Proofs.CountStep

/-! # Success count polynomials for the independent categorical rows at fixed counts -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Polynomial
namespace Trials
variable {d : ℕ} {D : Arm d} {m l : Counts d}

def draws (D : Arm d) (m l : Counts d) (j : State d) : ℝ[X] :=
  ∏ i, ∏ u, coin (D.P u i j) ^ groupSize m l i u

theorem single_draw (hD : D.Stochastic) (j i : State d) (u : Bool) :
    ∑ k, C (D.P u i k) * (if k = j then X else 1) = coin (D.P u i j) := by
  have ht : ∑ k, C (D.P u i k) = 1 := by rw [← map_sum,hD.total,map_one]
  have he (k : State d) : (if k = j then (X : ℝ[X]) else 1) =
      1 + if k = j then X - 1 else 0 := by split <;> ring
  simp_rw [he]
  simp only [mul_add,mul_one,sum_add_distrib,ht,mul_ite,mul_zero,sum_ite_eq',mem_univ,
    ite_true,coin,map_sub,map_one]
  ring

theorem draws_eq (hD : D.Stochastic) (m l : Counts d) (j : State d) :
    draws D m l j = ∑ y : Draws m l, C (D.drawWeight y) * X ^ (destinations y j) := by
  let f := fun i u k => C (D.P u i k) * (if k = j then X else 1)
  trans ∑ y : Draws m l, ∏ i, ∏ u, ∏ r, f i u (y i u r)
  · rw [← Fintype.prod_sum (fun i (w : (u : Bool) → Fin (groupSize m l i u) → State d) =>
      ∏ u, ∏ r, f i u (w u r))]
    refine prod_congr rfl fun i _ => ?_
    rw [← Fintype.prod_sum (fun u (w : Fin (groupSize m l i u) → State d) =>
      ∏ r, f i u (w r))]
    refine prod_congr rfl fun u _ => ?_
    rw [← Fintype.prod_sum (fun (_ : Fin (groupSize m l i u)) k => f i u k)]
    simp only [f,single_draw hD,prod_const,card_univ,Fintype.card_fin]
  · refine sum_congr rfl fun y _ => ?_
    simp only [f,prod_mul_distrib,prod_ite,prod_const,one_pow,mul_one,Arm.drawWeight,
      map_prod,destinations,Finset.prod_pow_eq_pow_sum]

theorem draw_test (hD : D.Stochastic) (m l : Counts d) (j : State d) (f : ℕ → ℝ) :
    ∑ y : Draws m l, D.drawWeight y * f (destinations y j) = avg (draws D m l j) f 0 := by
  simp only [draws_eq hD,avg_sum,avg_mul,avg_C,avg_X_pow,zero_add]

theorem step_test (hD : D.Stochastic) {b : Budget} (x : Pop d b) (a : Move b)
    (j : State d) (f : ℕ → ℝ) :
    ∑ y, D.step x a y * f (counts y j) = avg (draws D (counts x) (activeCounts x a) j) f 0 := by
  rw [← draw_test hD]
  exact D.step_draw_test x a (fun m => f (m j))

end Trials
end Whittle
