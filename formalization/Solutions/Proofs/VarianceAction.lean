/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinCounts
public import Solutions.Proofs.DrawPolynomial
public import Solutions.Proofs.SplitTests

/-! # Exact high-count law and comparison at every observed four-state allocation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Variance Finset
namespace Support.Coins
variable {b : Budget} {m l : Counts 4}

def auxiliary (b : Budget) (n c : ℕ) := gN b n + costToGo b n c (b.K-n)

def actual (x : Pop 4 b) (a : Move b) :=
  stage x a + ∑ y, arm.step x a y * biasN b (counts y 0)

theorem draws_eq (h : Feasible b m l) :
    draws arm m l 0 =
    groups (m 0) (l 1+l 3) (b.N-m 0-(l 1+l 3)) (l 3) (m 3-l 3) := by
  have ht := h.1
  rw [ValidCounts,Fin.sum_univ_four] at ht
  have h₁ := h.2.1 1
  have h₃ := h.2.1 3
  have h0 : Trials.coin cut.q ^ l 0 * Trials.coin cut.q ^ (m 0-l 0) =
      Trials.coin cut.q ^ m 0 := by rw [← pow_add,Nat.add_sub_of_le (h.2.1 _)]
  have h2 : Trials.coin pB ^ l 2 * Trials.coin pB ^ (m 2-l 2) = Trials.coin pB ^ m 2 := by
    rw [← pow_add,Nat.add_sub_of_le (h.2.1 _)]
  unfold draws groups types
  rw [Fin.prod_univ_four]
  simp only [Fintype.prod_bool,groupSize,p_high]
  norm_num [eta]
  rw [h0,h2,show b.N-m 0-(l 1+l 3)-(m 3-l 3) = m 1-l 1+m 2 by omega,
    pow_add]
  ring

theorem stage_extra (h : Feasible b m l) :
    gN b (m 0) + |(((b.K-m 0 : ℕ):ℝ) - ((l 1+l 3 : ℕ):ℝ))| ≤
      ((m 0-l 0 : ℕ) : ℝ) + l 2 := by
  have hs := h.2.2
  rw [Fin.sum_univ_four] at hs
  have he := h.2.1 0
  have ha : m 0-l 0 + (b.K-m 0) = m 0-b.K + (l 1+l 3) + l 2 := by omega
  have hr : ((m 0-l 0 : ℕ):ℝ) + ((b.K-m 0 : ℕ):ℝ) =
      ((m 0-b.K : ℕ):ℝ) + ((l 1+l 3 : ℕ):ℝ) + l 2 := by exact_mod_cast ha
  have hh : ((m 0-b.K : ℕ):ℝ) ≤ ((m 0-l 0 : ℕ):ℝ) := by
    exact_mod_cast (by omega : m 0-b.K ≤ m 0-l 0)
  rw [gN,← le_sub_iff_add_le',abs_le]
  constructor <;> linarith only [hr,hh,Nat.cast_nonneg (α := ℝ) (l 2)]

theorem best (x : Pop 4 b) (a : Move b) :
    auxiliary b (counts x 0) (counts x 3) ≤ actual x a := by
  rw [actual,Trials.step_test stochastic,draws_eq (move_feasible x a)]
  have h := move_feasible x a
  unfold stage
  generalize counts x = m at h ⊢
  generalize activeCounts x a = l at h ⊢
  have ht := h.1
  rw [ValidCounts,Fin.sum_univ_four] at ht
  have hl := h.2.1 1
  have hw := h.2.1 3
  have hk := b.lt
  have he := costToGo_change (b := b) (n := m 0) (c := m 3) (h := b.K-m 0)
    (k := l 1+l 3) (by omega) (by omega) (by omega)
  have hp : costToGo b (m 0) (m 3) (l 1+l 3) ≤
      avg (groups (m 0) (l 1+l 3) (b.N-m 0-(l 1+l 3)) (l 3) (m 3-l 3)) (biasN b) 0 :=
    (curved_bias b).allocate (by omega) (by omega) (by omega) (by omega)
  unfold auxiliary
  linarith only [hp,stage_extra h,(abs_le.mp he).2]

end Support.Coins
end Whittle
