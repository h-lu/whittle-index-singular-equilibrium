/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilySlopes

/-! # The boundary family under an arbitrary split and a fixed feasible allocation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Finset Polynomial Support Support.Boundary
namespace Family

/-- With n high, k middle and r last-state arms, only the number t of
activated middle arms affects the distribution of the next high count. -/
def block (lam : ℝ) (n k r t : ℕ) : ℝ[X] :=
  coin (1/5)^n * coin (1/10+d0 lam)^t * coin (1/10)^(k-t) * coin (23/30)^r

def middle (b : Budget) (n k : ℕ) := min k (b.K-n)

def after (lam χ : ℝ) (b : Budget) (f : ℕ → ℝ) (n k r t : ℕ) : ℝ :=
  ((n-b.K : ℕ) : ℝ) + χ * (((b.K-n : ℕ) : ℝ)-t) + avg (block lam n k r t) f 0

def priorityStep (lam χ : ℝ) (b : Budget) (f : ℕ → ℝ) (n k r : ℕ) :=
  after lam χ b f n k r (middle b n k)

variable {lam χ : ℝ} {m l : Counts 3} {b : Budget} {n k r t : ℕ}

theorem block_bound (h : parameters lam χ) (ht : t ≤ k) :
    Bounded (n+k+r) (block lam n k r t) := by
  have hi : 1/10 + d0 lam ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [h.d_pos],by linarith [h.d_lt]⟩
  rw [show n+k+r = n+t+(k-t)+r by omega]
  unfold block
  apply Bounded.mul
  · apply Bounded.mul
    · apply Bounded.mul
      · apply pow_bound; norm_num
      · apply pow_bound; exact hi
    · apply pow_bound; norm_num
  · apply pow_bound; norm_num

theorem draws_block (lam χ : ℝ) (hl : ∀ i, l i ≤ m i) :
    draws (arm lam χ) m l 0 = block lam (m 0) (m 1) (m 2) (l 1) := by
  unfold draws block
  rw [Fin.prod_univ_three]
  simp only [Fintype.prod_bool,groupSize,ite_true,Bool.false_eq_true,ite_false]
  change coin (1/5) ^ l 0 * coin (1/5) ^ (m 0 - l 0) *
    (coin (1/10+d0 lam) ^ l 1 * coin (1/10) ^ (m 1 - l 1)) *
    (coin (23/30) ^ l 2 * coin (23/30) ^ (m 2 - l 2)) = _
  rw [← pow_add,← pow_add (coin (23/30)),Nat.add_sub_of_le (hl 0),
    Nat.add_sub_of_le (hl 2),← mul_assoc]

theorem slack_block (h : parameters lam χ) (hl : ∀ i, l i ≤ m i) (f : ℕ → ℝ) :
    futureSlack lam χ f m l = ((m 0-l 0 : ℕ) : ℝ) + χ * l 2 +
      avg (block lam (m 0) (m 1) (m 2) (l 1)) f 0 := by
  rw [futureSlack,draw_test h.stochastic,draws_block _ _ hl]

theorem high_count (b : Budget) (m : Counts 3) : wCounts b m 0 = min (m 0) b.K := by
  simp [wCounts,byRank]

theorem middle_count (b : Budget) (m : Counts 3) :
    wCounts b m 1 = middle b (m 0) (m 1) := by
  simp [wCounts,byRank,middle,sum_filter]

theorem last_count (b : Budget) (m : Counts 3) :
    wCounts b m 2 = min (m 2) (b.K - (m 0 + m 1)) := by
  simp [wCounts,byRank,sum_filter,Fin.sum_univ_three]

theorem priority_eq (h : parameters lam χ) (hm : ValidCounts b m) (f : ℕ → ℝ) :
    futureSlack lam χ f m (wCounts b m) = priorityStep lam χ b f (m 0) (m 1) (m 2) := by
  rw [slack_block h hm.wip_feasible.2.1,high_count,middle_count,last_count]
  unfold priorityStep after middle
  rw [ValidCounts,Fin.sum_univ_three] at hm
  have hk := b.lt
  rw [← Nat.cast_sub (min_le_right _ _ : min (m 1) (b.K - m 0) ≤ b.K - m 0),
    show m 0 - min (m 0) b.K = m 0 - b.K by omega,
    show min (m 2) (b.K - (m 0 + m 1)) = b.K - m 0 - min (m 1) (b.K - m 0) by omega]

end Family
end Whittle
