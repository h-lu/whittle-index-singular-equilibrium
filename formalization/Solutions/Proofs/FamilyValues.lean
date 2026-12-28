/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyStep
public import Solutions.Proofs.SplitTests

/-! # Value before the split and value at an arbitrary observed count vector -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Finset Support Support.Boundary
namespace Family

def value (lam χ : ℝ) (b : Budget) (n : ℕ) : ℕ → ℝ :=
  (beforeSplit lam χ b)^[n] (fun _ => 0)

def observed (lam χ : ℝ) (b : Budget) : ℕ → Counts 3 → ℝ
  | 0, _ => 0
  | n+1, m => futureSlack lam χ (value lam χ b n) m (wCounts b m)

variable {lam χ : ℝ} {b : Budget}

theorem value_succ (lam χ : ℝ) (b : Budget) (n : ℕ) :
    value lam χ b (n+1) = beforeSplit lam χ b (value lam χ b n) :=
  Function.iterate_succ_apply' _ _ _

theorem Safe.differences_value (s : Safe lam χ) (b : Budget) (n : ℕ) :
    differences (-minus χ) (plus χ) b (value lam χ b n) := by
  induction n with
  | zero => exact s.constant b 0
  | succ n ih => rw [value_succ]; exact s.before ih

theorem parameters.next_observed (h : parameters lam χ)
    (x : Pop 3 b) (u : Move b) (n : ℕ) :
    ∑ y, (arm lam χ).step x u y * observed lam χ b n (counts y) =
      ∑ y, (arm lam χ).step x u y * value lam χ b n (counts y 0) := by
  cases n with
  | zero => rfl
  | succ n =>
    let F := fun k l => priorityStep lam χ b (value lam χ b n) k l (b.N-k-l)
    have he (y : Pop 3 b) : observed lam χ b (n+1) (counts y) =
        F (counts y 0) (counts y 1) := by
      have hm := counts_valid y
      rw [observed,priority_eq h hm]
      rw [ValidCounts,Fin.sum_univ_three] at hm
      unfold F
      rw [show b.N - counts y 0 - counts y 1 = counts y 2 by omega]
    simp_rw [he]
    rw [Arm.split_test h.stochastic (show (0:State 3) ≠ 1 by decide)
      (fun u i => split_row lam χ i u) x u F,value_succ]
    exact sum_congr rfl fun y _ => congrArg (_ * ·)
      (before_eq h (counts_le y 0) (value lam χ b n)).symm

theorem slack_cons (χ : ℝ) (v : Past 3 b) (x : Pop 3 b) (u : Move b) :
    totalSlack χ ((x,u)::v) = ((counts x 0-activeCounts x u 0 : ℕ) : ℝ) +
      χ * activeCounts x u 2 + totalSlack χ v := by
  simp [totalSlack]

theorem parameters.continuation (h : parameters lam χ) (n : ℕ) (v : Past 3 b)
    (x : Pop 3 b) (u : Move b) :
    ∑ y, (arm lam χ).step x u y * (totalSlack χ ((x,u)::v) + observed lam χ b n (counts y)) =
      totalSlack χ v +
        futureSlack lam χ (value lam χ b n) (counts x) (activeCounts x u) := by
  simp only [mul_add,sum_add_distrib,Arm.step_const h.stochastic,h.next_observed]
  have he := (arm lam χ).step_draw_test x u (fun m => value lam χ b n (m 0))
  simp only [smul_eq_mul] at he
  rw [slack_cons,he,futureSlack]
  ring

end Family
end Whittle
