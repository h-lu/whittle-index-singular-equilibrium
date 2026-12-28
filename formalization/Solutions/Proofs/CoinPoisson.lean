/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinIteration

/-! # The exact count Poisson equation and identification of its constant under any invariant law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Finset Variance
namespace Support.Coins
variable {b : Budget} {n : ℕ} {ρ : PMF ℕ}

theorem QN_normalized (k : ℕ) (hn : n ≤ b.N) :
    QN b (normalized b k) n = QN b (horizon b k) n - horizon b k 0 := by
  rw [QN_eq hn,QN_eq hn]
  unfold normalized
  rw [avg_sub (g := fun _ => horizon b k 0),Bounded.const (aux_bound hn)]

theorem QN_limit (hn : n ≤ b.N) :
    Tendsto (fun k => QN b (normalized b k) n) atTop (𝓝 (QN b (biasN b) n)) := by
  have he (f : ℕ → ℝ) : QN b f n =
      ∑ j ∈ range (b.N+1), avg (aux b n) (point j) 0 * f j :=
    (QN_eq hn f).trans (Bounded.expand (aux_bound hn) f)
  simp_rw [he]
  exact tendsto_finsetSum _ fun i hi =>
    (value_limit (show i ≤ b.N by simpa using hi)).const_mul _

theorem poisson (hn : n ≤ b.N) :
    JN b + biasN b n = gN b n + QN b (biasN b) n := by
  have he : ∀ k, gN b 0 + QN b (normalized b k) 0 + normalized b (k+1) n =
      gN b n + QN b (normalized b k) n := by
    intro k
    rw [QN_normalized k (Nat.zero_le _),QN_normalized k hn,normalized,
      horizon_succ k hn,horizon_succ k (Nat.zero_le _)]
    ring
  exact tendsto_nhds_unique_of_eventuallyEq
    (((QN_limit (Nat.zero_le b.N)).const_add (gN b 0)).add
      ((value_limit hn).comp (tendsto_add_atTop_nat 1)))
    ((QN_limit hn).const_add (gN b n)) (Eventually.of_forall he)

theorem onSet (h : invariantN b ρ) : OnSet ρ (range (b.N+1)) :=
  fun j hj => mem_range.mpr (Nat.lt_succ_of_le (h.1 j hj))

theorem stationary_cost (h : invariantN b ρ) : JN b = ∫ j, gN b j ∂ρ.toMeasure := by
  have ho := onSet h
  have he : ∑ j ∈ range (b.N+1), (ρ j).toReal * (JN b + biasN b j) =
      ∑ j ∈ range (b.N+1), (ρ j).toReal * (gN b j + QN b (biasN b) j) := by
    refine sum_congr rfl fun j hj => congrArg (_ * ·) (poisson ?_)
    simpa using hj
  simp only [mul_add,sum_add_distrib,← sum_mul,ho.total,one_mul] at he
  simp only [← ho.real,h.2] at he
  exact add_right_cancel he

end Support.Coins
end Whittle
