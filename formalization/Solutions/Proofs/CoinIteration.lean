/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinSlopes

/-! # The normalized finite-horizon values converge to a Lipschitz convex bias -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Finset Variance
namespace Support.Coins
variable {b : Budget} {n : ℕ}

def horizon (b : Budget) (k : ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ range k, (QN b)^[j] (gN b) n

def normalized (b : Budget) (k : ℕ) (n : ℕ) := horizon b k n - horizon b k 0

theorem horizon_succ (k : ℕ) (hn : n ≤ b.N) :
    horizon b (k+1) n = gN b n + QN b (horizon b k) n := by
  rw [horizon,sum_range_succ',add_comm,QN_eq hn]
  unfold horizon
  rw [avg_test_sum (f := fun i => (QN b)^[i] (gN b))]
  simp_rw [Function.iterate_succ_apply',QN_eq hn]
  rfl

theorem horizon_bounds (b : Budget) (k : ℕ) :
    Slope b lip (horizon b k) ∧ Curved b (horizon b k) := by
  induction k with
  | zero => simp [Slope,Curved,horizon,lip_pos.le]
  | succ k ih =>
    constructor
    · intro i hi
      rw [horizon_succ k hi,horizon_succ k hi.le]
      exact ih.1.bell i hi
    · intro i hi
      rw [horizon_succ k hi,horizon_succ k (show i+1 ≤ b.N by omega),
        horizon_succ k (show i ≤ b.N by omega)]
      exact ih.2.bell ih.1 i hi

theorem series_sum (hn : n ≤ b.N) : Summable (seriesN b n) := by
  have hs := summable_geometric_of_lt_one d_pos.le d_lt
  refine Summable.of_norm_bounded (hs.mul_left (n:ℝ)) fun k => ?_
  rw [Real.norm_eq_abs]
  simpa only [seriesN,mul_one] using ((slope_g b).iterate zero_le_one k).from_zero hn

theorem value_limit (hn : n ≤ b.N) :
    Tendsto (fun k => normalized b k n) atTop (𝓝 (biasN b n)) := by
  simpa only [normalized,horizon,seriesN,sum_sub_distrib,biasN] using
    (series_sum hn).hasSum.tendsto_sum_nat

theorem slope_bias (b : Budget) : Slope b lip (biasN b) := by
  intro n hn
  apply le_of_tendsto_of_tendsto' ((value_limit hn).sub (value_limit hn.le)).abs
    tendsto_const_nhds
  intro k
  simp only [normalized,sub_sub_sub_cancel_right]
  exact (horizon_bounds b k).1 n hn

theorem curved_bias (b : Budget) : Curved b (biasN b) := by
  intro n hn
  have hu := value_limit (show n+1 ≤ b.N by omega)
  apply le_of_tendsto_of_tendsto' (hu.sub (value_limit (show n ≤ b.N by omega)))
    ((value_limit hn).sub hu)
  intro k
  simp only [normalized,sub_sub_sub_cancel_right]
  exact (horizon_bounds b k).2 n hn

end Support.Coins
end Whittle
