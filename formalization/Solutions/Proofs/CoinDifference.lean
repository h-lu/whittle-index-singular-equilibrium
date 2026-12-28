/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinOrder

/-! # One family of stochastically ordered laws for all finite-count difference tests -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Finset Variance
namespace Support.Coins
variable {b : Budget} {h : ℕ}

def law (b : Budget) (h : ℕ) : PMF ℕ :=
  if hh : h < b.K then Bounded.law (residual_bound hh) |>.choose else PMF.pure 0

theorem law_spec (hh : h < b.K) :
    OnSet (law b h) (range b.N) ∧
    ∀ f : ℕ → ℝ, (∫ j, f j ∂(law b h).toMeasure) = avg (residual b h) f 0 := by
  have he := (Bounded.law (residual_bound hh)).choose_spec
  rw [law,dite_eq_left hh]
  refine ⟨?_,he.2⟩
  simpa only [Nat.sub_add_cancel b.N_pos] using he.1

theorem law_order (hh : h+1 < b.K) (k : ℕ) :
    (law b h).toMeasure (Set.Ici k) ≤ (law b (h+1)).toMeasure (Set.Ici k) := by
  let f := (Set.Ici k).indicator (fun _ => (1:ℝ))
  have hf : Monotone f := by
    intro i j hij
    simp only [f,Set.indicator,Set.mem_Ici]
    split_ifs <;> norm_num
    omega
  have H := residual_order hh hf
  rw [← (law_spec (show h < b.K by omega)).2,← (law_spec hh).2] at H
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  simpa only [f,integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul,mul_one,
    measureReal_def] using H

theorem delta (hh : h < b.K) (f : ℕ → ℝ) :
    QN b f (b.K-h-1) - QN b f (b.K-h) =
      d1 * ∫ j, f (j+1) - f j ∂(law b h).toMeasure := by
  rw [QN_difference hh,(law_spec hh).2]

end Support.Coins

open Support.Coins in
theorem Proofs.coinDifference : CoinDifferenceGoal := by
  refine ⟨Variance.split,fun b => ⟨law b,fun h hh => ⟨?_,delta hh⟩,
    fun h hh => law_order hh,fun n hk hn f => (QN_bin hk hn f).trans (bin_sum ..)⟩⟩
  intro j hj
  exact mem_range.mp ((law_spec hh).1 hj)

end Whittle
