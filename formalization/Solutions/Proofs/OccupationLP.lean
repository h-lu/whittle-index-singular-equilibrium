/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ExpectedCounts

/-! # From expected empirical averages to the relaxation for every policy -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {b : Budget} {D : Arm d}

namespace Support

theorem empirical_induced (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ) :
    empirical D π ι n = induced b (countEmpirical D π ι n) := by
  funext i a
  unfold induced
  rw [count_test D π ι n (fun z => fraction b z i a)]
  simp only [empirical, pairMean, executed, fraction, mul_div_assoc]

theorem empirical_payoff (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ) :
    D.cesaro π ι n = D.payoffLP (empirical D π ι n) := by
  rw [empirical_induced, induced_payoff, count_reward]

theorem empirical_lp (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b) (k : ℕ → ℕ)
    (hk : StrictMono k) {z : Occupation d}
    (hz : Tendsto (fun j => empirical D π ι (k j)) atTop (𝓝 z)) : D.feasibleLP b.alpha z := by
  obtain ⟨j,hj,ρ,hl⟩ := empirical_compact hD π ι hk
  have hs := (empirical_limit hD (π := π) (ι := ι) (ρ := ρ) (hk.comp hj) hl).1
  have he : z = induced b (fun z => (ρ z).toReal) := by
    refine tendsto_nhds_unique (hz.comp hj.tendsto_atTop) ?_
    simp only [Function.comp_def, empirical_induced]
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a =>
      tendsto_finsetSum _ fun y _ => (hl y).mul_const _
  rw [he]
  exact induced_feasible hD hs

end Support

theorem Proofs.occupationLimit : Support.OccupationLimitGoal := by
  intro d D hD b π ι
  refine ⟨empirical_payoff D π ι, fun k hk _ hz => empirical_lp hD π ι k hk hz, ?_⟩
  obtain ⟨k,ρ,_,_,hs,hr⟩ := (Proofs.countLimits d D hD b π ι).2 (D.upper π ι)
    (by simp)
  exact ⟨_,induced_feasible hD hs, (induced_payoff D _ _).trans
    ((hs.onSet.real (fun z => countReward D b z.1 z.2)).symm.trans hr)⟩

namespace Arm

theorem LP_bounds {α : ℝ} {z : Occupation d} (hz : D.feasibleLP α z)
    (i : State d) (a : Bool) : z i a ≤ 1 := by
  have hi : z i a ≤ ∑ u, z i u :=
    single_le_sum (f := z i) (fun u _ => hz.1 i u) (mem_univ a)
  exact hi.trans ((single_le_sum (f := fun k => ∑ u, z k u)
    (fun k _ => sum_nonneg fun u _ => hz.1 k u) (mem_univ i)).trans_eq hz.2.2.1)

theorem payoff_bdd (D : Arm d) (α : ℝ) :
    BddAbove (D.payoffLP '' {z | D.feasibleLP α z}) := by
  refine ⟨∑ i, ∑ a, |D.r a i|, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change D.feasibleLP α z at hz
  refine sum_le_sum fun i _ => sum_le_sum fun a _ => ?_
  have hle := LP_bounds hz i a
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hz.1 i a)).trans
    (mul_le_of_le_one_left (abs_nonneg _) hle)

theorem payoff_le_relaxed {α : ℝ} {z : Occupation d} (hz : D.feasibleLP α z) :
    D.payoffLP z ≤ D.relaxed α :=
  le_csSup (D.payoff_bdd α) ⟨z,hz,rfl⟩

theorem hard_le_relaxed (hD : D.Stochastic) (b : Budget) (ι : Initial d b) :
    D.hard b ι ≤ D.relaxed b.alpha := by
  let : Nonempty (Policy d b) := ⟨wip⟩
  refine ciSup_le fun π => ?_
  obtain ⟨z,hz,he⟩ := (Proofs.occupationLimit d D hD b π ι).2.2
  exact he.symm.le.trans (payoff_le_relaxed hz)

theorem gap_bounds (hD : D.Stochastic) (b : Budget) (ι : Initial d b) :
    0 ≤ D.lossOpt b ι ∧ 0 ≤ D.gain b ι ∧ D.gain b ι = D.lossW b ι - D.lossOpt b ι := by
  refine ⟨sub_nonneg.mpr (hard_le_relaxed hD b ι), sub_nonneg.mpr (upper_le_hard hD wip ι), ?_⟩
  unfold gain lossW lossOpt
  ring

end Arm
end Whittle
