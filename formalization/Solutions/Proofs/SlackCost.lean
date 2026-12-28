/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FixedPoint
public import Solutions.Proofs.StationaryRun

/-! # Stationary accounting of Bellman slack for arbitrary count occupations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {b : Budget} {D : Arm d} {z : Pair d} {ν : ℝ}
namespace Support

def slackCost (D : Arm d) (ν : ℝ) (b : Budget) (z : Pair d) :=
  ∑ i, ∑ a, fraction b z i a * D.slack ν i a

theorem fraction_bit (h : Feasible b z.1 z.2) :
    ∑ i, ∑ a, fraction b z i a * bit a = b.alpha := by
  simpa [bit] using fraction_active h

theorem fraction_dot (h : Feasible b z.1 z.2) (v : V d) :
    ∑ i, ∑ a, fraction b z i a * v i = dot (proportions b z.1) v := by
  simp only [← sum_mul,fraction_mass h,dot]

theorem fraction_next (hD : D.Stochastic) (h : Feasible b z.1 z.2) (v : V d) :
    ∑ i, ∑ a, fraction b z i a * dot (D.row i a) v =
      countNext D b (fun m => dot (proportions b m) v) z := by
  have he : countNext D b (fun m => dot (proportions b m) v) z =
      ∑ k, countNext D b (fun m => proportions b m k) z * v k := by
    simp only [dot,countNext,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [he]
  simp only [fraction_successor hD h, dot,Arm.row_apply,mul_sum,sum_mul,mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem slack_cost_identity (hD : D.Stochastic) (h : Feasible b z.1 z.2) (ν : ℝ) :
    slackCost D ν b z = (D.gh ν).1 + ν * b.alpha - countReward D b z.1 z.2 +
      (dot (proportions b z.1) (D.gh ν).2 -
        countNext D b (fun m => dot (proportions b m) (D.gh ν).2) z) := by
  have ht : ∑ i, ∑ a, fraction b z i a * (D.gh ν).1 = (D.gh ν).1 := by
    simp only [← sum_mul,fraction_total h,one_mul]
  have hb : ∑ i, ∑ a, fraction b z i a * (ν * bit a) = ν * b.alpha := by
    rw [← fraction_bit h]
    simp only [mul_sum,mul_left_comm]
  rw [← fraction_payoff D b z]
  simp only [slackCost,Arm.slack,Arm.charged,mul_sub,mul_add,sum_add_distrib,
    sum_sub_distrib,Arm.payoffLP,ht,hb,fraction_dot h,fraction_next hD h]
  ring

end Support

namespace Arm
theorem StationaryOccupation.mean_slack {ρ : PMF (Pair d)} (H : D.StationaryOccupation b ρ)
    (hD : D.Stochastic) (ν : ℝ) :
    ∫ z, slackCost D ν b z ∂ρ.toMeasure = (D.gh ν).1 + ν*b.alpha -
      ∫ z, countReward D b z.1 z.2 ∂ρ.toMeasure := by
  let g := fun m => dot (proportions b m) (D.gh ν).2
  rw [H.onSet.real, H.onSet.real]
  calc
    _ = ∑ z ∈ pairSet d b, (ρ z).toReal * ((D.gh ν).1 + ν*b.alpha - countReward D b z.1 z.2 +
        (g z.1 - countNext D b g z)) :=
      sum_congr rfl fun z hz => congrArg (_ * ·) (slack_cost_identity hD (mem_pairSet.mp hz) ν)
    _ = _ := by
      simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,H.onSet.total,one_mul,
        H.test g,sub_self,add_zero]

theorem StationaryW.mean_slack {π : CountLaw d} (H : D.StationaryW b π)
    (hD : D.Stochastic) (ν : ℝ) :
    ∫ m, slackCost D ν b (m,wCounts b m) ∂π.toMeasure = (D.gh ν).1 + ν*b.alpha -
      ∫ m, countReward D b m (wCounts b m) ∂π.toMeasure := by
  let g := fun m => dot (proportions b m) (D.gh ν).2
  have he : ∑ m ∈ countSet d b, (π m).toReal * g m =
      ∑ m ∈ countSet d b, (π m).toReal * countNext D b g (m,wCounts b m) := Invariant.test H g
  rw [H.onSet.real, H.onSet.real]
  calc
    _ = ∑ m ∈ countSet d b, (π m).toReal * ((D.gh ν).1 + ν*b.alpha - countReward D b m (wCounts b m) +
        (g m - countNext D b g (m,wCounts b m))) :=
      sum_congr rfl fun m hm => congrArg (_ * ·) (slack_cost_identity hD (z := (m,wCounts b m))
        (mem_countSet.mp hm).wip_feasible ν)
    _ = _ := by
      simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,H.onSet.total,one_mul,
        he,sub_self,add_zero]

end Arm
end Whittle
