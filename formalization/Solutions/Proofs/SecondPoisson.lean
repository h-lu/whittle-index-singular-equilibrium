/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SecondRegression

/-! # The second Poisson equation with branch-specific polynomial growth -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support

theorem growth_bound (i : Branch) {x : ℝ} (hx : 0 ≤ x) :
    (1+x)^(growth i) ≤ 2*(1+x^(growth i)) := by
  cases i with
  | priority => rw [growth]; linarith only [sq_nonneg (1-x)]
  | optimum => rw [growth,pow_one,pow_one]; linarith

theorem Proofs.secondPoisson : SecondPoissonGoal := by
  intro d D C ν i H R hR
  obtain ⟨A,r,hA,hr,hr',ha⟩ := H.second_decay hR
  obtain ⟨B,hB,hb⟩ := H.second_growth hR
  let M := 2*(1+A+B)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M,r,hm,hr,hr',fun β hβ => ⟨H.second_smooth β,?_,?_⟩⟩
  · intro y hy
    refine ⟨H.second_summable β hy,fun n => (ha _ hβ y hy n).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (growth_bound i (norm_nonneg y)) (by positivity)).trans ?_
    rw [← mul_assoc,mul_right_comm A (r^n)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by unfold M; linarith) (by positivity)) (by positivity)
  intro x hx
  refine ⟨H.second_shift β x,(hb β hβ x).trans ?_,H.second_least β hx,?_⟩
  · refine (mul_le_mul_of_nonneg_left (growth_bound i (norm_nonneg x)) hB).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold M; linarith) (by positivity)
  intro u hu
  rw [H.second_identity hx hu,add_eq_left]
  exact H.linearGap_zero β x u

end Whittle
