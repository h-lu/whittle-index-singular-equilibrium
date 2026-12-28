/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SplitStep
public import Whittle.Support.Single

/-! # Conditioning before the next choice under arbitrary behavioral control -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trajectory Support
theorem Proofs.conditionalSplit : ConditionalSplitGoal := by
  intro d D hD i j hne p _ hp b π ι ρ hρ n hn h k l
  obtain _|n := n
  · omega
  have H := (Arm.population_iff hD π ι ρ).mp hρ
  let E := fun (v : Past d b) (y : Pop d b) => v = h ∧ counts y i = k
  let F := fun v y => E v y ∧ counts y j = l
  let c := ((↑((b.N-k).choose l) : ℝ) * p^l * (1-p)^(b.N-k-l))
  have hm (r : State d) (s : ℕ) :
      MeasurableSet {ω : LabeledPath d b | counts (ω (n+1)).1 r = s} :=
    measurableSet_eq_fun ((measurable_of_countable (fun y : Pop d b => counts y r)).comp
      (measurable_pi_apply _).fst) measurable_const
  have he : MeasurableSet {ω : LabeledPath d b | E (hist (n+1) ω) (ω (n+1)).1} :=
    (measurableSet_eq_fun (measurable_hist _) measurable_const).inter (hm i k)
  have hf : MeasurableSet {ω : LabeledPath d b | F (hist (n+1) ω) (ω (n+1)).1} :=
    he.inter (hm j l)
  classical
  let f : Test (Pop d b) (Move b) := fun v y => if F v y then 1 else 0
  let g : Test (Pop d b) (Move b) := fun v y => if E v y then 1 else 0
  have ht : eval ρ (n+1) f = eval ρ (n+1) g * c := by
    rw [H.step,H.step]
    unfold eval
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with ω
    rw [update,update,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [mul_assoc]
    apply congrArg
    by_cases hx : ((ω n).1,a) :: hist n ω = h
    · simp only [f,g,F,E,hx,true_and,mul_ite,mul_one,mul_zero]
      exact Arm.split_step hD hne hp _ _ _ _
    · simp [f,g,F,E,hx]
  exact (integral_if_one (ρ := ρ) hf).symm.trans
    (ht.trans (congrArg (· * c) (integral_if_one he)))

end Whittle
