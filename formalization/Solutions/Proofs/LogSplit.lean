/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogRows
public import Solutions.Proofs.Causal

/-! # The three groups and their exact conditional split -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Logarithmic
namespace LogArm

variable {b : Budget}

def κ (t : State 3) (j : State 4) : ℝ :=
  if group j = t then ![1,1/8,7/8,1] j else 0

theorem κ_nonneg (t : State 3) (j : State 4) : 0 ≤ κ t j := by
  unfold κ
  split
  · fin_cases j <;> norm_num
  · exact le_rfl

theorem κ_total (t : State 3) : ∑ j, κ t j = 1 := by
  fin_cases t <;> norm_num [κ,group,Fin.sum_univ_four]

theorem split_nonneg (g : Groups b) (x : Pop 4 b) : 0 ≤ splitProb g x :=
  Finset.prod_nonneg fun i _ => κ_nonneg (g i) (x i)

theorem split_total (g : Groups b) : ∑ x, splitProb g x = 1 := by
  change ∑ x : Pop 4 b, ∏ i, κ (g i) (x i) = (1:ℝ)
  rw [← Fintype.prod_sum (fun i j => κ (g i) j)]
  simp [κ_total]

theorem split_zero (g : Groups b) (x : Pop 4 b) (h : group ∘ x ≠ g) :
    splitProb g x = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def pgroup (a : Bool) (i : State 4) : State 3 → ℝ :=
  ![arm.P a i 0, arm.P a i 1 + arm.P a i 2, arm.P a i 3]

theorem p_factor (a : Bool) (i j : State 4) :
    arm.P a i j = pgroup a i (group j) * κ (group j) j := by
  obtain ⟨r,s,t,_,_,_,_,_,he⟩ := grouped_row a i
  fin_cases j <;> norm_num [κ,group,pgroup,he,split] <;> ring

def groupStep (x : Pop 4 b) (a : Move b) (g : Groups b) : ℝ :=
  ∏ i, pgroup (act a i) (x i) (g i)

theorem step_factor (x y : Pop 4 b) (a : Move b) :
    arm.step x a y = groupStep x a (group ∘ y) * splitProb (group ∘ y) y := by
  rw [Arm.step,groupStep,splitProb,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => p_factor _ _ _

theorem step_group (x : Pop 4 b) (a : Move b) (g : Groups b) (f : Pop 4 b → ℝ) :
    (∑ y, arm.step x a y * if group ∘ y = g then f y else 0) =
      groupStep x a g * ∑ y, splitProb g y * f y := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  split
  next hy => rw [step_factor,hy,mul_assoc]
  next hy => rw [split_zero g y hy,zero_mul,mul_zero,mul_zero]

open Trajectory

theorem measurable_groups (n : ℕ) (h : Past 4 b) (g : Groups b) :
    MeasurableSet (groupEvent n h g) :=
  (measurableSet_eq_fun (measurable_hist n) measurable_const).inter
    (measurableSet_eq_fun ((measurable_of_countable (fun y : Pop 4 b => group ∘ y)).comp
      (measurable_pi_apply n).fst) measurable_const)

open Classical in
theorem group_integral {π : Policy 4 b} {ι : Initial 4 b} {ρ : Measure (LabeledPath 4 b)}
    (hρ : PopulationProcess arm π ι ρ) (n : ℕ) (hn : 1 ≤ n) (h : Past 4 b) (g : Groups b)
    (f : Pop 4 b → ℝ) :
    (∫ ω, if ω ∈ groupEvent n h g then f (ω n).1 else 0 ∂ρ) =
      ρ.real (groupEvent n h g) * ∑ x, splitProb g x * f x := by
  obtain _|n := n
  · omega
  have H := (Arm.population_iff stochastic π ι ρ).mp hρ
  let E := fun (v : Past 4 b) (y : Pop 4 b) => v = h ∧ group ∘ y = g
  let F : Test (Pop 4 b) (Move b) := fun v y => if E v y then f y else 0
  let G : Test (Pop 4 b) (Move b) := fun v y => if E v y then 1 else 0
  let c := ∑ x, splitProb g x * f x
  have ht : eval ρ (n+1) F = eval ρ (n+1) G * c := by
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
    · simp only [F,G,E,hx,true_and,Arm.dynamics]
      rw [step_group _ _ g f,step_group _ _ g (fun _ => 1)]
      simp [split_total,c]
    · simp [F,G,E,hx]
  refine Eq.trans ?_ (ht.trans (congrArg (· * c) (integral_if_one (measurable_groups _ _ _))))
  apply integral_congr_ae
  filter_upwards with ω
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end LogArm

open LogArm Trajectory in
theorem Proofs.split : SplitGoal := by
  intro b π ι ρ hρ n hn h g
  refine ⟨split_total g,fun x => ?_⟩
  have hm : MeasurableSet {ω : LabeledPath 4 b | (ω n).1 = x} :=
    measurableSet_eq_fun (measurable_pi_apply _).fst measurable_const
  classical
  have hh := group_integral hρ n hn h g (fun y => if y = x then 1 else 0)
  refine (integral_if_one (ρ := ρ) ((measurable_groups n h g).inter hm)).symm.trans ?_
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at hh
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  filter_upwards with ω
  simp [ite_and]

end Whittle
