/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PathProcess

/-! # Joint cylinder probabilities and the converse by finite partitions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Trajectory
variable {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {D : Dynamics S A} {π : Feedback S A} {ι : PMF S} {ρ : Measure (Paths S A)}

theorem measurable_obs (n : ℕ) : Measurable (fun ω : Paths S A => (hist n ω,(ω n).1)) :=
  (measurable_hist _).prodMk (measurable_pi_apply _).fst

theorem measurable_joint (n : ℕ) :
    Measurable (fun ω : Paths S A => (hist n ω,ω n,(ω (n+1)).1)) :=
  (measurable_hist _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _).fst)

theorem measurable_obs_eq (n : ℕ) (h : List (S × A)) (x : S) :
    MeasurableSet {ω : Paths S A | hist n ω = h ∧ (ω n).1 = x} :=
  (measurableSet_eq_fun (measurable_hist _) measurable_const).inter
    (measurableSet_eq_fun (measurable_pi_apply _).fst measurable_const)

theorem measurable_action_eq (n : ℕ) (h : List (S × A)) (x : S) (a : A) :
    MeasurableSet {ω : Paths S A | hist n ω = h ∧ ω n = (x,a)} :=
  (measurableSet_eq_fun (measurable_hist _) measurable_const).inter
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)

theorem measurable_joint_eq (n : ℕ) (h : List (S × A)) (x : S) (a : A) (y : S) :
    MeasurableSet {ω : Paths S A | hist n ω = h ∧ ω n = (x,a) ∧ (ω (n+1)).1 = y} :=
  (measurableSet_eq_fun (measurable_hist _) measurable_const).inter
    ((measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
      (measurableSet_eq_fun (measurable_pi_apply _).fst measurable_const))

namespace Follows
variable (H : Follows D π ι ρ)
include H

theorem action (n : ℕ) (f : List (S × A) → S × A → ℝ) :
    ∫ ω, f (hist n ω) (ω n) ∂ρ =
      eval ρ n (fun h x => ∑ a, (π h x a).toReal * f h (x,a)) := by
  rw [H.unique (follows D π ι)]
  exact process_act _ _ _ _ _

omit [MeasurableSingletonClass S] [MeasurableSingletonClass A] in
theorem joint (n : ℕ) (f : List (S × A) → S × A → S → ℝ) :
    ∫ ω, f (hist n ω) (ω n) (ω (n+1)).1 ∂ρ =
      eval ρ n (fun h x => ∑ a, (π h x a).toReal * ∑ y, D.P x a y * f h (x,a) y) := by
  let g : Test S A
    | [], _ => 0
    | z :: h, y => f h z y
  refine Eq.trans ?_ (H.step n g)
  simp only [eval, hist_succ, g]

omit [MeasurableSingletonClass A] in
theorem initial_mass (x : S) : ρ.real {ω | (ω 0).1 = x} = (ι x).toReal := by
  classical
  have hm : MeasurableSet {ω : Paths S A | (ω 0).1 = x} :=
    measurableSet_eq_fun (measurable_pi_apply _).fst measurable_const
  rw [← integral_if_one hm]
  refine (H.initial (fun _ j => if j = x then 1 else 0)).trans ?_
  simp [mul_ite]

theorem action_mass (n : ℕ) (h : List (S × A)) (x : S) (a : A) :
    ρ.real {ω | hist n ω = h ∧ ω n = (x,a)} =
      ρ.real {ω | hist n ω = h ∧ (ω n).1 = x} * (π h x a).toReal := by
  classical
  rw [← integral_if_one (measurable_action_eq n h x a),
    ← integral_if (measurable_obs_eq n h x)]
  refine (H.action n (fun l z => if l = h ∧ z = (x,a) then 1 else 0)).trans ?_
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hl : hist n ω = h
  · by_cases hx : (ω n).1 = x <;> simp [hl,hx,mul_ite]
  · simp [hl]

theorem joint_mass (n : ℕ) (h : List (S × A)) (x : S) (a : A) (y : S) :
    ρ.real {ω | hist n ω = h ∧ ω n = (x,a) ∧ (ω (n+1)).1 = y} =
      ρ.real {ω | hist n ω = h ∧ (ω n).1 = x} * (π h x a).toReal * D.P x a y := by
  classical
  rw [← integral_if_one (measurable_joint_eq n h x a y), mul_assoc,
    ← integral_if (measurable_obs_eq n h x)]
  refine (H.joint n (fun l z j => if l = h ∧ z = (x,a) ∧ j = y then 1 else 0)).trans ?_
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hl : hist n ω = h
  · by_cases hx : (ω n).1 = x <;> simp [hl,hx,mul_ite, ite_and]
  · simp [hl]

end Follows

theorem follows_of_masses (hρ : IsProbabilityMeasure ρ)
    (h0 : ∀ x, ρ.real {ω | (ω 0).1 = x} = (ι x).toReal)
    (hs : ∀ n h x a y, ρ.real {ω | hist n ω = h ∧ ω n = (x,a) ∧ (ω (n+1)).1 = y} =
      ρ.real {ω | hist n ω = h ∧ (ω n).1 = x} * (π h x a).toReal * D.P x a y) :
    Follows D π ι ρ where
  prob := hρ
  initial g := by
    simp only [eval,hist_zero]
    rw [finite_partition (measurable_pi_apply _).fst (fun _ => mem_univ _)]
    simp only [h0]
  step n g := by
    classical
    let f := fun z : List (S × A) × (S × A) × S => g (z.2.1 :: z.1) z.2.2
    let v := fun z : List (S × A) × S => update D π g z.1 z.2
    have hj := finite_partition (ρ := ρ) (measurable_joint n)
      (fun ω => mem_product.mpr ⟨hist_mem n ω, mem_univ _⟩) f
    have ho := finite_partition (ρ := ρ) (measurable_obs n)
      (fun ω => mem_product.mpr ⟨hist_mem n ω, mem_univ _⟩) v
    simp only [eval, hist_succ]
    refine hj.trans (Eq.trans ?_ ho.symm)
    simp only [sum_product, Fintype.sum_prod_type, Prod.mk.injEq, hs, v, f, update, mul_sum,
      mul_assoc]

end Trajectory
end Whittle
