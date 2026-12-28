/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogObserve

/-! # Identifying finite-horizon values with the conditional hitting law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Support.Logarithmic Trajectory
namespace LogArm
variable {b : Budget}

def reach (P : Pop 4 b → Prop) (n m : ℕ) (ω : LabeledPath 4 b) : Prop :=
  ∃ k ≤ m, P (ω (n+k)).1

theorem reachable (P : Pop 4 b → Prop) (n m : ℕ) :
    MeasurableSet {ω | reach P n m ω} := by
  simp only [reach,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun k => ?_
  by_cases hk : k ≤ m
  · simpa only [hk,true_and] using
      (show MeasurableSet {ω : LabeledPath 4 b | P (ω (n+k)).1} from
        (measurable_pi_apply _).fst (Set.to_countable {x | P x}).measurableSet)
  · simp [hk]

theorem reach_zero (P : Pop 4 b → Prop) (n : ℕ) (ω : LabeledPath 4 b) :
    reach P n 0 ω = P (ω n).1 := by simp [reach]

theorem reach_succ (P : Pop 4 b → Prop) (n m : ℕ) (ω : LabeledPath 4 b) :
    reach P n (m+1) ω ↔ P (ω n).1 ∨ reach P (n+1) m ω := by
  constructor
  · rintro ⟨_|k,hk,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,by omega,by rwa [show n+1+k=n+(k+1) by omega]⟩
  · rintro (h|⟨k,hk,h⟩)
    · exact ⟨0,Nat.zero_le _,h⟩
    · exact ⟨k+1,by omega,by rwa [show n+(k+1)=n+1+k by omega]⟩

abbrev Coeff (b : Budget) := Past 4 b → Groups b → ℝ

def carry (P : Pop 4 b → Prop) (A B : Coeff b) : Coeff b
  | [],_ => 0
  | (x,_)::h,_ => A h (group ∘ x) + B h (group ∘ x) * indR (P x)

def proceed (P : Pop 4 b → Prop) (B : Coeff b) : Coeff b
  | [],_ => 0
  | (x,_)::h,_ => B h (group ∘ x) * indR (¬P x)

theorem carry_eq (P : Pop 4 b → Prop) (A B : Coeff b) (h : Past 4 b)
    (x : Pop 4 b) (a : Move b) (g : Groups b) (t : ℝ) :
    carry P A B ((x,a)::h) g + proceed P B ((x,a)::h) g * t =
      A h (group ∘ x) + B h (group ∘ x) * stop (P x) t := by
  by_cases hx : P x <;> simp [carry,proceed,hx]

theorem carry_step (P : Pop 4 b → Prop) (A B : Coeff b) (F : Pop 4 b → ℝ) :
    update (Arm.dynamics stochastic b) wip (fun h x =>
        carry P A B h (group ∘ x) + proceed P B h (group ∘ x) * F x) =
      fun h x => A h (group ∘ x) + B h (group ∘ x) *
        ∑ y, arm.step x (topK Fin.val x) y * stop (P x) (F y) := by
  funext h x
  simp only [update,Arm.dynamics,wip,priority,pmf_pure,carry_eq,mul_add,sum_add_distrib,
    Arm.step_const stochastic,mul_left_comm (arm.step _ _ _) (B _ _),← mul_sum]

variable {ι : Initial 4 b} {ρ : Measure (LabeledPath 4 b)}

theorem eval_reach (hρ : PopulationProcess arm wip ι ρ) (P : Pop 4 b → Prop)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (A B : Coeff b) :
    (∫ ω, A (hist n ω) (group ∘ (ω n).1) +
      B (hist n ω) (group ∘ (ω n).1) * indR (reach P n m ω) ∂ρ) =
    eval ρ n (fun h x => A h (group ∘ x) + B h (group ∘ x) * chance P m x) := by
  induction m generalizing n A B with
  | zero =>
    simp only [reach_zero,chance]
    exact eval_affine hρ hn A B (fun _ z => indR (P z))
  | succ m ih =>
    refine Eq.trans ?_ ((ih (n := n+1) (by omega) (carry P A B) (proceed P B)).trans ?_)
    · apply integral_congr_ae
      filter_upwards with ω
      rw [hist_succ,carry_eq]
      by_cases hx : P (ω n).1 <;> simp [hx,reach_succ]
    · have H := (Arm.population_iff stochastic wip ι ρ).mp hρ
      rw [H.step,carry_step]
      exact eval_affine hρ hn A B (fun _ z =>
        ∑ y, arm.step z (topK Fin.val z) y * stop (P z) (chance P m y))

theorem group_chance (hρ : PopulationProcess arm wip ι ρ) (P : Pop 4 b → Prop)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (h : Past 4 b) (g : Groups b) {x : Pop 4 b}
    (hx : group ∘ x = g) :
    ρ.real (groupEvent n h g ∩ {ω | reach P n m ω}) =
      ρ.real (groupEvent n h g) * chance P m x := by
  classical
  let B : Coeff b := fun v t => indR (v = h ∧ t = g)
  have he (ω : LabeledPath 4 b) :
      B (hist n ω) (group ∘ (ω n).1) = indR (ω ∈ groupEvent n h g) := rfl
  have hm := measurable_groups n h g
  refine (integral_if_one (ρ := ρ) (hm.inter (reachable P n m))).symm.trans ?_
  refine Eq.trans ?_ ((eval_reach hρ P hn m 0 B).trans ?_)
  · apply integral_congr_ae
    filter_upwards with ω
    rw [he]
    by_cases h₁ : ω ∈ groupEvent n h g <;> by_cases h₂ : reach P n m ω <;> simp [h₁,h₂]
  · refine Eq.trans ?_ (integral_if (ρ := ρ) hm (chance P m x))
    apply integral_congr_ae
    filter_upwards with ω
    rw [he]
    by_cases h₁ : ω ∈ groupEvent n h g
    · have h₂ : group ∘ (ω n).1 = g := h₁.2
      have h₃ : prefixAt n ω = h := h₁.1
      simp [h₁,h₂,h₃,same_chance (h₂.trans hx.symm)]
    simp [h₁]
    exact fun hv ht => (h₁ ⟨hv,ht⟩).elim

theorem groups_lift (g : Groups b) : ∃ x : Pop 4 b, group ∘ x = g := by
  refine ⟨fun i => ![0,1,3] (g i),?_⟩
  funext i
  change group (![0,1,3] (g i)) = g i
  generalize g i = j
  fin_cases j <;> rfl

end LogArm
end Whittle
