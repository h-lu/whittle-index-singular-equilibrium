/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ProjectionLaw

/-! # Priority rules with randomized ties and stationary reward representation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {D : Arm d} {b : Budget} {rank : State d → ℕ}

namespace Arm

theorem priority_transfer (hD : D.Stochastic) (hr : Function.Injective rank) (ι : Initial d b) :
    ∃ p, D.Invariant b rank p ∧
      Tendsto (D.cesaro (priority rank) ι) atTop
        (𝓝 (∫ m, countReward D b m (byRank b rank m) ∂p.toMeasure)) := by
  obtain ⟨w,hw,ht⟩ := stationary_reward hD (topK rank) ι
  obtain ⟨p,hp,he⟩ := invariant_of_balanced hD (topK_counts rank hr) hw
  refine ⟨p,hp,?_⟩
  rw [he]
  simp_rw [Grouped.reward_eq, topK_counts rank hr] at ht
  exact ht

theorem invariant_exists (hD : D.Stochastic) (b : Budget) (hr : Function.Injective rank) :
    ∃ p, D.Invariant b rank p := by
  let i : State d := ⟨0,hD.1⟩
  obtain ⟨p,hp,_⟩ := priority_transfer hD hr (b := b) (PMF.pure (fun _ => i))
  exact ⟨p,hp⟩

theorem priority_test_eq (D : Arm d) (hr : Function.Injective rank)
    {π : Policy d b} (hπ : Respects rank π) (ι : Initial d b) (n : ℕ) (g : Counts d → ℝ) :
    D.expect π ι n (fun _ x => g (counts x)) =
      D.expect (priority rank) ι n (fun _ x => g (counts x)) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    let f (m : Counts d) := ∑' k, D.countStep m (byRank b rank m) k * g k
    have he {σ : Policy d b} (hσ : Respects rank σ) :
        D.expect σ ι (n+1) (fun _ x => g (counts x)) =
        D.expect σ ι n (fun _ x => f (counts x)) := by
      rw [expect_succ]
      congr 1
      funext h x
      refine (pmf_congr (σ h x) (g := fun _ => f (counts x)) ?_).trans (pmf_const _ _)
      intro a ha
      rw [step_test, active_eq_of_order rank hr (hσ h x a ha)]
    exact (he hπ).trans ((ih f).trans (he (priority_respects rank)).symm)

theorem priority_mean (D : Arm d) (hr : Function.Injective rank)
    {π : Policy d b} (hπ : Respects rank π) (ι : Initial d b) (n : ℕ) :
    D.meanReward π ι n =
      D.expect π ι n (fun _ x => countReward D b (counts x) (byRank b rank (counts x))) := by
  unfold meanReward
  congr 1
  funext h x
  refine (pmf_congr (π h x) (g := fun _ => countReward D b (counts x)
    (byRank b rank (counts x))) ?_).trans (pmf_const _ _)
  intro a ha
  rw [Grouped.reward_eq, active_eq_of_order rank hr (hπ h x a ha)]

theorem priority_cesaro (hD : D.Stochastic) (hr : Function.Injective rank)
    {π : Policy d b} (hπ : Respects rank π) (ι : Initial d b) :
    Tendsto (D.cesaro π ι) atTop (𝓝 (D.orderValue rank b ι)) := by
  obtain ⟨p,_,ht⟩ := priority_transfer hD hr ι
  have he : D.cesaro π ι = D.cesaro (priority rank) ι := by
    ext n
    unfold cesaro
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [D.priority_mean hr hπ, D.priority_mean hr (priority_respects rank)]
    exact D.priority_test_eq hr hπ ι k (fun m => countReward D b m (byRank b rank m))
  rw [he, orderValue, upper, ht.limsup_eq]
  exact ht

end Arm

theorem Proofs.stationaryTransfer : Support.StationaryTransferGoal := by
  intro d D hD b rank hr ι
  obtain ⟨p,hp,ht⟩ := Arm.priority_transfer hD hr ι
  exact ⟨p,hp,ht.limsup_eq⟩

theorem Proofs.priorityLaw : Support.PriorityLawGoal := by
  intro d D hD b rank hr
  exact ⟨priority_respects rank, Arm.invariant_exists hD b hr, fun _ hπ =>
    ⟨fun _ _ _ ha => active_eq_of_order rank hr (hπ _ _ _ ha),
     fun ι => ⟨Arm.priority_cesaro hD hr hπ ι, D.priority_test_eq hr hπ ι⟩⟩⟩

end Whittle
