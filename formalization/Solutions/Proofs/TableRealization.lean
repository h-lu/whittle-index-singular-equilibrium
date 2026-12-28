/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TimedChain

/-! # Projecting the timed occupation to an invariant law of the timer and counts -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Timed
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {r : ℝ} {h : ℕ} {T : Table d}
    {A : Action d b h}

def weight (C : Cut d) (D : Arm d) (b : Budget) (r : ℝ) (h : ℕ) (T : Table d)
    (z w : Obs d) : ℝ :=
  if after C b r h z.1 z.2 = w.1 then D.countStep z.2 (T z.1 z.2) w.2 else 0

theorem image (C : Cut d) (hD : D.Stochastic) (r : ℝ) (ha : Lifts T A) (z) (w : Obs d) :
    (chain C hD r A).T (fun y => if obs y = w then 1 else 0) z =
      weight C D b r h T (obs z) w := by
  rcases w with ⟨k,m⟩
  rw [apply]
  have he : weight C D b r h T (obs z) (k,m) =
      if (next C r z).val = k then D.countStep (counts z.2) (activeCounts z.2 (A z)) m else 0 := by
    rw [ha]; rfl
  rw [he,← D.count_image]
  by_cases hk : (next C r z).val = k <;> simp [obs,hk,mul_ite]

theorem project (hD : D.Stochastic) (ha : Lifts T A) {p : State d b h → ℝ}
    (hp : (chain C hD r A).Balanced p) :
    ∃ ρ, TimedInvariant C D b r h T ρ ∧
      (∫ z, countReward D b z.2 (T z.1 z.2) ∂ρ.toMeasure) = ∑ z, p z * reward D A z := by
  obtain ⟨ρ,hρ,he⟩ := image_prob p hp.1 hp.2.1 obs (carrier d b h) obs_mem
  refine ⟨ρ,⟨fun _ hz => mem_carrier.mp (hρ hz),?_⟩,?_⟩
  · intro k m
    let w : Obs d := (k,m)
    let g := fun z : Obs d => if z = w then (1:ℝ) else 0
    have hv : (ρ w).toReal = ∑ z, p z*g (obs z) := by
      rw [← he g]
      by_cases hw : w ∈ carrier d b h
      · simp [g,mul_ite,hw]
      · simp [g,mul_ite,hw,hρ.zero hw]
    change (ρ w).toReal = ∑' z, (ρ z).toReal * weight C D b r h T z w
    rw [hv,← hp.2.2 (fun z => g (obs z)),hρ.tsum (fun z => weight C D b r h T z w),he]
    exact sum_congr rfl fun z _ => congrArg (p z * ·) (image C hD r ha z w)
  · rw [hρ.real,he]
    apply sum_congr rfl
    intro z _
    rw [reward,Grouped.reward_eq,ha]
    rfl

end Timed

theorem Proofs.tableRealization : TableRealizationGoal := by
  intro d D C hS _ b σ r h T hh H
  obtain ⟨A,ha⟩ := Timed.exists_lift H
  refine ⟨Timed.policy C r hh A,Timed.implements H ha hh,Timed.uses ha C r hh,?_⟩
  intro ι
  obtain ⟨p,hp,he⟩ := Timed.occupation C hS.1 r hh A ι
  obtain ⟨ρ,hρ,hr⟩ := Timed.project hS.1 ha hp
  exact ⟨ρ,hρ,by rw [hr]; exact he⟩

end Whittle
