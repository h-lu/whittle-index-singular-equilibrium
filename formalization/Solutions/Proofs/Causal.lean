/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Cylinder
public import Whittle.Support.Finite

/-! # Recovering behavioral strategies and the population law (§2.1) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
theorem normalize {A : Type*} [Fintype A] (a₀ : A) (p : A → ℝ)
    (hp : ∀ x, 0 ≤ p x) (s : ℝ) (hs : ∑ a, p a = s) :
    ∃ ν : PMF A, ∀ a, p a = s * (ν a).toReal := by
  by_cases h : s = 0
  · refine ⟨PMF.pure a₀,fun a => ?_⟩
    rw [h,zero_mul]
    exact (sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).mp (hs.trans h) a (mem_univ _)
  have ht : 0 ≤ s := hs ▸ sum_nonneg (fun x _ => hp x)
  refine ⟨lawOn univ (fun x => p x / s) (fun x => div_nonneg (hp x) ht)
    (by rw [← sum_div, hs, div_self h]) (by simp),fun a => ?_⟩
  rw [lawOn_real, mul_div_cancel₀ _ h]

namespace Trajectory
variable {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]

theorem disintegrate (ρ : Measure (Paths S A)) [IsFiniteMeasure ρ] (a₀ : S → A) :
    ∃ π : Feedback S A, ∀ n h x a,
      ρ.real {ω | hist n ω = h ∧ ω n = (x,a)} =
        ρ.real {ω | hist n ω = h ∧ (ω n).1 = x} * (π h x a).toReal := by
  have hex (h : List (S × A)) (x : S) : ∃ ν : PMF A, ∀ a,
      ρ.real {ω | hist h.length ω = h ∧ ω h.length = (x,a)} =
        ρ.real {ω | hist h.length ω = h ∧ (ω h.length).1 = x} * (ν a).toReal := by
    apply normalize (a₀ x) _ (fun _ => measureReal_nonneg)
    let E := fun a => {ω : Paths S A | hist h.length ω = h ∧ ω h.length = (x,a)}
    have hd : Pairwise (Function.onFun Disjoint E) := by
      intro a b hab
      apply Set.disjoint_left.mpr
      intro ω ha hb
      exact hab (Prod.mk.inj (ha.2.symm.trans hb.2)).2
    have he : (⋃ a, E a) = {ω | hist h.length ω = h ∧ (ω h.length).1 = x} := by
      ext ω
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨a,ha⟩
        exact ⟨ha.1,congrArg Prod.fst ha.2⟩
      · rintro ⟨hl,hx⟩
        exact ⟨(ω h.length).2,hl,by rw [← hx]⟩
    rw [← he, measureReal_iUnion_fintype hd (measurable_action_eq _ h x)]
  choose π hπ using hex
  refine ⟨π,fun n h x a => ?_⟩
  by_cases hn : n = h.length
  · subst n
    exact hπ _ _ _
  have hh (ω : Paths S A) : hist n ω ≠ h :=
    fun he => hn ((length_hist n ω).symm.trans (congrArg List.length he))
  simp [hh]

end Trajectory

open Trajectory Support
namespace Arm
variable {d : ℕ} {b : Budget} {D : Arm d}

def dynamics (hD : D.Stochastic) (b : Budget) : Dynamics (Pop d b) (Move b) :=
  ⟨D.step,step_nonneg hD,step_total hD⟩

theorem population_iff (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b)
    (ρ : Measure (LabeledPath d b)) :
    PopulationProcess D π ι ρ ↔ Follows (dynamics hD b) π ι ρ := by
  constructor
  · rintro ⟨hp,he⟩
    refine ⟨hp,fun g => he 0 g,fun n g => ?_⟩
    exact (he (n+1) g).trans ((D.expect_succ π ι n g).trans
      (he n (update (dynamics hD b) π g)).symm)
  · intro H
    refine ⟨H.prob,?_⟩
    intro n
    induction n with
    | zero => exact H.initial
    | succ n ih =>
      intro g
      rw [D.expect_succ]
      exact (H.step n g).trans (ih _)

end Arm

namespace Proofs
theorem pathLaw : PathLawGoal := by
  intro d D hD b π ι
  have he := D.population_iff hD π ι
  constructor
  · exact ⟨_, (he _).mpr (follows _ _ _),
      fun ρ hρ => ((he ρ).mp hρ).unique (follows _ _ _)⟩
  intro ρ hρ n
  have H := (he ρ).mp hρ
  exact ⟨(H.action n (fun _ z => D.reward z.1 z.2)).trans (hρ.2 n
      (fun h x => ∑ a, (π h x a).toReal * D.reward x a)),H.joint_mass n⟩

theorem behavioral : BehavioralGoal := by
  intro d D hD b ι ρ
  constructor
  · rintro ⟨hp,h0,hs⟩
    obtain ⟨π,hπ⟩ := disintegrate ρ (topK Fin.val)
    refine ⟨π,(D.population_iff hD π ι ρ).mpr ?_,hπ⟩
    apply follows_of_masses hp h0
    intro n h x a y
    exact (hs n h x a y).trans (congrArg (· * D.step x a y) (hπ n h x a))
  · rintro ⟨π,hρ,hπ⟩
    have H := (D.population_iff hD π ι ρ).mp hρ
    refine ⟨H.prob,H.initial_mass,fun n h x a y => ?_⟩
    rw [hπ n h x a]
    exact H.joint_mass _ _ _ _ _

end Proofs
end Whittle
