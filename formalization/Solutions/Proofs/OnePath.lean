/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Cylinder
public import Solutions.Proofs.RuleGain

/-! # Existence and uniqueness of the single-arm law, and finite-horizon tests -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Trajectory Support
namespace Arm
variable {d : ℕ} {D : Arm d}

def one (hD : D.Stochastic) : Dynamics (State d) Bool :=
  ⟨fun i a j => D.P a i j, fun _ _ _ => hD.nonneg ..,fun _ _ => hD.total ..⟩

theorem one_iff (hD : D.Stochastic) (π : OnePolicy d) (x : State d) (ρ : Measure (OnePath d)) :
    OneLaw D π x ρ ↔ Follows (one hD) π (PMF.pure x) ρ := by
  constructor
  · rintro ⟨hp,hx,hs⟩
    refine follows_of_masses hp (fun i => ?_) hs
    have he : {ω : OnePath d | (ω 0).1 = i} =ᵐ[ρ] {ω | x = i} := by
      filter_upwards [hx] with ω h
      simp [h]
    rw [measureReal_congr he,PMF.pure_apply]
    by_cases hi : i = x
    · subst i; simp
    · simp [hi,Ne.symm hi]
  · intro H
    have := H.prob
    refine ⟨H.prob,?_,H.joint_mass⟩
    have hm : MeasurableSet {ω : OnePath d | (ω 0).1 = x} :=
      measurableSet_eq_fun (measurable_pi_apply _).fst measurable_const
    rw [ae_iff_prob_eq_one (measurableSet_setOfPred.mp hm), ← ENNReal.toReal_eq_one_iff]
    change ρ.real _ = 1
    rw [H.initial_mass,PMF.pure_apply_self,ENNReal.toReal_one]

theorem one_law (hD : D.Stochastic) (π : OnePolicy d) (x : State d) :
    ∃! ρ, OneLaw D π x ρ :=
  ⟨_, (one_iff hD π x _).mpr (follows _ _ _),
    fun ρ hρ => ((one_iff hD π x ρ).mp hρ).unique (follows _ _ _)⟩

end Arm

namespace Trajectory
variable {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {D : Dynamics S A} {π : Feedback S A} {ι : PMF S} {ρ : Measure (Paths S A)}

omit [MeasurableSingletonClass S] [MeasurableSingletonClass A] in
theorem Follows.const (H : Follows D π ι ρ) (n : ℕ) (c : ℝ) :
    eval ρ n (fun _ _ => c) = c := by
  have := H.prob
  simp [eval]

omit [MeasurableSingletonClass S] [MeasurableSingletonClass A] in
theorem Follows.mono (H : Follows D π ι ρ) (n : ℕ)
    {f g : Test S A} (hle : ∀ h i, f h i ≤ g h i) : eval ρ n f ≤ eval ρ n g := by
  induction n generalizing f g with
  | zero =>
    rw [H.initial,H.initial]; exact pmf_mono _ fun i _ => hle _ _
  | succ n ih =>
    rw [H.step,H.step]
    exact ih fun h i => pmf_mono _ fun a _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hle _ _) (D.pos ..)

theorem eval_integrable (ρ : Measure (Paths S A)) [IsFiniteMeasure ρ]
    (n : ℕ) (g : Test S A) : Integrable (fun ω => g (hist n ω) (ω n).1) ρ := by
  let G := fun v : Block (S × A) n => g (past n v) (last v).1
  exact (Integrable.of_finite (f := G)).comp_measurable (first_measurable n)

theorem eval_add (ρ : Measure (Paths S A)) [IsFiniteMeasure ρ]
    (n : ℕ) (f g : Test S A) :
    eval ρ n (fun h i => f h i + g h i) = eval ρ n f + eval ρ n g :=
  integral_add (eval_integrable _ _ _) (eval_integrable _ _ _)

omit [MeasurableSingletonClass S] [MeasurableSingletonClass A] in
theorem Follows.abs_obs (H : Follows D π ι ρ) (n : ℕ) (v : S → ℝ) :
    |eval ρ n (fun _ i => v i)| ≤ ‖v‖ := by
  have hb (i) : -‖v‖ ≤ v i ∧ v i ≤ ‖v‖ :=
    abs_le.mp (by simpa using norm_le_pi_norm v i)
  rw [abs_le]
  exact ⟨(H.const n (-‖v‖)).symm.trans_le (H.mono n (fun _ i => (hb i).1)),
    (H.mono n (g := fun _ _ => ‖v‖) (fun _ i => (hb i).2)).trans_eq (H.const n _)⟩

end Trajectory
end Whittle
