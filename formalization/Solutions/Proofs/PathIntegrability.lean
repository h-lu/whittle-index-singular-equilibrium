/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.AverageCandidate

/-! # First moments deduced from a finite stage cost or linear growth of actions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ρ : ControlLaw d}
    {x : V d} {ν β L : ℝ}

def stage (C : Cut d) (D : Arm d) (ν : ℝ) (ρ : ControlLaw d) (n : ℕ) :=
  ∫ ω, dot (C.cost D ν) (ω n).2 ∂ρ

def realAverage (C : Cut d) (D : Arm d) (ν : ℝ) (ρ : ControlLaw d) (n : ℕ) :=
  (∑ k ∈ Finset.range n, C.stage D ν ρ k)/(n:ℝ)

structure Moments (C : Cut d) (D : Arm d) (β : ℝ) (x : V d) (ρ : ControlLaw d) : Prop where
  law : C.Admissible D β x ρ
  states : ∀ n : ℕ, Integrable (fun ω => (ω n).1) ρ
  actions : ∀ n : ℕ, Integrable (fun ω => (ω n).2) ρ

theorem Admissible.cost_nonneg (H : C.Admissible D β x ρ) (hs : C.Strict D ν) (n : ℕ) :
    0 ≤ᵐ[ρ] fun ω => dot (C.cost D ν) (ω n).2 :=
  (H.2.2 n).1.mono fun _ ha => hs.cost_nonneg ha.2

theorem Admissible.stage_nonneg (H : C.Admissible D β x ρ) (hs : C.Strict D ν) (n : ℕ) :
    0 ≤ C.stage D ν ρ n := integral_nonneg_of_ae (H.cost_nonneg hs n)

theorem Admissible.innovation_law (H : C.Admissible D β x ρ) (n : ℕ) :
    ρ.map (C.innovation D n) = C.noise D := by
  have := H.1
  exact (Decision.transitions H).marginal _

theorem Admissible.innov_int (H : C.Admissible D β x ρ) (n : ℕ) :
    Integrable (C.innovation D n) ρ := by
  have hi : Integrable id (C.noise D) := IsGaussian.integrable_id
  rw [← H.innovation_law n] at hi
  exact hi.comp_measurable (C.innovation_measurable D n)

theorem Admissible.innov_mean (H : C.Admissible D β x ρ) (n : ℕ) :
    (∫ ω, ‖C.innovation D n ω‖ ∂ρ) = C.firstNoise D := by
  rw [firstNoise,← H.innovation_law n,integral_map (C.innovation_measurable D n).aemeasurable
    continuous_norm.aestronglyMeasurable]

theorem drift_int {n : ℕ} (C : Cut d) (D : Arm d) (hx : Integrable (fun ω => (ω n).1) ρ)
    (hu : Integrable (fun ω => (ω n).2) ρ) :
    Integrable (fun ω => C.drift D (ω n).1 (ω n).2) ρ :=
  ((C.A D).toContinuousLinearMap.integrable_comp hx).add
    ((C.B D).toContinuousLinearMap.integrable_comp hu)

theorem Admissible.moments (H : C.Admissible D β x ρ)
    (he : ∀ n : ℕ, Integrable (fun ω => (ω n).1) ρ → Integrable (fun ω => (ω n).2) ρ) :
    C.Moments D β x ρ := by
  have := H.1
  have ht (n : ℕ) : Integrable (fun ω => (ω n).1) ρ := by
    induction n with
    | zero => exact (integrable_const x).congr (H.2.1.mono fun _ he => he.symm)
    | succ n ih =>
      have ha := (H.innov_int n).add (drift_int C D ih (he _ ih))
      exact ha.congr (ae_of_all _ fun ω => sub_add_cancel _ _)
  exact ⟨H,ht,fun n => he n (ht n)⟩

theorem Admissible.finite (H : C.Admissible D β x ρ) (hs : C.Strict D ν)
    (hf : ∀ n : ℕ, C.expectedCost D ν ρ n < ⊤) : C.Moments D β x ρ := by
  obtain ⟨a,ha,he⟩ := hs.coercive
  apply H.moments
  intro n _
  have hi : Integrable (fun ω => dot (C.cost D ν) (ω n).2) ρ :=
    ⟨((dot_continuous _).measurable.comp (measurable_pi_apply _).snd).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (H.cost_nonneg hs n)).mpr (hf n)⟩
  refine (hi.const_mul a⁻¹).mono' (measurable_pi_apply _).snd.aestronglyMeasurable ?_
  filter_upwards [(H.2.2 n).1] with ω hw
  rw [le_inv_mul_iff₀ ha]
  exact (he _ _ _ hw.2).1.trans (he _ _ _ hw.2).2

theorem Admissible.linear (H : C.Admissible D β x ρ)
    (hl : ∀ n : ℕ, ∀ᵐ ω ∂ρ, ‖(ω n).2‖ ≤ L*(1+‖(ω n).1‖)) : C.Moments D β x ρ := by
  have := H.1
  exact H.moments (fun n hi =>
    (((integrable_const (1:ℝ)).add hi.norm).const_mul L).mono'
      (measurable_pi_apply _).snd.aestronglyMeasurable (hl n))

namespace Moments
variable (H : C.Moments D β x ρ)
include H

theorem cost_int (ν : ℝ) (n : ℕ) : Integrable (fun ω => dot (C.cost D ν) (ω n).2) ρ := by
  simp only [dot_inner]
  exact (H.actions n).const_inner _

theorem expected (hs : C.Strict D ν) (n : ℕ) :
    C.expectedCost D ν ρ n = ENNReal.ofReal (C.stage D ν ρ n) :=
  (ofReal_integral_eq_lintegral_ofReal (H.cost_int ν n) (H.law.cost_nonneg hs n)).symm

theorem average_eq (hs : C.Strict D ν) {n : ℕ} (hn : 0 < n) :
    C.average D ν ρ n = ENNReal.ofReal (C.realAverage D ν ρ n) := by
  rw [realAverage,average,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => H.law.stage_nonneg hs i)]
  simp_rw [H.expected hs]

end Moments
end Cut
end Whittle
