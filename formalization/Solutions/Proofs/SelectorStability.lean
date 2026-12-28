/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ControlDrift

/-! # Moment control along every measurable minimizing policy -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {g L : V d → ℝ}
    {ν β K J M r : ℝ} {ρ : ControlLaw d} {x : V d}

namespace StableControl
variable (H : C.StableControl D ν β J g L M r)
include H

theorem extended : ValueLip (tangentExt L) M := ValueLip.extend H.pos.le H.lip

theorem moments (h : C.Admissible D β x ρ) (hm : C.Minimizing D ν J g ρ) :
    C.Moments D β x ρ := by
  apply h.linear (L := M)
  intro n
  filter_upwards [(h.2.2 n).1,hm n] with ω hw he
  have hb := (H.step _ hw.1 _ hw.2 0 le_rfl (by rw [he,add_zero])).2
  rw [add_zero] at hb
  exact (norm_le_l1 _).trans hb

theorem mean_step (hD : D.Stochastic) (h : C.Moments D β x ρ)
    (hm : C.Minimizing D ν J g ρ) (n : ℕ) :
    meanState ρ (tangentExt L) (n+1) ≤
      r * meanState ρ (tangentExt L) n + M*(1+C.firstNoise D) := by
  have := h.law.1
  have hi := H.extended
  let A := M*(1+C.firstNoise D)
  have he : meanState ρ (tangentExt L) (n+1) ≤
      ∫ ω, r*tangentExt L (ω n).1 + A ∂ρ := by
    rw [h.next_mean hi]
    apply integral_mono_ae (h.output hi _) (((h.test hi _).const_mul _).add (integrable_const _))
    filter_upwards [(h.law.2.2 n).1,hm n] with ω hw he
    have hb := (H.step _ hw.1 _ hw.2 0 le_rfl (by rw [he,add_zero])).1
    have ht := (le_abs_self _).trans
      (hi.smooth_error C D (C.drift D (ω n).1 (ω n).2))
    rw [tangentExt_eq (C.drift_mem hD hw.1 _)] at ht
    change C.smooth D (tangentExt L) (C.drift D (ω n).1 (ω n).2) ≤ r*tangentExt L (ω n).1 + A
    rw [tangentExt_eq hw.1]
    unfold A firstNoise
    linarith only [ht,hb]
  rw [integral_add ((h.test hi n).const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at he
  exact he

theorem bounded_states (hD : D.Stochastic) (h : C.Moments D β x ρ)
    (hm : C.Minimizing D ν J g ρ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ n, stateSize ρ n ≤ S := by
  have := h.law.1
  have hr := H.rate
  have hM := H.pos
  have ht := sub_pos.mpr H.lt
  let f := tangentExt L
  let A := max |f x| (M*(1+C.firstNoise D)/(1-r))
  have ha : 0 ≤ A := (abs_nonneg _).trans (le_max_left _ _)
  have hb : M*(1+C.firstNoise D) ≤ A*(1-r) := (div_le_iff₀ ht).mp (le_max_right _ _)
  have hu (n : ℕ) : meanState ρ f n ≤ A := by
    induction n with
    | zero => rw [h.law.mean_zero]; exact (le_abs_self _).trans (le_max_left _ _)
    | succ n ih =>
      refine (H.mean_step hD h hm n).trans ?_
      change r*meanState ρ f n + _ ≤ A
      linarith only [hb,mul_le_mul_of_nonneg_left ih hr.le]
  refine ⟨M*A,by positivity,?_⟩
  intro n
  have hl : stateSize ρ n ≤ M*meanState ρ f n := by
    unfold meanState stateSize
    rw [← integral_const_mul]
    apply integral_mono_ae (h.states n).norm ((h.test H.extended n).const_mul M)
    filter_upwards [(h.law.2.2 n).1] with ω hw
    have he := (div_le_iff₀ hM).mp (H.lower _ hw.1)
    change ‖(ω n).1‖ ≤ M*tangentExt L (ω n).1
    rw [tangentExt_eq hw.1]
    linarith
  exact hl.trans (mul_le_mul_of_nonneg_left (hu n) hM.le)

end StableControl
end Cut
end Whittle
