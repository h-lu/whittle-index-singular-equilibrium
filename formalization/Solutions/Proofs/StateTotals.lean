/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PathTests

/-! # Bounding the total first moment along arbitrary policies -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Finset
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ρ : ControlLaw d} {g : V d → ℝ}
    {x : V d} {ν β K J B a : ℝ}

def stateSize (ρ : ControlLaw d) (n : ℕ) := meanState ρ (fun x => ‖x‖) n

theorem stateSize_nonneg (ρ : ControlLaw d) (n : ℕ) : 0 ≤ stateSize ρ n :=
  integral_nonneg fun _ => norm_nonneg _

namespace Moments
variable (H : C.Moments D β x ρ)
include H

theorem stable_int (hs : C.Stable D B) (n : ℕ) :
    Integrable (fun ω => stableNorm C D (ω n).1) ρ := by
  have he := ValueLip.extend (zero_le_one.trans hs.one) hs.lip
  refine (H.test he n).congr ?_
  filter_upwards [(H.law.2.2 n).1] with ω hω
  exact tangentExt_eq hω.1

theorem state_step (hD : D.Stochastic) (hb : C.Stable D B)
    (ha : 0 < a) (hc : ∀ i, a ≤ C.cost D ν i) (n : ℕ) :
    meanState ρ (stableNorm C D) (n+1) + stateSize ρ n ≤
      meanState ρ (stableNorm C D) n + B/a * C.stage D ν ρ n + B*C.firstNoise D := by
  have hB := zero_le_one.trans hb.one
  have h₁ := H.stable_int hb n
  have h₂ := H.stable_int hb (n+1)
  have h₃ := (H.states n).norm
  have h₄ := (H.law.innov_int n).norm
  have h₅ := H.cost_int ν n
  unfold stateSize meanState stage
  erw [← H.law.innov_mean n,← integral_const_mul,← integral_const_mul,← integral_add h₂ h₃,
    ← integral_add h₁ (h₅.const_mul (B/a)),
    ← integral_add (h₁.add (h₅.const_mul (B/a))) (h₄.const_mul B)]
  apply integral_mono_ae (h₂.add h₃) ((h₁.add (h₅.const_mul (B/a))).add (h₄.const_mul B))
  filter_upwards [(H.law.2.2 n).1,(H.law.2.2 (n+1)).1] with ω hw hw'
  have hz := (tangent d).sub_mem hw'.1 (C.drift_mem hD hw.1 (ω n).2)
  have he := hb.noisy hD hw.1 (ω n).2 hz
  rw [add_sub_cancel] at he
  refine he.trans (add_le_add_left (add_le_add_right ?_ _) _)
  have hl := mul_le_mul_of_nonneg_left (cost_lower hw.2 hc) (div_nonneg hB ha.le)
  rwa [← mul_assoc,div_mul_cancel₀ _ ha.ne'] at hl

theorem state_totals (hS : D.Standard) (hs : C.Strict D ν) :
    ∃ W P Q : ℝ, 0 ≤ W ∧ 0 ≤ P ∧ 0 ≤ Q ∧ ∀ n : ℕ,
      (∑ m ∈ range n, stateSize ρ m) ≤ W + P*C.totals D ν ρ n + Q*n := by
  obtain ⟨B,hb⟩ := C.stable hS
  obtain ⟨a,ha,hc⟩ := hs.minimum
  have hn : 0 ≤ B := zero_le_one.trans hb.one
  have hp (n) : 0 ≤ meanState ρ (stableNorm C D) n :=
    integral_nonneg fun _ => tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨_,B/a,B*C.firstNoise D,hp 0,div_nonneg hn ha.le,
    mul_nonneg hn (C.firstNoise_nonneg D),?_⟩
  intro n
  have he : meanState ρ (stableNorm C D) n + (∑ m ∈ range n, stateSize ρ m) ≤
      meanState ρ (stableNorm C D) 0 + B/a*C.totals D ν ρ n + B*C.firstNoise D*n := by
    induction n with
    | zero => simp [totals]
    | succ n ih =>
      unfold totals at *
      rw [sum_range_succ,sum_range_succ,Nat.cast_succ]
      linarith only [ih,H.state_step hS.1 hb ha hc n]
  exact (le_add_of_nonneg_left (hp _)).trans he

theorem test_bound (Hn : C.Normalized D ν β 1 K J g) (n : ℕ) :
    |meanState ρ g n| ≤ K*stateSize ρ n := by
  rw [meanState,← Real.norm_eq_abs,stateSize,meanState,← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (H.test Hn.lip n).norm ((H.states n).norm.const_mul K)
      (fun ω => (Real.norm_eq_abs _).trans_le (Hn.absolute _)))

end Moments
end Cut
end Whittle
