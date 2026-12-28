/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.MixedRule
public import Solutions.Proofs.Tally

/-! # Realization of the single-arm frequencies almost surely from every start -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Trajectory

namespace Trajectory
variable {S A : Type*}
theorem tally_sum (L : S → A → S → ℝ) (n : ℕ) (ω : Paths S A) :
    tally L (hist n ω) (ω n).1 = ∑ k ∈ range n, L (ω k).1 (ω k).2 (ω (k+1)).1 := by
  induction n with
  | zero => simp [hist,tally]
  | succ n ih => rw [hist_succ,tally,ih,sum_range_succ]

theorem endpoint [Fintype S] (v : S → ℝ) (u : ℕ → S) :
    Tendsto (fun n : ℕ => (v (u 0) - v (u n)) / n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    ((tendsto_const_nhds (x := ‖v‖ + ‖v‖)).div_atTop tendsto_natCast_atTop_atTop)
  rw [norm_div,Real.norm_natCast]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))) (Nat.cast_nonneg _)

end Trajectory

namespace Arm
variable {d : ℕ} {D : Arm d} {α : ℝ} {z : Occupation d}
    {σ : OneRule d} {ρ : Measure (OnePath d)} {x : State d}

theorem sample_average (hD : D.Stochastic) (hR : D.Recurrent)
    (hz : D.feasibleLP α z) (hσ : Implements z σ)
    (hρ : OneLaw D (fun _ => σ) x ρ) (r : State d → Bool → ℝ) :
    ∀ᵐ ω ∂ρ, Tendsto (fun n : ℕ => (∑ k ∈ range n, r (ω k).1 (ω k).2) / n) atTop
      (𝓝 (∑ j, ∑ a, z j a * r j a)) := by
  let g := ∑ j, ∑ a, z j a * r j a
  obtain ⟨h,he⟩ := mixed_poisson hD hR hz hσ r
  let L := fun i a j => r i a + h j - (g + h i)
  have h0 (i : State d) : (one hD).cond i (σ i) (L i) = 0 := by
    have hp (a : Bool) : ∑ j, D.P a i j * L i a j =
        r i a + (∑ j, D.P a i j * h j) - (g + h i) := by
      simp only [L,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,hD.total,one_mul]
    have hh := he i
    rw [mixed_test] at hh
    change (∑ a, (σ i a).toReal * ∑ j, D.P a i j * L i a j) = 0
    simp only [hp,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib, ← sum_mul,pmf_total,one_mul]
    unfold g
    linarith
  have hh := ((one_iff hD _ x ρ).mp hρ).strong_law (L := L) (fun _ => h0)
  filter_upwards [hh] with ω hω
  let u := fun k => (ω k).1
  have ht := (hω.add (endpoint h u)).add_const g
  rw [zero_add,zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [tally_sum]
  have ht' (k) : L (ω k).1 (ω k).2 (ω (k+1)).1 =
      r (ω k).1 (ω k).2 - (h (u k) - h (u (k+1))) - g := by
    unfold L u
    ring
  simp_rw [ht']
  rw [sum_sub_distrib,sum_sub_distrib,sum_range_sub' (fun k => h (u k)),sum_const,card_range,
    nsmul_eq_mul]
  field_simp
  ring

theorem sample_frequency (hD : D.Stochastic) (hR : D.Recurrent)
    (hz : D.feasibleLP α z) (hσ : Implements z σ)
    (hρ : OneLaw D (fun _ => σ) x ρ) :
    ∀ᵐ ω ∂ρ, ∀ i a, Tendsto (fun n => oneFrequency ω n i a) atTop (𝓝 (z i a)) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun a => ?_
  let r := fun j b => if (j,b) = (i,a) then (1:ℝ) else 0
  have hr : ∑ j, ∑ b, z j b * r j b = z i a := by
    simp [r,mul_ite,ite_and]
  have ht := sample_average hD hR hz hσ hρ r
  rw [hr] at ht
  filter_upwards [ht] with ω h
  exact h.congr' (Eventually.of_forall fun n => by simp [oneFrequency,r,-Prod.mk.injEq])

end Arm
end Whittle
