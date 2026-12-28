/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Population
public import Whittle.Support.Finite

/-! # Rounding arbitrary real cut displacements on every sufficiently large size -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real
namespace Budget

theorem t_tendsto {B : ℕ → Budget} (hN : Tendsto (fun n => (B n).N) atTop atTop) :
    Tendsto (fun n => (B n).t) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).inv_tendsto_atTop

theorem floor_sizes (q : ℝ) (hq : 0 < q) (hq' : q < 1) (β : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n*q + β*√n ∧ n*q + β*√n < n := by
  have hs : Tendsto (fun n : ℕ => √n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := hs.atTop_mul_atTop₀ ((hs.const_mul_atTop hq).atTop_add (tendsto_const_nhds (x := β)))
  have h2 := hs.atTop_mul_atTop₀ ((hs.const_mul_atTop (sub_pos.mpr hq')).atTop_add
    (tendsto_const_nhds (x := -β)))
  filter_upwards [h1.eventually (eventually_ge_atTop 1),
      h2.eventually (eventually_gt_atTop 0)] with n hn hn'
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  constructor <;> nlinarith [congrArg (fun x : ℝ => x*q) hsq]

theorem floor_approach (q : ℝ) (hq : 0 < q) (hq' : q < 1) (β : ℝ) :
    ∃ B, Approaches q β B ∧
      ∀ᶠ n in atTop, (B n).N = n ∧ |(B n).beta q - β| ≤ (B n).t := by
  let a := fun n : ℕ => (n : ℝ)*q + β * √n
  let B (n : ℕ) : Budget :=
    if h : 1 ≤ a n ∧ a n < n then
      ⟨n, ⌊a n⌋₊, Nat.floor_pos.mpr h.1,
        (Nat.floor_lt (zero_le_one.trans h.1)).mpr h.2⟩
    else ⟨2, 1, by decide, by decide⟩
  have he : ∀ᶠ n in atTop, (B n).N = n ∧ |(B n).beta q - β| ≤ (B n).t := by
    filter_upwards [floor_sizes q hq hq' β] with n hn
    change 1 ≤ a n ∧ a n < n at hn
    have hp : 0 < √n := Real.sqrt_pos.mpr (lt_trans (zero_lt_one.trans_le hn.1) hn.2)
    simp only [B, dite_eq_left hn, beta, t, true_and]
    rw [div_sub' hp.ne', mul_comm (√n) β, abs_div, abs_of_pos hp, ← one_div, div_le_div_iff_of_pos_right hp]
    have hfloor := Nat.floor_le (zero_le_one.trans hn.1)
    have hceil := Nat.lt_floor_add_one (a n)
    rw [sub_sub]
    exact abs_le.mpr ⟨by change -1 ≤ (⌊a n⌋₊ : ℝ) - a n; linarith,
      by change (⌊a n⌋₊ : ℝ) - a n ≤ 1; linarith⟩
  have hN : Tendsto (fun n => (B n).N) atTop atTop :=
    tendsto_id.congr' (he.mono fun _ hn => hn.1.symm)
  refine ⟨B, ⟨hN, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩, he⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (t_tendsto hN)
    (Eventually.of_forall fun _ => norm_nonneg _) (he.mono fun n hn => by
      rw [Real.norm_eq_abs]; exact hn.2)

end Budget

theorem Proofs.quota : Support.QuotaGoal :=
  ⟨fun b => ⟨b.N_pos, b.alpha_pos, b.alpha_lt, b.t_pos, b.alpha_eq⟩, Budget.floor_approach⟩
end Whittle
