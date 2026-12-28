/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TimeCost
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Upper expected reward and lower expected slack, without convergence of either average -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Arm
variable {d : ℕ} {D : Arm d} {b : Budget} {ν : ℝ} {c : Pop d b → Move b → ℝ}

theorem expect_abs (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b) (n : ℕ)
    {g : Past d b → Pop d b → ℝ} {M : ℝ} (h : ∀ l x, |g l x| ≤ M) :
    |D.expect π ι n g| ≤ M := by
  apply abs_le.mpr
  constructor
  · exact (expect_const hD π ι n (-M)).symm.trans_le
      (expect_mono hD π ι n fun l x => (abs_le.mp (h l x)).1)
  · exact (expect_mono hD π ι n fun l x => (abs_le.mp (h l x)).2).trans_eq
      (expect_const hD π ι n M)

theorem timeCost_bounded (hD : D.Stochastic) (c : Pop d b → Move b → ℝ) (π : Policy d b)
    (ι : Initial d b) : IsBoundedUnder (· ≤ ·) atTop (D.timeCost c π ι) ∧
      IsBoundedUnder (· ≥ ·) atTop (D.timeCost c π ι) := by
  let g := fun p : Pop d b × Move b => c p.1 p.2
  have hc (x : Pop d b) (a : Move b) : |c x a| ≤ ‖g‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm g (x,a))
  have h : ∀ᶠ n in atTop, |D.timeCost c π ι n| ≤ ‖g‖ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [timeCost,abs_div,Nat.abs_cast]
    apply (div_le_iff₀ (by positivity)).mpr
    refine (abs_sum_le_sum_abs ..).trans ?_
    conv_rhs => rw [mul_comm,← nsmul_eq_mul,← card_range n,← sum_const]
    refine sum_le_sum fun k _ => expect_abs hD π ι k fun l x => ?_
    exact abs_le.mpr ⟨le_pmf _ fun a _ => (abs_le.mp (hc x a)).1,
      pmf_le _ fun a _ => (abs_le.mp (hc x a)).2⟩
  exact ⟨isBoundedUnder_of_eventually_le (h.mono fun _ e => (abs_le.mp e).2),
    isBoundedUnder_of_eventually_ge (h.mono fun _ e => (abs_le.mp e).1)⟩

theorem terminal_vanishes (hD : D.Stochastic) (ν : ℝ) (π : Policy d b) (ι : Initial d b) :
    Tendsto (fun n : ℕ => (D.terminal ν π ι n - D.terminal ν π ι 0) / n) atTop (𝓝 0) := by
  let g := fun x : Pop d b => dot (proportions b (counts x)) (D.gh ν).2
  have h (n : ℕ) : |D.terminal ν π ι n| ≤ ‖g‖ :=
    expect_abs hD π ι n (g := fun _ x => g x) fun _ x =>
      (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm g x)
  apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := ‖g‖ + ‖g‖)).div_atTop
    tendsto_natCast_atTop_atTop)
  exact Eventually.of_forall fun n => by
    rw [Real.norm_eq_abs,abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (h n) (h 0)))
      (Nat.cast_nonneg _)

theorem IsSlack.limit (hc : D.IsSlack ν c) (hD : D.Stochastic)
    (π : Policy d b) (ι : Initial d b) :
    liminf (D.timeCost c π ι) atTop =
      b.N * ((D.gh ν).1 + ν*b.alpha - D.upper π ι) := by
  let e := fun n : ℕ => (D.terminal ν π ι n - D.terminal ν π ι 0) / n
  have he : Tendsto e atTop (𝓝 0) := terminal_vanishes hD ν π ι
  obtain ⟨hu,hl⟩ := cesaro_bounded hD π ι
  have ht : limsup (D.cesaro π ι + e) atTop = D.upper π ι := by
    have h₁ := le_limsup_add hu hl.isCoboundedUnder_le he.isBoundedUnder_le he.isBoundedUnder_ge
    have h₂ := limsup_add_le hl hu he.isBoundedUnder_ge.isCoboundedUnder_le he.isBoundedUnder_le
    rw [he.liminf_eq,add_zero] at h₁
    rw [he.limsup_eq,add_zero] at h₂
    exact le_antisymm h₂ h₁
  let F := fun z : ℝ => b.N * ((D.gh ν).1 + ν*b.alpha - z)
  have hF : Antitone F := fun _ _ h => mul_le_mul_of_nonneg_left
    (sub_le_sub_left h _) b.N_real.le
  rw [← ht]
  refine (liminf_congr ?_).trans (hF.map_limsup_of_continuousAt (D.cesaro π ι + e)
    (by unfold F; fun_prop) (isBoundedUnder_le_add hu he.isBoundedUnder_le)
    (isBoundedUnder_ge_add hl he.isBoundedUnder_ge).isCoboundedUnder_le).symm
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact hc.time hD π ι hn

end Arm
end Whittle
