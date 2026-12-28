/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CountControl
public import Solutions.Proofs.StationaryTransfer
public import Solutions.Proofs.CountLimits

/-! # A single count rule dominates every causal policy from every initial law (§2.1) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {b : Budget} {D : Arm d}
namespace Arm

def atState (D : Arm d) (π : Policy d b) (ι : Initial d b) (v : Pop d b → ℝ) (n : ℕ) :=
  D.expect π ι n (fun _ x => v x)

theorem atState_zero (D : Arm d) (π : Policy d b) (ι : Initial d b) (v : Pop d b → ℝ) :
    D.atState π ι v 0 = ∑ x, (ι x).toReal * v x := rfl

theorem atState_bound (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b)
    (v : Pop d b → ℝ) (n : ℕ) : |D.atState π ι v n| ≤ ‖v‖ := by
  have hb (x : Pop d b) : -‖v‖ ≤ v x ∧ v x ≤ ‖v‖ :=
    abs_le.mp (by simpa using norm_le_pi_norm v x)
  rw [abs_le]
  constructor
  · conv_lhs => rw [← expect_const hD π ι n (-‖v‖)]
    exact expect_mono hD π ι n fun _ x => (hb x).1
  · conv_rhs => rw [← expect_const hD π ι n ‖v‖]
    exact expect_mono hD π ι n fun _ x => (hb x).2

variable {f : Pop d b → Move b} {g h : Pop d b → ℝ}
namespace BellmanBounds

theorem gain_le (hb : D.BellmanBounds f g h) (hD : D.Stochastic)
    (π : Policy d b) (ι : Initial d b) (n : ℕ) :
    D.atState π ι g n ≤ D.atState π ι g 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    apply le_trans _ ih
    rw [atState, expect_succ]
    exact expect_mono hD π ι n fun u x => pmf_le _ fun a _ => (hb.2.2 x a).1

theorem one_step (hb : D.BellmanBounds f g h) (hD : D.Stochastic)
    (π : Policy d b) (ι : Initial d b) (n : ℕ) :
    D.meanReward π ι n ≤ D.atState π ι g 0 +
      (D.atState π ι h n - D.atState π ι h (n+1)) := by
  apply le_trans _ (add_le_add_left (hb.gain_le hD π ι n) _)
  rw [← sub_le_iff_le_add']
  simp only [meanReward, atState, expect_succ, ← expect_sub]
  apply expect_mono hD
  intro u x
  rw [← pmf_const (π u x) (g x), ← pmf_const (π u x) (h x),
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [(hb.2.2 x a).2]) ENNReal.toReal_nonneg

theorem finite_sum (hb : D.BellmanBounds f g h) (hD : D.Stochastic)
    (π : Policy d b) (ι : Initial d b) (n : ℕ) :
    ∑ k ∈ range n, D.meanReward π ι k ≤ n * D.atState π ι g 0 + (‖h‖ + ‖h‖) := by
  refine (sum_le_sum (s := range n) fun k _ => hb.one_step hD π ι k).trans ?_
  rw [sum_add_distrib, sum_range_sub' (D.atState π ι h), sum_const, card_range, nsmul_eq_mul]
  linarith [(abs_le.mp (atState_bound hD π ι h n)).1, (abs_le.mp (atState_bound hD π ι h 0)).2]

theorem upper_bound (hb : D.BellmanBounds f g h) (hD : D.Stochastic)
    (π : Policy d b) (ι : Initial d b) : D.upper π ι ≤ ∑ x, (ι x).toReal * g x := by
  obtain ⟨k,hk,ht⟩ := cesaro_subseq hD π ι (r := D.upper π ι) (by simp)
  have he : Tendsto (fun n => D.atState π ι g 0 + (‖h‖ + ‖h‖) / k n) atTop
      (𝓝 (D.atState π ι g 0)) := by
    simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := ‖h‖ + ‖h‖) |>.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk.tendsto_atTop)).const_add (D.atState π ι g 0)
  refine le_of_tendsto_of_tendsto ht he ?_
  filter_upwards [hk.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn
  refine (div_le_div_of_nonneg_right (hb.finite_sum hD π ι (k n)) (Nat.cast_nonneg _)).trans_eq ?_
  rw [add_div, mul_div_cancel_left₀ _ (by positivity : (k n : ℝ) ≠ 0)]

theorem attained (hb : D.BellmanBounds f g h) (hD : D.Stochastic) (ι : Initial d b) :
    Tendsto (D.cesaro (deterministic f) ι) atTop (𝓝 (∑ x, (ι x).toReal * g x)) := by
  rw [chain_cesaro hD]
  apply (chain hD f).mix_limit (h := h) _ (funext hb.1)
  ext x
  change D.reward x (f x) = g x + (h x - ∑ y, D.step x (f x) y * h y)
  linarith [hb.2.1 x]

theorem hard_limit (hb : D.BellmanBounds f g h) (hD : D.Stochastic) (ι : Initial d b) :
    Tendsto (D.cesaro (deterministic f) ι) atTop (𝓝 (D.hard b ι)) := by
  have he : D.upper (deterministic f) ι = ∑ x, (ι x).toReal * g x :=
    (hb.attained hD ι).limsup_eq
  rw [hard_eq_of_max (deterministic f) ι (fun π => (hb.upper_bound hD π ι).trans_eq he.symm), he]
  exact hb.attained hD ι

end BellmanBounds
end Arm

theorem Proofs.finiteMDP : Support.FiniteMDPGoal := by
  intro d D hD b
  obtain ⟨f,u,g,h,hf,hb⟩ := Arm.count_bounds hD b
  refine ⟨f,u,hf,fun ι => ⟨hb.hard_limit hD ι,
    fun π => ⟨Arm.lower_le_upper hD π ι, Arm.upper_le_hard hD π ι⟩,?_⟩⟩
  obtain ⟨_,ρ,_,_,hs,hr⟩ := (Proofs.countLimits d D hD b (deterministic f) ι).2
    (D.upper (deterministic f) ι) (by simp)
  exact ⟨ρ,hs,(hr.trans (hb.hard_limit hD ι).limsup_eq).symm⟩

end Whittle
