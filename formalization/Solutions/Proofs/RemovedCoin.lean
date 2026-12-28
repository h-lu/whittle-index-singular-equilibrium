/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Unmodified

/-! # Conditioning on the fresh low type and removing the newly increased trial -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Polynomial Variance
namespace Support.Coins

def removed (n h M c j : ℕ) := groups n h M (min c h) (c+j-(h+1))

def excluded (n h M c : ℕ) := mixture tau (removed n h M c 1) (removed n h M c 0)

def residual (b : Budget) (h : ℕ) :=
  randomize (h+(b.N-b.K)) tau (excluded (b.K-h-1) h (b.N-b.K))

variable {n h M c : ℕ} {b : Budget}

theorem residual_bound (hh : h < b.K) : Bounded (b.N-1) (residual b h) := by
  have hk := b.lt
  apply randomize_bound tau_mem
  intro c hc
  have he : b.K-h-1+h+(b.N-b.K) = b.N-1 := by omega
  rw [← he]
  apply mix_bound tau_mem <;> unfold removed <;> apply groups_bound <;> omega

theorem extra_change (p : ℝ) (P : ℝ[X]) (f : ℕ → ℝ) :
    avg (Trials.coin (p+d1) * P) f 0 - avg (Trials.coin p * P) f 0 =
      d1 * avg P (fun i => f (i+1)-f i) 0 := by
  rw [change,add_sub_cancel_left,avg_sub,avg_next]

theorem fresh_C (n h M c : ℕ) (f : ℕ → ℝ) :
    avg (firstC n (h+1) M (c+1)) f 0 - avg (Trials.coin pC * firstC n h M c) f 0 =
      d1 * avg (removed n h M c 1) (fun i => f (i+1)-f i) 0 := by
  unfold firstC removed
  rw [show min (c+1) (h+1) = min c h + 1 by omega,boostC,Nat.succ_sub_succ_eq_sub]
  exact extra_change ..

theorem fresh_B (n : ℕ) (hc : c ≤ h+M) (f : ℕ → ℝ) :
    avg (firstC n (h+1) M c) f 0 - avg (Trials.coin pB * firstC n h M c) f 0 =
      d1 * avg (removed n h M c 0) (fun i => f (i+1)-f i) 0 := by
  unfold firstC removed
  simp only [Nat.add_zero]
  rcases le_or_gt c h with ht|ht
  · rw [min_eq_left (by omega : c ≤ h+1),min_eq_left ht,
      Nat.sub_eq_zero_of_le (by omega : c ≤ h+1),Nat.sub_eq_zero_of_le ht,boostB n M 0 ht]
    exact extra_change ..
  · have he : Trials.coin pB * groups n h M h (c-h) =
        Trials.coin pC * groups n h M h (c-(h+1)) := by
      rw [← addB n h h (by omega : c-h ≤ M),← addC,
        show c-(h+1)+1 = c-h by omega]
    rw [min_eq_right ht.le,min_eq_right (by omega : h+1 ≤ c),boostC,he]
    exact extra_change ..

theorem comparison (n : ℕ) (hc : c ≤ h+M) (f : ℕ → ℝ) :
    (tau * avg (firstC n (h+1) M (c+1)) f 0 +
      (1-tau)*avg (firstC n (h+1) M c) f 0) - avg (firstC (n+1) h M c) f 0 =
      d1 * avg (excluded n h M c) (fun i => f (i+1)-f i) 0 := by
  rw [first_high,avg_high,excluded,avg_mix,mul_add,mul_left_comm d1 tau,
    mul_left_comm d1 (1-tau),← fresh_C,← fresh_B n hc]
  ring

theorem QN_difference (hh : h < b.K) (f : ℕ → ℝ) :
    QN b f (b.K-h-1) - QN b f (b.K-h) =
      d1 * avg (residual b h) (fun i => f (i+1)-f i) 0 := by
  rw [Nat.sub_sub,QN_below b hh,QN_below b hh.le,
    show h+1+(b.N-b.K) = h+(b.N-b.K)+1 by omega,bin_succ,bin_sub,
    residual,avg_randomize,← bin_scale]
  apply bin_congr
  intro c hc
  have he := comparison (b.K-h-1) hc f
  rw [show b.K-h-1+1 = b.K-h by omega,Nat.sub_sub] at he
  exact he

end Support.Coins
end Whittle
