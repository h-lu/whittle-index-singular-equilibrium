/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinExchange

/-! # The cost of changing the number of increases by any integer amount -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Polynomial Variance
namespace Support.Coins
variable {b : Budget} {n c h k : ℕ} {f : ℕ → ℝ}

def costToGo (b : Budget) (n c h : ℕ) :=
  avg (firstC n h (b.N-n-h) c) (biasN b) 0

theorem one_increase (p : ℝ) {P : ℝ[X]} (hP : Bounded k P) (hk : k < b.N) :
    |avg (Trials.coin (p+d1) * P) (biasN b) 0 - avg (Trials.coin p * P) (biasN b) 0| ≤ 1 := by
  rw [extra_change,abs_mul,abs_of_pos d_pos]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ d_pos.le) small.le
  apply abs_le.mpr
  have he : avg P (fun i => biasN b (i+1) - biasN b i) 0 ∈ Set.Icc (-lip) lip := by
    apply hP
    intro i hi
    rw [zero_add]
    exact abs_le.mp (slope_bias b i (by omega))
  exact he

theorem costToGo_succ (hc : c ≤ b.N-n) (hh : h < b.N-n) :
    |costToGo b n c (h+1) - costToGo b n c h| ≤ 1 := by
  let M := b.N-n-(h+1)
  have he : b.N-n-h = M+1 := by unfold M; omega
  have ht : n+h+M < b.N := by unfold M; omega
  unfold costToGo firstC
  rw [he]
  rcases le_or_gt c h with hu|hu
  · rw [min_eq_left hu,min_eq_left (by omega : c ≤ h+1),
      Nat.sub_eq_zero_of_le hu,Nat.sub_eq_zero_of_le (by omega : c ≤ h+1),
      boostB n _ 0 hu,addB n h c (Nat.zero_le _)]
    exact one_increase pB (groups_bound n hu (Nat.zero_le _)) ht
  · rw [min_eq_right hu.le,min_eq_right (by omega : h+1 ≤ c),
      show c-h = c-(h+1)+1 by omega,boostC,addC]
    exact one_increase pC (groups_bound n le_rfl (by omega : c-(h+1) ≤ M)) ht

theorem discrete_lip (f : ℕ → ℝ) (N : ℕ)
    (hs : ∀ j < N, |f (j+1) - f j| ≤ 1) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    |f i - f j| ≤ |(i:ℝ)-j| := by
  have he {r s} (hr : r ≤ s) (hh : s ≤ N) : |f s - f r| ≤ (s:ℝ)-r := by
    induction s,hr using Nat.le_induction with
    | base => simp
    | succ s _ ih =>
      have hu := ih (by omega)
      rw [Nat.cast_succ,show f (s+1)-f r = f (s+1)-f s+(f s-f r) by ring]
      exact (abs_add_le ..).trans ((add_le_add (hs s hh) hu).trans_eq (by ring))
  rcases le_total i j with h|h
  · rw [abs_sub_comm,abs_sub_comm (i:ℝ)]
    exact (he h hj).trans (le_abs_self _)
  · exact (he h hi).trans (le_abs_self _)

theorem costToGo_change (hc : c ≤ b.N-n) (hh : h ≤ b.N-n) (hk : k ≤ b.N-n) :
    |costToGo b n c h - costToGo b n c k| ≤ |(h:ℝ)-k| :=
  discrete_lip _ _ (fun _ hi => costToGo_succ hc hi) hh hk

end Support.Coins
end Whittle
