/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyTrials

/-! # Actions after observing the split, with separate charges for both departures from priority -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Support Support.Boundary
namespace Family
variable {lam χ : ℝ} {b : Budget} {n k r t v : ℕ} {f : ℕ → ℝ}

theorem add_middle (lam : ℝ) (n k r t : ℕ) (ht : t ≤ k) :
    block lam n (k+1) r t = coin (1/10) * block lam n k r t := by
  unfold block
  rw [show k+1-t = k-t+1 by omega,pow_succ]
  ring

theorem add_active (lam : ℝ) (n k r t : ℕ) :
    block lam n (k+1) r (t+1) = coin (1/10+d0 lam) * block lam n k r t := by
  unfold block
  rw [Nat.succ_sub_succ_eq_sub,pow_succ]
  ring

theorem add_last (lam : ℝ) (n k r t : ℕ) :
    block lam n k (r+1) t = coin (23/30) * block lam n k r t := by
  unfold block
  rw [pow_succ]
  ring

theorem add_high (lam : ℝ) (n k r t : ℕ) :
    block lam (n+1) k r t = coin (1/5) * block lam n k r t := by
  unfold block
  rw [pow_succ]
  ring

namespace Safe
variable (s : Safe lam χ) (hf : differences (-minus χ) (plus χ) b f)
include s hf

theorem activate (hs : n+k+r = b.N) (ht : t < k) :
    avg (block lam n k r (t+1)) f 0 - avg (block lam n k r t) f 0 ∈
      Set.Icc (-(d0 lam * minus χ)) χ := by
  cases k with
  | zero => omega
  | succ k =>
    have he : t ≤ k := by omega
    rw [add_active,add_middle _ _ _ _ _ he]
    apply s.change_bound hf _ (show n+k+r < b.N by omega)
    exact block_bound s.param he

theorem increase (hs : n+k+r = b.N) (ht : t ≤ v) (hv : v ≤ k) :
    avg (block lam n k r v) f 0 - avg (block lam n k r t) f 0 ∈
      Set.Icc (-((v:ℝ)-t)) (χ * ((v:ℝ)-t)) := by
  induction v,ht using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    have hu := s.activate hf hs (show v < k by omega)
    have h' := ih (by omega)
    rw [Nat.cast_succ]
    constructor
    · linarith only [h'.1,hu.1,s.d_minus]
    · linarith only [h'.2,hu.2]

theorem compare {m l : Counts 3} (hl : Feasible b m l) :
    futureSlack lam χ f m (wCounts b m) ≤ futureSlack lam χ f m l := by
  let w := wCounts b m
  have hw : Feasible b m w := hl.1.wip_feasible
  have hm := hl.1
  rw [ValidCounts,Fin.sum_univ_three] at hm
  have hsum := hl.2.2
  have hsum' := hw.2.2
  rw [Fin.sum_univ_three] at hsum hsum'
  have h0 : l 0 ≤ w 0 := by
    rw [show w = wCounts b m from rfl,high_count]
    exact le_min (hl.2.1 _) (by omega)
  have h2 : w 2 ≤ l 2 := by
    rw [show w = wCounts b m from rfl,last_count]
    apply min_le_of_right_le
    have := hl.2.1 0
    have := hl.2.1 1
    omega
  have hr : (w 0:ℝ) + w 1 + w 2 = (l 0:ℝ) + l 1 + l 2 := by
    exact_mod_cast hsum'.trans hsum.symm
  have hr0 : (l 0:ℝ) ≤ w 0 := by exact_mod_cast h0
  have hr2 : (w 2:ℝ) ≤ l 2 := by exact_mod_cast h2
  change futureSlack lam χ f m w ≤ _
  rw [slack_block s.param hw.2.1,slack_block s.param hl.2.1,
    Nat.cast_sub (hw.2.1 0),Nat.cast_sub (hl.2.1 0)]
  rcases le_total (w 1) (l 1) with he|he
  · have H := s.increase hf hm he (hl.2.1 1)
    linarith only [H.1,hr,hr2,mul_le_mul_of_nonneg_left hr2 s.param.chi_pos.le]
  · have H := s.increase hf hm he (hw.2.1 1)
    linarith only [H.2,hr0,mul_le_mul_of_nonneg_left hr0 s.param.chi_pos.le,
      congrArg (χ * ·) hr]

end Safe
end Family
end Whittle
