/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyAction

/-! # Replace one high arm by a fresh low arm, then allow at most one additional activation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Support.Boundary
namespace Family
namespace Safe
variable {lam χ : ℝ} {b : Budget} {n k r t : ℕ} {f : ℕ → ℝ}
variable (s : Safe lam χ) (hf : differences (-minus χ) (plus χ) b f)
include s hf

theorem additional (hs : n+k+r = b.N) (ht : t ≤ middle b n k)
    (ht' : middle b n k ≤ t+1) :
    priorityStep lam χ b f n k r - after lam χ b f n k r t ∈
      Set.Icc (-χ - d0 lam * minus χ) 0 := by
  unfold priorityStep
  rcases ht.eq_or_lt with he|he
  · rw [he,sub_self]
    exact ⟨by linarith [mul_pos s.param.d_pos s.minus_pos,s.param.chi_pos],le_rfl⟩
  · have htk := lt_of_lt_of_le he (min_le_left k (b.K-n))
    have H := s.activate hf hs htk
    rw [show middle b n k = t+1 by omega,after,after,Nat.cast_succ]
    constructor <;> linarith only [H.1,H.2]

omit s hf in
theorem fresh (lam χ : ℝ) (b : Budget) (f : ℕ → ℝ) (n r : ℕ) (ht : t ≤ k) :
    after lam χ b f (n+1) k r t -
      (1/4*after lam χ b f n (k+1) r t + (1-1/4)*after lam χ b f n k (r+1) t) =
        (if b.K ≤ n then (1:ℝ) else -χ) -
          a * (avg (block lam n k r t) f 1 - avg (block lam n k r t) f 0) := by
  unfold after
  rw [add_high,add_middle _ _ _ _ _ ht,add_last,avg_coin_mul,avg_coin_mul,avg_coin_mul]
  split
  · rw [show n+1-b.K = n-b.K+1 by omega,show b.K-(n+1) = b.K-n by omega,Nat.cast_succ]
    unfold a
    ring
  · rw [show b.K-n = b.K-(n+1)+1 by omega,show n+1-b.K = n-b.K by omega,Nat.cast_succ]
    unfold a
    ring

theorem marginal (hs : n+1+k+r = b.N) :
    priorityStep lam χ b f (n+1) k r -
      (1/4 * priorityStep lam χ b f n (k+1) r +
        (1-1/4)*priorityStep lam χ b f n k (r+1)) ∈ Set.Icc (-minus χ) (plus χ) := by
  let t := middle b (n+1) k
  have ht : t ≤ k := min_le_left _ _
  have H := fresh lam χ b f n r ht
  have hb : Bounded (n+k+r) (block lam n k r t) := block_bound s.param ht
  have hd := hb.diff hf (k := 0) (by omega)
  have hlo := mul_le_mul_of_nonneg_left hd.1 a_pos.le
  have hhi := mul_le_mul_of_nonneg_left hd.2 a_pos.le
  change after lam χ b f (n+1) k r t - _ ∈ _
  by_cases hn : b.K ≤ n
  · rw [ite_eq_left hn] at H
    have ht1 : middle b n (k+1) = t := by unfold t middle; omega
    have ht2 : middle b n k = t := by unfold t middle; omega
    rw [priorityStep,priorityStep,ht1,ht2,H]
    constructor
    · linarith only [minus_eq χ,hhi,s.param.chi_pos]
    · linarith only [plus_eq χ,hlo]
  · rw [ite_eq_right hn] at H
    have h1 := s.additional hf (show n+(k+1)+r = b.N by omega)
      (show t ≤ middle b n (k+1) by unfold t middle; omega) (by unfold t middle; omega)
    have h2 := s.additional hf (show n+k+(r+1) = b.N by omega)
      (show t ≤ middle b n k by unfold t middle; omega) (by unfold t middle; omega)
    have hu := mix (p := 1/4) (by norm_num) h1 h2
    constructor
    · linarith only [H,hhi,hu.2,minus_eq χ]
    · linarith only [H,hlo,hu.1,s.stable]

end Safe
end Family
end Whittle
