/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogReturnGeometry

/-! # A backward bound on the probability of failing to return -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real Support Support.Logarithmic
namespace LogArm
variable {b : Budget} {v : V 2} {x : Pop 4 b} {m : ℕ}

def penalty (m : ℕ) (d : ℝ) : ℝ := (15/16)^m * d + 336 * (1 - (15/16)^m)

theorem penalty_lower (m : ℕ) (d : ℝ) : (15/16)^m * d ≤ penalty m d := by
  have h : (15/16 : ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold penalty
  linarith

theorem penalty_step (m : ℕ) (d t : ℝ) :
    penalty m (15/16 * d + t) =
      penalty (m+1) d - (15/16)^m * 21 + (15/16)^m * t := by
  simp only [penalty,pow_succ]
  ring

theorem penalty_mean (hb : lattice b) (m : ℕ) (v : V 2) (hx : scaled x 0 < 0) :
    turn x (fun _ y => penalty m (infinityNorm (scaled y - passiveMap v))) ≤
      penalty (m+1) (infinityNorm (scaled x - v)) := by
  let k : ℝ := (15/16)^m
  let d := infinityNorm (scaled x - v)
  have h (z : Pop 4 b) (hz : group ∘ z = group ∘ x) (y : Pop 4 b) :
      penalty m (infinityNorm (scaled y - passiveMap v)) ≤
        penalty (m+1) d - k*21 + k*‖error z y‖ := by
    have ht := passive_error (x := z) (by rwa [same_scaled hz]) v y
    rw [same_scaled hz] at ht
    rw [show penalty (m+1) d - k*21 + k*‖error z y‖ =
        penalty m (15/16*d + ‖error z y‖) from (penalty_step m d _).symm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left ht (by positivity)) _
  refine (turn_mono x h).trans ?_
  rw [turn_add,turn_const,turn_smul]
  have h₁ : 0 ≤ k := by unfold k; positivity
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (turn_error hb x) h₁) _).trans_eq
    (by unfold d; ring)

theorem crossing_cost (hf : firstInside v (m+1)) (hc : cone v)
    (hx : 0 ≤ scaled x 0) (he : ¬entry threshold (scaled x)) :
    1000 ≤ penalty (m+1) (infinityNorm (scaled x - v)) := by
  apply le_trans _ (penalty_lower _ _)
  have hw : jordan (scaled x) < 0 := lt_of_not_ge fun hw => he (.inr ⟨hx,hw⟩)
  have h := mul_le_mul_of_nonneg_left (crossing_separated hc hx hw)
    (by positivity : (0:ℝ) ≤ (15/16)^m)
  have ht := first_far hf
  rw [threshold] at ht
  rw [pow_succ]
  linarith

theorem terminal_cost (hf : firstInside v 0) (he : ¬entry threshold (scaled x)) :
    1000 ≤ penalty 0 (infinityNorm (scaled x - v)) := by
  have h : infinityNorm v ≤ threshold := hf.1
  have h' : 2*threshold < infinityNorm (scaled x) := lt_of_not_ge (fun ht => he (.inl ht))
  have h₁ := inf_add (scaled x - v) v
  rw [sub_add_cancel] at h₁
  simp only [threshold,penalty,pow_zero] at *
  linarith

theorem return_bound (hb : lattice b) (P : Pop 4 b → Prop)
    (hP : ∀ z, entry threshold (scaled z) → P z)
    (hf : firstInside v m) (hs : cone v ∨ v 0 < 0 ∧ scaled x 0 < 0) :
    1000 ≤ 1000 * chance P m x + penalty m (infinityNorm (scaled x - v)) := by
  induction m generalizing x v with
  | zero =>
    by_cases he : entry threshold (scaled x)
    · rw [chance_now 0 x (fun z hz => hP z (by rwa [same_scaled hz]))]
      simp only [penalty,pow_zero]
      linarith [inf_nonneg (scaled x - v)]
    exact (terminal_cost hf he).trans (le_add_of_nonneg_left
      (mul_nonneg (by norm_num) (chance_bounds P 0 x).1))
  | succ m ih =>
    by_cases he : entry threshold (scaled x)
    · rw [chance_now _ x (fun z hz => hP z (by rwa [same_scaled hz])),mul_one]
      exact le_add_of_nonneg_right ((mul_nonneg (by positivity) (inf_nonneg _)).trans
        (penalty_lower _ _))
    rcases le_or_gt 0 (scaled x 0) with hx|hx
    · have hc := hs.resolve_right (fun hv => hv.2.not_ge hx)
      exact (crossing_cost hf hc hx he).trans (le_add_of_nonneg_left
        (mul_nonneg (by norm_num) (chance_bounds P _ x).1))
    have hc := cone_step (v := v) (hs.imp_right And.left)
    have h (z : Pop 4 b) (_ : group ∘ z = group ∘ x) (y : Pop 4 b) :
        1000 ≤ 1000 * stop (P z) (chance P m y) +
          penalty m (infinityNorm (scaled y - passiveMap v)) := by
      refine (ih (x := y) (first_next hf) (.inl hc)).trans ?_
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (by by_cases hz : P z <;> simp [hz,(chance_bounds P m y).2]) (by norm_num)) _
    have ht := (turn_const x 1000).symm.trans_le (turn_mono x h)
    rw [turn_add,turn_smul] at ht
    exact ht.trans (add_le_add_right (penalty_mean hb m v hx) _)

theorem return_chance (hb : lattice b) (P : Pop 4 b → Prop)
    (hP : ∀ z, entry threshold (scaled z) → P z)
    (hf : firstInside (scaled x) m) (hx : scaled x 0 < 0) :
    1/2 ≤ chance P m x := by
  have h := return_bound (x := x) hb P hP hf (.inr ⟨hx,hx⟩)
  rw [sub_self,penalty,show infinityNorm 0 = 0 by simp [infinityNorm]] at h
  linarith [show (0:ℝ) ≤ (15/16)^m by positivity]

end LogArm
end Whittle
