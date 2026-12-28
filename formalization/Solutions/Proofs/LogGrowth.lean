/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogClock

/-! # Growth and exit via the two Jordan coordinates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real Support Support.Logarithmic
namespace LogArm
variable {b : Budget} {r : ℝ} {x : Pop 4 b}

/-- The positive phase monitors both coordinates. The exit phase monitors minus W. -/
def score (up : Bool) (v : V 2) :=
  if up then min (v 0) (jordan v) else -jordan v

def finish (r : ℝ) (up : Bool) (x : Pop 4 b) :=
  hit r x ∨ (up = false ∧ scaled x 0 < 0)

theorem score_bound (up : Bool) (x : Pop 4 b) : score up (scaled x) ≤ √b.N := by
  refine le_trans ?_ (inf_scaled x)
  cases up
  · exact (neg_le_abs _).trans (inf_jordan _)
  · exact (min_le_left _ _).trans ((le_abs_self _).trans (inf_bounds _).1)

theorem score_grows {up : Bool} (hx : 0 ≤ scaled x 0) (hn : ¬hit r x)
    (hs : 0 < score up (scaled x)) (y : Pop 4 b) :
    9/8 * score up (scaled x) ≤ score up (scaled y) + ‖error x y‖ := by
  have h₀ := (abs_le.mp (abs_coord (error x y) 0)).1
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((inf_jordan (error x y)).trans (inf_norm _))
  obtain ⟨hx',hw'⟩ := jordan_step hn hx y
  cases up
  · simp only [score,Bool.false_eq_true,↓reduceIte] at *
    linarith
  · simp only [score,↓reduceIte] at hs ⊢
    obtain ⟨_,hw⟩ := lt_min_iff.mp hs
    rw [← min_add_add_right,le_min_iff]
    have h := min_le_left (scaled x 0) (jordan (scaled x))
    have h' := min_le_right (scaled x 0) (jordan (scaled x))
    constructor <;> linarith

theorem score_fixed {up : Bool} {z : Pop 4 b} (hz : group ∘ z = group ∘ x)
    (hx : 0 ≤ scaled x 0) (hs : 0 < score up (scaled x)) (y : Pop 4 b)
    (a : ℝ) (m : ℕ) (r : ℝ)
    (ih : min (9/8*a) (score up (scaled y)) ≤
      9/8*a * chance (finish r up) m y + 168 + √b.N / (9/8)^m) :
    9/8 * min a (score up (scaled x)) ≤
      9/8*a * stop (finish r up z) (chance (finish r up) m y) +
        (168 + √b.N / (9/8)^m) + ‖error z y‖ := by
  have he : 9/8 * min a (score up (scaled x)) ≤ 9/8*a :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  by_cases hf : finish r up z
  · rw [stop_yes hf,mul_one]
    exact he.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (norm_nonneg _)))
  rw [stop_no hf]
  have hg := score_grows (up := up) (x := z) (r := r)
    (by rwa [same_scaled hz]) (fun h => hf (.inl h)) (by rwa [same_scaled hz]) y
  rw [same_scaled hz] at hg
  have he' := (mul_le_mul_of_nonneg_left (min_le_right a (score up (scaled x)))
    (show (0:ℝ) ≤ 9/8 by norm_num)).trans hg
  have h₁ : 9/8 * min a (score up (scaled x)) ≤
      min (9/8*a) (score up (scaled y)) + ‖error z y‖ := by
    rw [← min_add_add_right,le_min_iff]
    exact ⟨he.trans (le_add_of_nonneg_right (norm_nonneg _)),he'⟩
  linarith

theorem growth_bound (hb : lattice b) (up : Bool) (r : ℝ) (m : ℕ) {a : ℝ} (ha : 0 < a)
    (x : Pop 4 b) :
    min a (score up (scaled x)) ≤
      a * chance (finish r up) m x + 168 + √b.N / (9/8)^m := by
  induction m generalizing a x with
  | zero =>
    rw [pow_zero,div_one]
    exact (min_le_right _ _).trans ((score_bound up x).trans (le_add_of_nonneg_left
      (add_nonneg (mul_nonneg ha.le (chance_bounds _ _ _).1) (by norm_num))))
  | succ m ih =>
    have ht := (chance_bounds (finish r up) (m+1) x).1
    by_cases hs : 0 < score up (scaled x)
    swap
    · exact (min_le_right _ _).trans ((le_of_not_gt hs).trans (by positivity))
    by_cases hx : 0 ≤ scaled x 0
    swap
    · have hu : up = false := by
        cases up
        · rfl
        · exact (hx (lt_min_iff.mp hs).1.le).elim
      rw [chance_now (P := finish r up) _ x (fun z hz => Or.inr ⟨hu,by rw [same_scaled hz]; exact lt_of_not_ge hx⟩),
        mul_one]
      linarith [min_le_left a (score up (scaled x)),show 0 ≤ √b.N / (9/8)^(m+1) by positivity]
    have h := turn_mono x (fun z hz y => score_fixed hz hx hs y a m r (ih (by positivity) y))
    rw [turn_const,turn_add,turn_add,turn_smul,turn_const] at h
    rw [chance,pow_succ,← div_div]
    linarith [turn_error hb x]

theorem growth_chance (hb : lattice b) (up : Bool) (r : ℝ)
    (hs : threshold ≤ score up (scaled x)) :
    1/2 ≤ chance (finish r up) (horizon b) x := by
  have h := growth_bound hb up r (horizon b) threshold_pos x
  rw [min_eq_left hs,threshold] at h
  linarith [horizon_growth b]

end LogArm
end Whittle
