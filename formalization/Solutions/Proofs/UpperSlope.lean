/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OptimalEquation

/-! # Vanishing upper linear growth along integer rays -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

/-- Upper growth at most ε n plus a constant, for every positive ε. -/
def UpperSlopeZero (f : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ n : ℕ, f n ≤ M + ε*n

namespace UpperSlopeZero
variable {f g : ℕ → ℝ} {a : ℝ}

theorem const (a : ℝ) : UpperSlopeZero (fun _ => a) :=
  fun _ h => ⟨a,fun _ => le_add_of_nonneg_right (by positivity)⟩

theorem mono (hf : UpperSlopeZero f) (h : ∀ n, g n ≤ f n) : UpperSlopeZero g := by
  intro ε hε
  obtain ⟨M,hM⟩ := hf ε hε
  exact ⟨M,fun n => (h n).trans (hM n)⟩

theorem add (hf : UpperSlopeZero f) (hg : UpperSlopeZero g) :
    UpperSlopeZero (fun n => f n + g n) := by
  intro ε hε
  obtain ⟨M,hM⟩ := hf (ε/2) (half_pos hε)
  obtain ⟨L,hL⟩ := hg (ε/2) (half_pos hε)
  exact ⟨M+L,fun n => by linarith [hM n,hL n]⟩

theorem scale (hf : UpperSlopeZero f) (ha : 0 ≤ a) : UpperSlopeZero (fun n => a*f n) := by
  rcases ha.eq_or_lt with h|h
  · simpa only [← h,zero_mul] using const 0
  intro ε hε
  obtain ⟨M,hM⟩ := hf (ε/a) (div_pos hε h)
  refine ⟨a*M,fun n => (mul_le_mul_of_nonneg_left (hM n) ha).trans_eq ?_⟩
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ h.ne']

theorem abs_slope (hf : UpperSlopeZero (fun n => |(n:ℝ) * a|)) : a = 0 := by
  by_contra hn
  have ha := abs_pos.mpr hn
  obtain ⟨M,hM⟩ := hf (|a|/2) (half_pos ha)
  obtain ⟨n,hn⟩ := exists_nat_gt (M/(|a|/2))
  have h := hM n
  simp only [abs_mul,Nat.abs_cast] at h
  linarith [(div_lt_iff₀ (half_pos ha)).mp hn]
end UpperSlopeZero

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K J B : ℝ}
    {g : V d → ℝ} {x : V d} {y : ℕ → V d}

theorem Candidate.negative_slope (H : C.Candidate D ν β K J g)
    (hy : ∀ n, y n ∈ tangent d) (hB : 0 < B) (hb : ∀ n, ‖y n‖ ≤ B*(1+n)) :
    UpperSlopeZero (fun n => -g (y n)) := by
  intro ε hε
  obtain ⟨M,_,hM⟩ := H.lower (ε/B) (div_pos hε hB)
  refine ⟨M+ε,fun n => ?_⟩
  have hm := mul_le_mul_of_nonneg_left (hb n) (div_nonneg hε.le hB.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hB.ne'] at hm
  linarith only [hm,hM _ (hy n)]

theorem Candidate.ray_lower (H : C.Candidate D ν β K J g) (hx : x ∈ tangent d) :
    UpperSlopeZero (fun n => -g ((n:ℝ) • x)) := by
  refine H.negative_slope (fun _ => (tangent d).smul_mem _ hx)
    (show 0 < 1+‖x‖ by positivity) (fun n => ?_)
  rw [norm_smul,Real.norm_eq_abs,Nat.abs_cast]
  linarith [norm_nonneg x, Nat.cast_nonneg (α := ℝ) n]

end Cut
end Whittle
