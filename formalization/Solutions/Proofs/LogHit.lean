/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogLaunch

/-! # The conditional hitting estimate, including both horizon endpoints -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real Support Support.Logarithmic

theorem Budget.two (b : Budget) : (2:ℝ) ≤ b.N := by
  have := b.lt
  have := b.pos
  exact_mod_cast (by omega : 2 ≤ b.N)

theorem Budget.log_two (b : Budget) : log 2 ≤ log b.N :=
  log_le_log (by norm_num) b.two

theorem Budget.log_pos (b : Budget) : 0 < log b.N :=
  (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le b.log_two

namespace LogArm
variable {b : Budget}

def clockBound : ℝ := 3 * duration + 4 / log 2

theorem clock_pos : 0 < clockBound := by
  have := duration_pos
  have := log_pos (by norm_num : (1:ℝ) < 2)
  unfold clockBound
  positivity

theorem total_time (b : Budget) :
    horizon b + (horizon b + (horizon b + 1)) ≤ ⌈clockBound * log b.N⌉₊ := by
  have ht := (Nat.ceil_lt_add_one (mul_nonneg duration_pos.le b.log_pos.le)).le
  have hl : 4 ≤ 4 / log 2 * log b.N := by
    have h : 0 < log 2 := log_pos (by norm_num)
    exact le_trans (le_of_eq (div_mul_cancel₀ 4 h.ne').symm)
      (mul_le_mul_of_nonneg_left b.log_two (by positivity))
  suffices h : ((horizon b + (horizon b + (horizon b + 1)) : ℕ) : ℝ) ≤
      (⌈clockBound * log b.N⌉₊ : ℝ) by exact_mod_cast h
  apply le_trans _ (Nat.le_ceil _)
  unfold clockBound horizon
  push_cast
  linarith

theorem from_negative (hb : lattice b) {r c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1)
    (h : ∀ z : Pop 4 b, launch (scaled z) → c ≤ chance (hit r) (horizon b + 1) z)
    (x : Pop 4 b) (hx : scaled x 0 < 0) :
    c*(1/2) ≤ chance (hit r) (horizon b + (horizon b + 1)) x := by
  let P := fun y : Pop 4 b => hit r y ∨ entry threshold (scaled y)
  obtain ⟨m,hm,ht⟩ := first_exists x
  have he := return_chance hb P (fun _ he => Or.inr he) hm hx
  refine (mul_le_mul_of_nonneg_left he hc).trans ?_
  refine (restart hc hu (P := hit r) (k := horizon b + 1) ?_ m x).trans
    (chance_mono _ (Nat.add_le_add_right ht _) _)
  intro z hz
  rcases hz with h₁|h₁
  · exact .inl h₁
  apply Or.inr
  apply h z
  exact h₁.imp_right fun hh => ⟨hh.1,(neg_nonpos.mpr threshold_pos.le).trans hh.2⟩

theorem hit_clock :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → lattice b →
      ∀ (r : ℝ) (x : Pop 4 b), c ≤ chance (hit r) ⌈clockBound * log b.N⌉₊ x := by
  obtain ⟨c,hc,hu,n₀,H⟩ := launch_chance
  refine ⟨c*(1/2)*(1/2),by positivity,n₀,?_⟩
  intro b hn hb r x
  apply le_trans _ (chance_mono _ (total_time b) x)
  have h := from_negative hb hc.le hu (H b hn hb r)
  rcases lt_or_ge (scaled x 0) 0 with hx|hx
  · exact (show c*(1/2)*(1/2) ≤ c*(1/2) by linarith).trans ((h x hx).trans
      (chance_mono _ (by omega) _))
  rcases le_or_gt (-threshold) (jordan (scaled x)) with hw|hw
  · exact (show c*(1/2)*(1/2) ≤ c by linarith).trans
      ((H b hn hb r x (Or.inr ⟨hx,hw⟩)).trans (chance_mono _ (by omega) _))
  have hs : threshold ≤ score false (scaled x) := by
    change threshold ≤ -jordan (scaled x)
    linarith
  refine (mul_le_mul_of_nonneg_left (growth_chance hb false r hs)
    (by positivity : 0 ≤ c*(1/2))).trans ?_
  refine restart (by positivity) (by linarith) ?_ _ _
  intro z hz
  exact hz.imp_right (fun hv => h z hv.2)

end LogArm

open LogArm in
theorem Proofs.lemma_3_2 : Lemma_3_2 := by
  intro r _ _
  obtain ⟨c,hc,n₀,H⟩ := hit_clock
  refine ⟨c,clockBound,hc,clock_pos,n₀,?_⟩
  intro b hn hb ι ρ hρ n ht h g
  obtain ⟨x,hx⟩ := groups_lift g
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (H b hn hb r x) measureReal_nonneg).trans_eq
    (group_chance hρ (hit r) ht _ h g hx).symm

end Whittle
