/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogRound

/-! # Restarting a finite-horizon hitting probability after a group observation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Support.Logarithmic
namespace LogArm
variable {b : Budget} {P Q : Pop 4 b → Prop}

open Classical in
def stop (A : Prop) (c : ℝ) : ℝ := if A then 1 else c

@[simp] theorem stop_yes {A : Prop} (ha : A) (c : ℝ) : stop A c = 1 := by simp [stop,ha]
@[simp] theorem stop_no {A : Prop} (ha : ¬ A) (c : ℝ) : stop A c = c := by simp [stop,ha]

def chance (P : Pop 4 b → Prop) : ℕ → Pop 4 b → ℝ
  | 0,x => reveal x (fun z => indR (P z))
  | m+1,x => turn x (fun z y => stop (P z) (chance P m y))

theorem same_chance {x y : Pop 4 b} (h : group ∘ x = group ∘ y) (P : Pop 4 b → Prop)
    (m : ℕ) : chance P m x = chance P m y := by
  cases m <;> simp only [chance,turn,reveal,h]

theorem chance_bounds (P : Pop 4 b → Prop) (m : ℕ) (x : Pop 4 b) :
    0 ≤ chance P m x ∧ chance P m x ≤ 1 := by
  induction m generalizing x with
  | zero =>
    rw [chance]
    exact ⟨(reveal_const x 0).symm.trans_le (reveal_mono x fun _ _ => indR_nn _),
      (reveal_mono x fun _ _ => indR_le _).trans_eq (reveal_const x 1)⟩
  | succ m ih =>
    rw [chance]
    constructor
    · refine (turn_const x 0).symm.trans_le (turn_mono x ?_)
      intro z _ y
      by_cases hz : P z <;> simp [hz,(ih y).1]
    · refine (turn_mono x ?_).trans_eq (turn_const x 1)
      intro z _ y
      by_cases hz : P z <;> simp [hz,(ih y).2]

theorem chance_now (m : ℕ) (x : Pop 4 b) (he : ∀ z, group ∘ z = group ∘ x → P z) :
    chance P m x = 1 := by
  refine le_antisymm (chance_bounds P m x).2 ?_
  cases m with
  | zero => exact (reveal_const x 1).symm.trans_le (reveal_mono x fun z hz =>
      (indR_yes (he z hz)).symm.le)
  | succ m => exact (turn_const x 1).symm.trans_le (turn_mono x fun z hz y =>
      (stop_yes (he z hz) _).symm.le)

theorem chance_extend (P : Pop 4 b → Prop) (m : ℕ) (x : Pop 4 b) :
    chance P m x ≤ chance P (m+1) x := by
  induction m generalizing x with
  | zero =>
    rw [chance,chance,← turn_reveal]
    apply turn_mono
    intro z _ y
    by_cases hz : P z <;> simp [hz,(chance_bounds P 0 y).1]
  | succ m ih =>
    rw [chance,chance]
    apply turn_mono
    intro z _ y
    by_cases hz : P z <;> simp [hz,ih]

theorem chance_mono (P : Pop 4 b → Prop) {n m : ℕ} (hn : n ≤ m) (x : Pop 4 b) :
    chance P n x ≤ chance P m x :=
  monotone_nat_of_le_succ (fun k => chance_extend P k x) hn

/-- Except when the target is already hit, a restart must be justified for the
whole observed group. The new budget of steps begins before its hidden labels
are drawn. -/
theorem restart {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1)
    {k : ℕ} (he : ∀ z, Q z → P z ∨ c ≤ chance P k z) (n : ℕ) (x : Pop 4 b) :
    c * chance Q n x ≤ chance P (n+k) x := by
  induction n generalizing x with
  | zero =>
    rw [zero_add]
    by_cases hx : c ≤ chance P k x
    · exact (mul_le_of_le_one_right hc (chance_bounds Q 0 x).2).trans hx
    refine (mul_le_of_le_one_left (chance_bounds Q 0 x).1 hu).trans
      (le_trans ?_ (chance_mono P (Nat.zero_le k) x))
    rw [chance,chance]
    apply reveal_mono
    intro z hz
    exact indR_mono (fun hq => (he z hq).resolve_right fun ht =>
      hx (ht.trans_eq (same_chance hz _ _)))
  | succ n ih =>
    by_cases hx : c ≤ chance P k x
    · exact (mul_le_of_le_one_right hc (chance_bounds Q (n+1) x).2).trans
        (hx.trans (chance_mono P (Nat.le_add_left _ _) x))
    rw [Nat.succ_add,chance,chance,← turn_smul]
    apply turn_mono
    intro z hz y
    by_cases hp : P z
    · rw [stop_yes hp]
      refine (mul_le_of_le_one_right hc ?_).trans hu
      by_cases hq : Q z <;> simp [hq,(chance_bounds Q n y).2]
    have hq : ¬ Q z := fun h => hx (((he z h).resolve_left hp).trans_eq (same_chance hz _ _))
    rw [stop_no hq,stop_no hp]
    exact ih y

end LogArm
end Whittle
