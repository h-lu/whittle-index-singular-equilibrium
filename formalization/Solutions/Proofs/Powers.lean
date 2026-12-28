/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ChainLimits

/-! # Positive paths and primitive stochastic matrices -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace FinChain
variable {X : Type*} [Fintype X] [DecidableEq X] (Q : FinChain X)

def mat : Matrix X X ℝ := Matrix.of Q.P

def Positive : Prop := ∃ n : ℕ, 0 < n ∧ ∀ i j, 0 < (Q.mat ^ n) i j

theorem powers (n : ℕ) (f : X → ℝ) : (Q.T^n) f = (Q.mat^n).mulVec f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', ← Matrix.mulVec_mulVec, ih]
    rfl

theorem powers_apply (n : ℕ) (f : X → ℝ) (i : X) :
    (Q.T^n) f i = ∑ j, (Q.mat^n) i j * f j := by rw [powers]; rfl

theorem powers_const (n : ℕ) (c : ℝ) (i : X) : ∑ j, (Q.mat^n) i j * c = c :=
  (Q.powers_apply n (fun _ => c) i).symm.trans (congrFun (Q.pow_fixed (Q.const c) n) i)

theorem powers_nonneg (n : ℕ) (i j : X) : 0 ≤ (Q.mat^n) i j := by
  induction n generalizing i with
  | zero => simp [Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (Q.nonneg _ _) (ih k)

theorem append {n m : ℕ} {i j k : X} (hn : 0 < (Q.mat^n) i j) (hm : 0 < (Q.mat^m) j k) :
    0 < (Q.mat^(n+m)) i k := by
  rw [pow_add, Matrix.mul_apply]
  exact sum_pos' (fun _ _ => mul_nonneg (Q.powers_nonneg ..) (Q.powers_nonneg ..))
    ⟨j,mem_univ _,mul_pos hn hm⟩

omit [DecidableEq X] in
theorem some_pos (i : X) : ∃ j, 0 < Q.P i j := by
  by_contra! h
  have h0 := sum_nonpos (s := univ) (fun j _ => h j)
  rw [Q.total] at h0
  exact one_pos.not_ge h0

theorem positive_succ {n : ℕ} (hn : ∀ i j, 0 < (Q.mat^n) i j) :
    ∀ i j, 0 < (Q.mat^(n+1)) i j := by
  intro i j
  obtain ⟨k,hk⟩ := Q.some_pos i
  rw [pow_succ',Matrix.mul_apply]
  exact sum_pos' (fun _ _ => mul_nonneg (Q.nonneg ..) (Q.powers_nonneg ..))
    ⟨k,mem_univ _,mul_pos hk (hn k j)⟩

theorem pos_power_of_pos_entry {R : FinChain X} (h : ∀ i j, 0 < Q.P i j → 0 < R.P i j)
    (n : ℕ) (i j : X) (hn : 0 < (Q.mat^n) i j) : 0 < (R.mat^n) i j := by
  induction n generalizing i with
  | zero => simpa only [pow_zero] using hn
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply] at hn ⊢
    obtain ⟨k, hk, hp⟩ := (sum_pos_iff_of_nonneg
      (fun k _ => mul_nonneg (Q.nonneg i k) (Q.powers_nonneg n k j))).mp hn
    have ha := pos_of_mul_pos_left hp (Q.powers_nonneg ..)
    have hb := pos_of_mul_pos_right hp (Q.nonneg ..)
    exact sum_pos' (fun _ _ => mul_nonneg (R.nonneg ..) (R.powers_nonneg ..))
      ⟨k,hk,mul_pos (h i k ha) (ih k hb)⟩

theorem Positive.mono {Q R : FinChain X} (hp : Q.Positive)
    (h : ∀ i j, 0 < Q.P i j → 0 < R.P i j) : R.Positive := by
  obtain ⟨n,hn,hp⟩ := hp
  exact ⟨n,hn,fun i j => Q.pos_power_of_pos_entry h _ i j (hp i j)⟩

end FinChain
end Whittle
