/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SplitStep

/-! # Testing a sum of independent trials by evaluating its generating polynomial at the shift -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Polynomial Finset
namespace Trials

def coin (p : ℝ) : ℝ[X] := C p * X + C (1-p)

def shift : Module.End ℝ (ℕ → ℝ) where
  toFun f k := f (k+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def avg (P : ℝ[X]) (f : ℕ → ℝ) (k : ℕ) : ℝ := (aeval shift P) f k

theorem avg_one (f : ℕ → ℝ) : avg 1 f = f := by
  funext k
  rw [avg,map_one,one_apply_eq_self]

theorem avg_mul (P Q : ℝ[X]) (f : ℕ → ℝ) : avg (P * Q) f = avg P (avg Q f) := by
  funext k
  rw [avg,map_mul,mul_apply_eq_comp]
  rfl

theorem avg_add (P Q : ℝ[X]) (f : ℕ → ℝ) (k : ℕ) :
    avg (P + Q) f k = avg P f k + avg Q f k := by
  rw [avg,map_add]
  rfl

theorem avg_C (p : ℝ) (f : ℕ → ℝ) (k : ℕ) : avg (C p) f k = p * f k := by
  rw [avg,aeval_C,Module.algebraMap_end_apply]
  rfl

theorem avg_X (f : ℕ → ℝ) (k : ℕ) : avg X f k = f (k+1) := by
  rw [avg,aeval_X]
  rfl

theorem avg_sum {ι : Type*} (s : Finset ι) (P : ι → ℝ[X]) (f : ℕ → ℝ) (k : ℕ) :
    avg (∑ i ∈ s, P i) f k = ∑ i ∈ s, avg (P i) f k := by
  simp only [avg,map_sum,LinearMap.sum_apply,Finset.sum_apply]

theorem avg_X_pow (f : ℕ → ℝ) (n k : ℕ) : avg (X^n) f k = f (k+n) := by
  induction n generalizing k with
  | zero => rw [pow_zero,avg_one,Nat.add_zero]
  | succ n ih =>
    rw [pow_succ',avg_mul,avg_X,ih]
    congr 1
    omega

theorem avg_coin (p : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    avg (coin p) f k = p * f (k+1) + (1-p) * f k := by
  rw [coin,avg_add,avg_mul,avg_C,avg_X,avg_C]

theorem avg_coin_mul (p : ℝ) (P : ℝ[X]) (f : ℕ → ℝ) (k : ℕ) :
    avg (coin p * P) f k = p * avg P f (k+1) + (1-p) * avg P f k := by
  rw [avg_mul,avg_coin]

theorem change (p q : ℝ) (P : ℝ[X]) (f : ℕ → ℝ) (k : ℕ) :
    avg (coin p * P) f k - avg (coin q * P) f k =
      (p-q) * (avg P f (k+1) - avg P f k) := by
  rw [avg_coin_mul,avg_coin_mul]
  ring

theorem avg_sub (P : ℝ[X]) (f g : ℕ → ℝ) (k : ℕ) :
    avg P (fun j => f j - g j) k = avg P f k - avg P g k := by
  change avg P (f - g) k = _
  rw [avg,map_sub]
  rfl

def bin (n : ℕ) (p : ℝ) (f : ℕ → ℝ) := avg (coin p ^ n) f 0

theorem bin_sum (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    bin n p f = ∑ k ∈ range (n+1), (n.choose k : ℝ) * p^k * (1-p)^(n-k) * f k := by
  rw [bin,coin,add_pow,avg_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_pow,← map_pow,← map_pow,← C_eq_natCast,
    avg_mul,avg_mul,avg_mul,avg_C,avg_X_pow,avg_C,avg_C,zero_add]
  ring

theorem bin_succ (n : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    bin (n+1) p f = bin n p (fun k => p*f (k+1) + (1-p)*f k) := by
  rw [bin,pow_succ,avg_mul,bin]
  simp_rw [show avg (coin p) f = _ from funext (avg_coin p f)]

end Trials
end Whittle
