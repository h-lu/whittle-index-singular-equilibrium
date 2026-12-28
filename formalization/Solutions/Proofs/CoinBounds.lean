/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinPolynomial

/-! # Interval bounds on tests and their forward differences for heterogeneous trials -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Polynomial Finset
namespace Trials

def Bounded (n : ℕ) (P : ℝ[X]) : Prop :=
  ∀ {k : ℕ} {f : ℕ → ℝ} {a b : ℝ}, (∀ j ≤ n, f (k+j) ∈ Set.Icc a b) →
    avg P f k ∈ Set.Icc a b

variable {m n k : ℕ} {P Q : ℝ[X]} {p a b : ℝ} {f : ℕ → ℝ}

theorem mix (hp : p ∈ Set.Icc (0:ℝ) 1) {x y : ℝ} (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) : p*x+(1-p)*y ∈ Set.Icc a b := by
  have hp' := sub_nonneg.mpr hp.2
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx.1 hp.1,mul_le_mul_of_nonneg_left hy.1 hp']
  · linarith [mul_le_mul_of_nonneg_left hx.2 hp.1,mul_le_mul_of_nonneg_left hy.2 hp']

theorem one_bound : Bounded 0 1 := by
  intro k f a b H
  rw [avg_one]
  exact H 0 le_rfl

theorem coin_bound (hp : p ∈ Set.Icc (0:ℝ) 1) : Bounded 1 (coin p) := by
  intro k f a b H
  rw [avg_coin]
  exact mix hp (H 1 le_rfl) (H 0 (by decide))

theorem Bounded.mul (hP : Bounded m P) (hQ : Bounded n Q) : Bounded (m+n) (P*Q) := by
  intro k f a b H
  rw [avg_mul]
  apply hP
  intro i hi
  apply hQ
  intro j hj
  rw [add_assoc]
  exact H _ (Nat.add_le_add hi hj)

theorem pow_bound (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) : Bounded n (coin p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one_bound
  | succ n ih => rw [pow_succ]; exact ih.mul (coin_bound hp)

theorem avg_next (P : ℝ[X]) (f : ℕ → ℝ) (k : ℕ) :
    avg P (fun i => f (i+1)) k = avg P f (k+1) := by
  rw [← show avg X f = _ from funext (avg_X f),← avg_mul,mul_comm,avg_mul,avg_X]

theorem Bounded.diff (hP : Bounded m P) (H : ∀ i < n, f (i+1) - f i ∈ Set.Icc a b)
    (hk : k+m < n) : avg P f (k+1) - avg P f k ∈ Set.Icc a b := by
  rw [← avg_next,← avg_sub]
  exact hP fun i hi => H _ (by omega)

theorem bin_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (H : ∀ j ≤ n, f j ∈ Set.Icc a b) :
    bin n p f ∈ Set.Icc a b :=
  pow_bound n hp (k := 0) (f := f) fun j hj => by rw [zero_add]; exact H j hj

theorem bin_sub (n : ℕ) (p : ℝ) (f g : ℕ → ℝ) :
    bin n p f - bin n p g = bin n p (fun i => f i - g i) := (avg_sub _ _ _ _).symm

theorem bin_congr {g : ℕ → ℝ} (H : ∀ j ≤ n, f j = g j) (p : ℝ) :
    bin n p f = bin n p g := by
  rw [bin_sum,bin_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [H j (Nat.le_of_lt_succ (mem_range.mp hj))]

end Trials
end Whittle
