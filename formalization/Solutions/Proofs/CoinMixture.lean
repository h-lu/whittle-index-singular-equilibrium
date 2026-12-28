/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinLaw

/-! # Mixtures of count distributions and expectations under an unordered product of coins -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Polynomial
namespace Trials

def mixture (p : ℝ) (P Q : ℝ[X]) : ℝ[X] := C p * P + C (1-p) * Q

def randomize (n : ℕ) (p : ℝ) (P : ℕ → ℝ[X]) : ℝ[X] :=
  ∑ j ∈ range (n+1), C ((n.choose j : ℝ) * p^j * (1-p)^(n-j)) * P j

theorem avg_mix (p : ℝ) (P Q : ℝ[X]) (f : ℕ → ℝ) (k : ℕ) :
    avg (mixture p P Q) f k = p * avg P f k + (1-p) * avg Q f k := by
  rw [mixture,avg_add,avg_mul,avg_mul,avg_C,avg_C]

theorem avg_randomize (n : ℕ) (p : ℝ) (P : ℕ → ℝ[X]) (f : ℕ → ℝ) (k : ℕ) :
    avg (randomize n p P) f k = bin n p (fun j => avg (P j) f k) := by
  simp only [randomize,avg_sum,avg_mul,avg_C,bin_sum]

variable {n m : ℕ} {p : ℝ} {P Q : ℝ[X]}

theorem mix_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (hP : Bounded n P) (hQ : Bounded n Q) :
    Bounded n (mixture p P Q) := by
  intro k f a b hf
  rw [avg_mix]
  exact mix hp (hP hf) (hQ hf)

theorem randomize_bound (hp : p ∈ Set.Icc (0:ℝ) 1) {F : ℕ → ℝ[X]}
    (H : ∀ j ≤ m, Bounded n (F j)) : Bounded n (randomize m p F) := by
  intro k f a b hf
  rw [avg_randomize]
  exact bin_bound hp fun j hj => H j hj hf

theorem bin_mono (hp : p ∈ Set.Icc (0:ℝ) 1) {f g : ℕ → ℝ} (h : ∀ j ≤ n, f j ≤ g j) :
    bin n p f ≤ bin n p g := Bounded.mono (pow_bound n hp) h

theorem bin_const (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) (r : ℝ) :
    bin n p (fun _ => r) = r := Bounded.const (pow_bound n hp) r

theorem bin_scale (n : ℕ) (p : ℝ) (f : ℕ → ℝ) (r : ℝ) :
    bin n p (fun j => r * f j) = r * bin n p f := avg_scale _ _ _ _

theorem prod_coins {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (f : ℕ → ℝ) :
    (∑ z : ι → Bool, (∏ j, if z j then q j else 1-q j) *
      f (univ.filter (fun j => z j = true)).card) = avg (∏ j, coin (q j)) f 0 := by
  classical
  let F := fun j (a : Bool) => C (if a then q j else 1-q j) * (if a then X else 1)
  have he (j : ι) : coin (q j) = ∑ a, F j a := by simp [F,coin]
  simp_rw [he]
  rw [Fintype.prod_sum,avg_sum]
  apply sum_congr rfl
  intro z _
  simp only [F,prod_mul_distrib,prod_ite (fun _ => X) (fun _ => 1),prod_const,one_pow,
    mul_one,← map_prod,avg_mul,avg_C,avg_X_pow,zero_add]

theorem mix_change (p q r : ℝ) (P : ℝ[X]) (f : ℕ → ℝ) :
    p * avg (coin q * P) f 0 + (1-p) * avg (coin r * P) f 0 =
      avg (coin (p*q+(1-p)*r) * P) f 0 := by
  simp only [avg_coin_mul]
  ring

end Trials
end Whittle
