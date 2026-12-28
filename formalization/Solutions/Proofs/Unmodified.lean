/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.AuxiliaryKernel

/-! # Before any increase the high-count draw, averaged over low types, is binomial -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Finset Polynomial Variance
namespace Support.Coins

theorem first_high (n h M c : ℕ) :
    firstC (n+1) h M c = Trials.coin cut.q * firstC n h M c :=
  addH ..

theorem unmodified (n M : ℕ) (f : ℕ → ℝ) :
    bin M tau (fun c => avg (groups n 0 M 0 c) f 0) = bin (n+M) cut.q f := by
  induction M generalizing n with
  | zero =>
    simp only [bin,avg_one,pow_zero,groups,types,Nat.zero_sub,mul_one,add_zero]
  | succ M ih =>
    rw [bin_succ,show n+(M+1) = n+1+M by omega,← ih]
    apply bin_congr
    intro c hc
    rw [addC,addB n 0 0 hc,addH,avg_high]

theorem QN_bin {b : Budget} {n : ℕ} (hk : b.K ≤ n) (hn : n ≤ b.N) (f : ℕ → ℝ) :
    QN b f n = bin b.N cut.q f := by
  rw [QN_eq hn,aux,Nat.sub_eq_zero_of_le hk,Nat.sub_zero,avg_randomize]
  simp only [firstC,_root_.min_zero,Nat.sub_zero,unmodified,Nat.add_sub_of_le hn]

theorem QN_below (b : Budget) {h : ℕ} (hh : h ≤ b.K) (f : ℕ → ℝ) :
    QN b f (b.K-h) =
      bin (h+(b.N-b.K)) tau (fun c => avg (firstC (b.K-h) h (b.N-b.K) c) f 0) := by
  have hk := b.lt
  rw [QN_eq (by omega),aux,avg_randomize,show b.K-(b.K-h) = h by omega,
    show b.N-(b.K-h) = h+(b.N-b.K) by omega,Nat.add_sub_cancel_left]

end Support.Coins
end Whittle
