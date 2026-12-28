/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoinPoisson
public import Solutions.Proofs.ChainLimits

/-! # Invariant law of the finite auxiliary chain on the actual integer interval -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Finset Variance
namespace Support.Coins
variable {b : Budget} {ρ : PMF ℕ}

def chain (b : Budget) : FinChain (Fin (b.N+1)) where
  P i j := avg (aux b i.val) (point j.val) 0
  nonneg i j := Bounded.point_bound (aux_bound (Nat.le_of_lt_succ i.isLt)) j
  total i := by
    have hn := Nat.le_of_lt_succ i.isLt
    rw [Fin.sum_univ_eq_sum_range (fun j => avg (aux b i.val) (point j) 0)]
    simpa only [mul_one,Bounded.const (aux_bound hn)] using
      (Bounded.expand (aux_bound hn) (fun _ => 1)).symm

theorem chain_test (b : Budget) (i : Fin (b.N+1)) (f : ℕ → ℝ) :
    (chain b).T (fun j => f j.val) i = QN b f i.val := by
  have hn := Nat.le_of_lt_succ i.isLt
  rw [QN_eq hn,Bounded.expand (aux_bound hn)]
  exact Fin.sum_univ_eq_sum_range (fun j => avg (aux b i.val) (point j) 0 * f j) _

theorem exists_invariant (b : Budget) : ∃ ρ, invariantN b ρ := by
  obtain ⟨p,hp⟩ := (chain b).stationary
  let w := fun i : ℕ => if h : i < b.N+1 then p ⟨i,h⟩ else 0
  have hw (i : Fin (b.N+1)) : w i.val = p i := by simp only [w,dite_eq_left i.isLt]
  have ht : ∑ i ∈ range (b.N+1), w i = 1 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [hw,hp.2.1]
  have h0 (i) (hi : i ∉ range (b.N+1)) : w i = 0 := by
    simp only [w,dite_eq_right (mt mem_range.mpr hi)]
  have hn (i) : 0 ≤ w i := by
    unfold w
    split
    · exact hp.1 _
    · exact le_rfl
  let ρ := lawOn (range (b.N+1)) w hn ht h0
  have he (i) : (ρ i).toReal = w i := lawOn_real ..
  have hs : OnSet ρ (range (b.N+1)) := by
    intro j hj
    by_contra hm
    exact (pmf_real_pos.mpr hj).ne' ((he j).trans (h0 j hm))
  have hi (f : ℕ → ℝ) : (∫ i, f i ∂ρ.toMeasure) =
      ∑ i : Fin (b.N+1), p i * f i.val := by
    rw [hs.real,← Fin.sum_univ_eq_sum_range]
    simp only [he,hw]
  refine ⟨ρ,fun n h => Nat.le_of_lt_succ (mem_range.mp (hs h)),fun f => ?_⟩
  rw [hi,hi]
  simp_rw [← chain_test]
  exact hp.2.2 (fun j => f j.val)

theorem invariant_iterate (h : invariantN b ρ) (f : ℕ → ℝ) (k : ℕ) :
    (∫ i, (QN b)^[k] f i ∂ρ.toMeasure) = ∫ i, f i ∂ρ.toMeasure := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',h.2,ih]

end Support.Coins
end Whittle
