/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyMarginal
public import Solutions.Proofs.ConditionalSplit

/-! # Bounded difference induction for the priority step averaged over the next split -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Trials Support Support.Boundary Finset
namespace Family
variable {lam χ : ℝ} {b : Budget} {n : ℕ} {f : ℕ → ℝ}

theorem before_eq (h : parameters lam χ) (hn : n ≤ b.N) (f : ℕ → ℝ) :
    beforeSplit lam χ b f n =
      bin (b.N-n) (1/4) (fun k => priorityStep lam χ b f n k (b.N-n-k)) := by
  rw [beforeSplit,bin_sum,show (1:ℝ)-1/4 = 3/4 by norm_num]
  refine sum_congr rfl fun k hk => ?_
  have he : ValidCounts b ![n,k,b.N-n-k] := by
    rw [ValidCounts,Fin.sum_univ_three]
    change n+k+(b.N-n-k) = b.N
    have := mem_range.mp hk
    omega
  exact congrArg (((b.N-n).choose k : ℝ)*(1/4)^k*(3/4)^(b.N-n-k) * ·) (priority_eq h he f)

theorem Safe.before (s : Safe lam χ) (hf : differences (-minus χ) (plus χ) b f) :
    differences (-minus χ) (plus χ) b (beforeSplit lam χ b f) := by
  intro n hn
  rw [before_eq s.param hn,before_eq s.param hn.le]
  have he : b.N - n = b.N - (n+1) + 1 := by omega
  rw [he,bin_succ,bin_sub]
  apply bin_bound (by norm_num)
  intro k hk
  rw [Nat.succ_sub_succ_eq_sub,show b.N-(n+1)+1-k = b.N-(n+1)-k+1 by omega]
  exact s.marginal hf (by omega)

end Family

theorem Proofs.finiteHorizonStep : FiniteHorizonStepGoal := by
  intro lam χ h hc
  have s : Family.Safe lam χ := ⟨h,hc⟩
  refine ⟨Proofs.conditionalSplit 3 _ h.stochastic 0 1 (by decide) (1/4) (by norm_num)
    (fun u i => Family.split_row lam χ i u),fun _ _ hf =>
      ⟨s.before hf,fun _ _ hl => s.compare hf hl⟩⟩

end Whittle
