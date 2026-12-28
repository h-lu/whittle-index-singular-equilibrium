/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Family
public import Solutions.Proofs.FamilyAverage

/-! # Theorem 6.3 • an exact all-population optimality boundary -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Family

/-- Theorem 6.3 (p. 23). The iff is outside both universal population
quantifiers. Only the failure-branch rate is restricted to a quota window. -/
theorem theorem_6_3 :
  ∀ lam χ : ℝ, parameters lam χ →
    let D := arm lam χ
    D.Standard ∧ (∀ a i k, 0 < D.P a i k) ∧ D.Nested ∧ D.index = ![1, 0, -χ] ∧
    cut.Singular D ∧ D.Uniform cut.q cut.p ∧ cut.Rank D ∧ cut.Strict D (ratio 1 2) ∧
    ((∀ b : Budget, ∀ ι : Initial 3 b, D.wValue b ι = D.hard b ι) ↔
      χ ≥ (lam - a) / (1 - a * lam)) ∧
    (χ < (lam - a) / (1 - a * lam) → OnWindows cut.q Budget.t D.gain) := by
  intro lam χ h
  exact ⟨h.standard,h.positive,h.nested,h.indices,h.singular,h.uniform,h.rank,
    by simpa [ratio,natReal] using h.strict,
    ⟨h.necessary,fun hc => (Safe.mk h hc).optimal⟩,h.rate⟩

end Whittle
