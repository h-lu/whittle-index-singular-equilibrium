/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Implementation
public import Whittle.Selection

/-! # Theorem 7.1 • second-order expansions and comparison at equal first costs -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open scoped ContDiff

/-- Theorem 7.1, pp. 24–29. Separate implications for the WIP and optimal branches.
Only the comparison uses both hypotheses at a common strict price. -/
def claim_7_1 : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d),
    D.Standard → C.Singular D → C.Rank D →
    (D.Uniform C.q C.p → ∀ ν ∈ C.prices D,
      (∀ β : ℝ,
        C.WInvariant D β (C.mu D β) ∧
        (∀ x ∈ tangent d, Summable (C.wSeries D ν β x)) ∧
        ContDiff ℝ ∞ (C.projectedSmooth D (C.hW D ν β)) ∧
        Integrable (C.wIntegrand D ν β) (C.mu D β) ∧
        C.LinearFormula D ν β .priority (C.SW D ν β)) ∧
      Continuous (C.SW D ν) ∧
      ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 < M ∧ ∃ n₀ : ℕ,
        ∀ b : Budget, n₀ ≤ b.N → window C.q R b → ∀ ι,
          |D.lossW b ι - b.t * C.leadW D ν (b.beta C.q) -
            b.t^2 * C.SW D ν (b.beta C.q)| ≤ M * b.t^3) ∧
    (∀ ν : ℝ, C.Strict D ν →
      (∀ β : ℝ,
        C.DiscountLimit D ν β (C.v D ν β) ∧ C.ACOE D ν β ∧
        ContDiff ℝ ∞ (C.projectedSmooth D (C.v D ν β)) ∧
        (∀ ρ ∈ C.occupations D ν β, Integrable (C.optIntegrand D ν β) ρ) ∧
        IsLeast (C.secondValues D ν β) (C.SOpt D ν β) ∧
        C.LinearFormula D ν β .optimum (C.SOpt D ν β) ∧
        ∃ σ, C.LinearSelects D ν β σ) ∧
      Continuous (C.SOpt D ν) ∧
      ∀ R : ℝ, 0 < R → ∃ δ M r : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < M ∧ 0 < r ∧
        ∃ h n₀ : ℕ, C.ReturnBlock D h ∧ ∀ b : Budget, n₀ ≤ b.N → window C.q R b →
          let β := b.beta C.q
          let approx := b.t * C.leadOpt D ν β + b.t^2 * C.SOpt D ν β
          let err := M * b.t ^ (natReal 2 + δ)
          (∀ ι, |D.lossOpt b ι - approx| ≤ err) ∧
          ∀ σ, C.LinearSelects D ν β σ →
            C.Achieves D b σ r h (fun L => |L - approx| ≤ err)) ∧
    (D.Uniform C.q C.p → ∀ ν : ℝ, C.Strict D ν → ∀ β : ℝ,
      C.JW D ν β = C.JOpt D ν β →
        C.SOpt D ν β ≤ C.SW D ν β ∧
        (C.EndpointUnique D → C.SW D ν β = C.SOpt D ν β))

end Whittle
