/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Implementation
public import Whittle.Selection
public import Solutions.Proofs.SecondCoefficients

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
theorem theorem_7_1 :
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
        (C.EndpointUnique D → C.SW D ν β = C.SOpt D ν β)) := by
  intro d D C hS h hr
  refine ⟨?_,?_,?_⟩
  · intro hu ν hv
    have H : Support.BranchData C D ν .priority := ⟨hS,h,hr,hu,hv⟩
    refine ⟨?_,H.S_cont,fun _ => H.priority_cubic⟩
    intro β
    have hp := (Proofs.poisson d D C hS h hu hr ν hv).2.1 β
    exact ⟨h.stationary hS hu β,fun x hx => (hp x hx).1,H.bias_smooth β,
      H.priority_integrable β,H.linear_formula β⟩
  · intro ν hs
    have H : Support.BranchData C D ν .optimum := ⟨hS,h,hr,hs⟩
    obtain ⟨T⟩ := h.trackingData hS ν
    refine ⟨?_,H.S_cont,fun _ => H.second_bounds⟩
    intro β
    exact ⟨T.v_limit h hS hs β,(T.optimal h hS hs β).acoe,H.bias_smooth β,
      fun _ hρ => ((H.opt_pair hρ).cost_formula H).1,H.least_second β,H.linear_formula β,
      H.linear_selector β⟩
  intro hu ν hs β he
  have H : Support.BranchData C D ν .optimum := ⟨hS,h,hr,hs⟩
  exact H.compare_second hu he

end Whittle
