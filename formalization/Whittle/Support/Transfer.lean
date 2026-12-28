/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Correction

/-! # Open obligations for the second-order transfer and comparison (§7.6) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support
variable {d : ℕ} (C : Cut d) (D : Arm d)
def combined (ν β t : ℝ) (i : Branch) (x : V d) : ℝ :=
  C.bias D ν β i x + t * secondBias C D ν β i x
def discrepancyN (ν : ℝ) (i : Branch) (b : Budget) (m l : Counts d) : ℝ :=
  let β := b.beta C.q
  let h := combined C D ν β b.t i
  dot (C.cost D ν) (C.U b m l) + PN C D b m l h - h (C.X b m) -
    J C D ν β i - b.t * S C D ν β i

def ResidualGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν i, BranchData C D ν i →
  ∀ R : ℝ, 0 < R → ∃ (M c : ℝ) (k : ℕ), 0 < M ∧ 0 < c ∧
    ∀ b : Budget, window C.q R b → ∀ m l, Feasible b m l →
      let β := b.beta C.q
      let x := C.X b m
      let u := C.U b m l
      let Δ := discrepancyN C D ν i b m l
      (i = .priority → u = C.w β x → |Δ| ≤ M * b.t^2 * (size x u)^k) ∧
      (i = .optimum →
        |Δ - C.residual D ν β x u| ≤ M * b.t * size x u ∧
        ∀ r, size x u ≤ r →
          let err := M * (b.t^2 * Real.exp (M*r^2) + b.t * Real.exp (-c*r^2))
          (-err) ≤ Δ ∧
          (∀ σ, C.LinearSelects D ν β σ → NearRound C b m l (σ x) → |Δ| ≤ err))

/-- (7.19) deliberately does not assert that optimal occupations have uniform
Gaussian tails. A small first-moment error is allowed in the decomposition. -/
def OptimalTailsGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, BranchData C D ν .optimum →
  ∀ R : ℝ, 0 < R → ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∃ n₀ : ℕ, ∀ b : Budget,
    n₀ ≤ b.N → window C.q R b → ∀ law, D.StationaryOccupation b law →
      (∃ ι, (∫ z, countReward D b z.1 z.2 ∂law.toMeasure) = D.hard b ι) →
        (∫ z, C.residual D ν (b.beta C.q) (C.X b z.1) (C.U b z.1 z.2) ∂law.toMeasure) ≤
          M * b.t ∧
        ∃ ρ : Measure ((Counts d × Counts d) × ℝ × ℝ),
          IsProbabilityMeasure ρ ∧ ρ.fst = law.toMeasure ∧
          (∀ᵐ z ∂ρ, 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧
            size (C.X b z.1.1) (C.U b z.1.1 z.1.2) ≤ z.2.1 + z.2.2) ∧
          Integrable (fun z => Real.exp (c * z.2.1^2)) ρ ∧ Integrable (fun z => z.2.2) ρ ∧
          (∫ z, Real.exp (c * z.2.1^2) ∂ρ) ≤ M ∧ (∫ z, z.2.2 ∂ρ) ≤ M * b.t

def EqualityGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, BranchData C D ν .optimum →
    D.Uniform C.q C.p → ∀ β, C.JW D ν β = C.JOpt D ν β →
    (∃ a : ℝ, ∀ x ∈ tangent d, C.hW D ν β x = C.v D ν β x + a) ∧
    (C.SW D ν β = C.SOpt D ν β ↔ C.LinearSelects D ν β (C.w β)) ∧
    (C.EndpointUnique D → ∀ x ∈ tangent d, C.minimizers D ν β x = {C.w β x})

/-- The local expansion of (7.18) precedes the lower bound in ResidualGoal. -/
def LocalExpansionGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, BranchData C D ν .optimum →
    ∀ R : ℝ, 0 < R → ∃ M c : ℝ, 0 < M ∧ 0 < c ∧
      ∀ b : Budget, window C.q R b → ∀ m l, Feasible b m l →
        let β := b.beta C.q
        let x := C.X b m
        let u := C.U b m l
        let Φ := secondObjective C D ν β .optimum x u -
          secondBias C D ν β .optimum x - C.SOpt D ν β
        ∀ r, size x u ≤ r →
          |discrepancyN C D ν .optimum b m l - C.residual D ν β x u - b.t * Φ| ≤
            M * (b.t^2 * Real.exp (M*r^2) + b.t * Real.exp (-c*r^2))

end Support

end Whittle
