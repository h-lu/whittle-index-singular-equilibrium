/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Projected

/-! # Open obligations for the one-step expansion and the second equation (§7, Appendix B) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace Whittle

namespace Support
variable {d : ℕ} (C : Cut d) (D : Arm d)

/-- Branch hypotheses only. In particular the optimal branch never assumes (2.5). -/
def BranchData (ν : ℝ) (i : Branch) : Prop :=
  D.Standard ∧ C.Singular D ∧ C.Rank D ∧
    match i with
    | .priority => D.Uniform C.q C.p ∧ ν ∈ C.prices D
    | .optimum => C.Strict D ν

def J (ν β : ℝ) : Branch → ℝ
  | .priority => C.JW D ν β
  | .optimum => C.JOpt D ν β
def S (ν β : ℝ) : Branch → ℝ
  | .priority => C.SW D ν β
  | .optimum => C.SOpt D ν β
def PN (b : Budget) (m l : Counts d) (h : V d → ℝ) : ℝ :=
  ∑ y : Draws m l, D.drawWeight y * h (C.X b (destinations y))

/-- (7.3) on the original count lattice, even for nondiscrete projected images.
No neighborhood, prescribed policy or fixed-allocation CLT is substituted. -/
def OneStepGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν i, BranchData C D ν i →
    ∀ R : ℝ, 0 < R → ∃ (M : ℝ) (k : ℕ), 0 < M ∧ ∀ b : Budget, window C.q R b →
      let h := C.bias D ν (b.beta C.q) i
      (∀ x ∈ tangent d, h x = h (C.proj D x) ∧
        C.projectedSmooth D h x = C.smooth D h x ∧
        Integrable (fun z => h (x+z)) (C.noise D)) ∧
      ∀ m l, Feasible b m l →
        let x := C.X b m
        let u := C.U b m l
        |PN C D b m l h - C.smooth D h (C.drift D x u) - b.t * C.correction D h x u| ≤
          M * b.t^2 * (size x u)^k

def RowGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν i, BranchData C D ν i → ∀ β : ℝ,
    (∀ x ∈ tangent d, let y := C.proj D x
      ∀ u ∈ C.face D ν β i y,
        C.projectedMean D ν β i y = C.proj D (C.drift D x u) ∧
        C.correction D (C.bias D ν β i) x u =
          C.stateRow D ν β i y x + C.actionRow D ν β i y u + C.skewTerm D ν β i y) ∧
    ∀ y ∈ C.visible D,
      (∃ L : V d →ₗ[ℝ] ℝ, C.B0 D ν β i y = L) ∧
      (∃ L : V d →ₗ[ℝ] ℝ, C.d0 D ν β i y = L) ∧
      C.B0 D ν β i y C.p = 0 ∧
      ∀ x ∈ tangent d, C.B0 D ν β i y x = C.stateRow D ν β i y x +
        C.Ykernel D ν β i (fun z => C.B0 D ν β i z (C.A D x)) y

/-- Attainment by lifting a stationary projected minimizer back to E.
Only the projected law is required to be unique. -/
def LiftingGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, BranchData C D ν .optimum → ∀ β : ℝ,
    (∀ ρ ∈ C.occupations D ν β, ρ.fst.map (C.proj D) = projectedLaw C D ν β .optimum) ∧
    ∀ σ, C.LinearSelects D ν β σ →
      ∃ ρ ∈ C.occupations D ν β, (∀ᵐ z ∂ρ, z.2 = σ z.1) ∧
        C.SOpt D ν β = ∫ z, C.optIntegrand D ν β z ∂ρ

def secondSeries (ν β : ℝ) (i : Branch) (y : V d) (n : ℕ) : ℝ :=
  (C.Ykernel D ν β i)^[n] (C.secondCost D ν β i) y - S C D ν β i
def secondBias (ν β : ℝ) (i : Branch) (x : V d) : ℝ :=
  C.B0 D ν β i (C.proj D x) x + ∑' n, secondSeries C D ν β i (C.proj D x) n
def secondObjective (ν β : ℝ) (i : Branch) (x u : V d) : ℝ :=
  C.correction D (C.bias D ν β i) x u + C.smooth D (secondBias C D ν β i) (C.drift D x u)
def growth : Branch → ℕ
  | .priority => 2
  | .optimum => 1

def SecondPoissonGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν i, BranchData C D ν i →
  ∀ R : ℝ, 0 < R → ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ r < 1 ∧ ∀ β : ℝ, |β| ≤ R →
    let W := secondBias C D ν β i
    ContDiff ℝ ∞ (C.smooth D W) ∧
    (∀ y ∈ C.visible D, Summable (secondSeries C D ν β i y) ∧
      ∀ n, |secondSeries C D ν β i y n| ≤ M * r^n * (1 + ‖y‖^(growth i))) ∧
    ∀ x ∈ tangent d, let y := C.proj D x
    let Φ := secondObjective C D ν β i x
    Integrable (fun z => W (x+z)) (C.noise D) ∧ |W x| ≤ M * (1 + ‖x‖^(growth i)) ∧
      IsLeast (Φ '' C.face D ν β i y) (W x + S C D ν β i) ∧
      ∀ u ∈ C.face D ν β i y,
        (Φ u = W x + S C D ν β i ↔
          IsLeast (C.linearValues D ν β i y) (C.d0 D ν β i y u))

/-- Characterize the regression matrix only on the visible space. -/
def RegressionGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν i, BranchData C D ν i →
    ∃ L : V d →ₗ[ℝ] V d, (∀ y ∈ C.visible D,
      L (C.proj D (linear (C.cov D) y)) = linear (C.cov D) y) ∧
    ∀ β : ℝ, ∀ m ∈ tangent d,
      let g := fun z => C.B0 D ν β i (C.proj D (m+z)) (m + L (C.proj D z)) +
        ∑' n, secondSeries C D ν β i (C.proj D (m+z)) n
      Integrable g (C.noise D) ∧
        C.smooth D (secondBias C D ν β i) m = ∫ z, g z ∂C.noise D

def SecondSamplingGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν i, BranchData C D ν i →
  ∀ R : ℝ, 0 < R → ∃ (M c : ℝ) (k : ℕ), 0 < M ∧ 0 < c ∧
    ∀ b : Budget, window C.q R b → ∀ m l, Feasible b m l →
      let x := C.X b m
      let u := C.U b m l
      let W := secondBias C D ν (b.beta C.q) i
      let err := |PN C D b m l W - C.smooth D W (C.drift D x u)|
      (i = .priority → err ≤ M * b.t * (size x u)^k) ∧
      (i = .optimum → ∀ r, size x u ≤ r →
        err ≤ M * b.t * Real.exp (M*r^2) + M * Real.exp (-c*r^2))

end Support

end Whittle
