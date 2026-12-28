/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Gaussian

/-! # Causal Gaussian control with unrestricted actions and extended costs (§5) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

/-- A strategic measure records the entire trajectory of states and chosen actions.
The prefix in the independence constraint includes the current decision. -/
abbrev Path (d : ℕ) := ℕ → V d × V d
abbrev ControlLaw (d : ℕ) := Measure (Path d)
abbrev Selector (d : ℕ) := V d → V d
variable {d : ℕ}
def pastThrough (n : ℕ) (ω : Path d) : Fin (n+1) → V d × V d := fun k => ω k.val

namespace Cut
variable (C : Cut d) (D : Arm d)

def innovation (n : ℕ) (ω : Path d) : V d :=
  (ω (n+1)).1 - C.drift D (ω n).1 (ω n).2

/-- Equality of joint laws says that the noise conditional on all observations and
actions so far is exactly N(0,Γ). Randomization is unrestricted. There is no
capacity constraint, integrability restriction or stationarity requirement. -/
def Admissible (β : ℝ) (x : V d) (ρ : ControlLaw d) : Prop :=
  IsProbabilityMeasure ρ ∧ (∀ᵐ ω ∂ρ, (ω 0).1 = x) ∧ ∀ n : ℕ,
    (∀ᵐ ω ∂ρ, (ω n).1 ∈ tangent d ∧ (ω n).2 ∈ C.actions β (ω n).1) ∧
    ρ.map (fun ω => (pastThrough n ω, C.innovation D n ω)) =
      (ρ.map (pastThrough n)).prod (C.noise D)

def follows (σ : Selector d) (ρ : ControlLaw d) : Prop :=
  ∀ n, ∀ᵐ ω ∂ρ, (ω n).2 = σ (ω n).1

/-- Nonnegative under (5.1). An infinite expected stage cost stays infinite. -/
def expectedCost (ν : ℝ) (ρ : ControlLaw d) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (dot (C.cost D ν) (ω n).2) ∂ρ

def average (ν : ℝ) (ρ : ControlLaw d) (n : ℕ) : ℝ≥0∞ :=
  (∑ k ∈ Finset.range n, C.expectedCost D ν ρ k) / n

def infUpper (ν β : ℝ) (x : V d) : ℝ≥0∞ :=
  ⨅ ρ, ⨅ (_ : C.Admissible D β x ρ), limsup (C.average D ν ρ) atTop
def infLower (ν β : ℝ) (x : V d) : ℝ≥0∞ :=
  ⨅ ρ, ⨅ (_ : C.Admissible D β x ρ), liminf (C.average D ν ρ) atTop

/-- Theorem 5.1 asserts equality to ofReal JOpt from every x, including zero. -/
def JOpt (ν β : ℝ) : ℝ := (C.infUpper D ν β 0).toReal
def leadOpt (ν β : ℝ) : ℝ := C.JOpt D ν β - C.k D ν β

def discounted (ν β θ : ℝ) (x : V d) : ℝ≥0∞ :=
  ⨅ ρ, ⨅ (_ : C.Admissible D β x ρ),
    ∑' n : ℕ, ENNReal.ofReal θ ^ n * C.expectedCost D ν ρ n

def relative (ν β θ : ℝ) (x : V d) : ℝ :=
  (C.discounted D ν β θ x).toReal - (C.discounted D ν β θ 0).toReal

/-- Locally uniform subsequential limit on E of normalized discounted values. -/
def DiscountLimit (ν β : ℝ) (v : V d → ℝ) : Prop :=
  ∃ θ : ℕ → ℝ, (∀ n, θ n ∈ Set.Ioo 0 1) ∧ Tendsto θ atTop (𝓝 1) ∧
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ x ∈ tangent d, ‖x‖ ≤ R → |C.relative D ν β (θ n) x - v x| < ε

def v (ν β : ℝ) (x : V d) : ℝ :=
  Classical.epsilon (C.DiscountLimit D ν β) ((tangent d).starProjection x)

def smooth (h : V d → ℝ) (m : V d) : ℝ := ∫ z, h (m + z) ∂C.noise D
def objective (ν β : ℝ) (x u : V d) : ℝ :=
  dot (C.cost D ν) u + C.smooth D (C.v D ν β) (C.drift D x u)
def residual (ν β : ℝ) (x u : V d) : ℝ :=
  C.objective D ν β x u - (C.JOpt D ν β + C.v D ν β x)

/-- IsLeast includes attainment on the entire unbounded action set (5.2). -/
def ACOE (ν β : ℝ) : Prop :=
  ∀ x ∈ tangent d, IsLeast (C.objective D ν β x '' C.actions β x)
    (C.JOpt D ν β + C.v D ν β x)

def minimizers (ν β : ℝ) (x : V d) : Set (V d) :=
  {u ∈ C.actions β x | C.residual D ν β x u = 0}
def Selects (ν β : ℝ) (σ : Selector d) : Prop :=
  Measurable σ ∧ ∀ x ∈ tangent d, σ x ∈ C.minimizers D ν β x

def OptimalSelector (ν β : ℝ) (σ : Selector d) : Prop :=
  ∀ x ∈ tangent d, (∃ ρ, C.Admissible D β x ρ ∧ follows σ ρ) ∧
    ∀ ρ, C.Admissible D β x ρ → follows σ ρ →
      Tendsto (C.average D ν ρ) atTop (𝓝 (ENNReal.ofReal (C.JOpt D ν β)))
end Cut

end Whittle
