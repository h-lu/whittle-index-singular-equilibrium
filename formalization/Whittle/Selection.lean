/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Second

/-! # The projected kernel and the linear choice in (7.9)–(7.11) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

inductive Branch where
  | priority
  | optimum

namespace Cut
variable {d : ℕ} (C : Cut d) (D : Arm d)

def bias (ν β : ℝ) : Branch → V d → ℝ
  | .priority => C.hW D ν β
  | .optimum => C.v D ν β

def face (ν β : ℝ) (i : Branch) (y : V d) : Set (V d) :=
  match i with
  | .priority => {C.w β y}
  | .optimum => C.minimizers D ν β y

/-- The choice here only defines F. Common projected mean for all minimizers
and nonemptiness of the face must be proved. -/
def projectedMean (ν β : ℝ) (i : Branch) (y : V d) : V d :=
  C.proj D (C.drift D y (Classical.epsilon (fun u => u ∈ C.face D ν β i y)))

def nextY (ν β : ℝ) (i : Branch) (y z : V d) : V d :=
  C.projectedMean D ν β i y + C.proj D z
def Ykernel (ν β : ℝ) (i : Branch) (g : V d → ℝ) (y : V d) : ℝ :=
  ∫ z, g (C.nextY D ν β i y z) ∂C.noise D

def YInvariant (ν β : ℝ) (i : Branch) (π : Measure (V d)) : Prop :=
  IsProbabilityMeasure π ∧ carriedBy (C.visible D) π ∧
  (π.prod (C.noise D)).map (fun z => C.nextY D ν β i z.1 z.2) = π

/-- a(y) takes the full state vector, including directions in K. -/
def stateRow (ν β : ℝ) (i : Branch) (y x : V d) : ℝ :=
  contract2 (∑ k, x k • C.baseCov D k) (C.projectedSmooth D (C.bias D ν β i))
    (C.projectedMean D ν β i y) / natReal 2

def actionRow (ν β : ℝ) (i : Branch) (y u : V d) : ℝ :=
  contract2 (∑ k, u k • C.deltaCov D k) (C.projectedSmooth D (C.bias D ν β i))
    (C.projectedMean D ν β i y) / natReal 2

def skewTerm (ν β : ℝ) (i : Branch) (y : V d) : ℝ :=
  contract3 (C.third D) (C.projectedSmooth D (C.bias D ν β i))
    (C.projectedMean D ν β i y) / natReal 6

/-- Apply I - p 1ᵀ before powering, as on p. 26. This acts identically on E
and kills the stationary direction. It is different from the budget projection. -/
def center (x : V d) : V d := x - mass x • C.p
def rowSeries (ν β : ℝ) (i : Branch) (y x : V d) (n : ℕ) : ℝ :=
  (C.Ykernel D ν β i)^[n] (fun z => C.stateRow D ν β i z ((C.A D ^ n) (C.center x))) y

def B0 (ν β : ℝ) (i : Branch) (y x : V d) : ℝ := ∑' n, C.rowSeries D ν β i y x n
def d0 (ν β : ℝ) (i : Branch) (y u : V d) : ℝ :=
  C.actionRow D ν β i y u +
    C.Ykernel D ν β i (fun z => C.B0 D ν β i z (C.B D u)) y

/-- The random row and its argument share the *same* innovation. -/
def cross (ν β : ℝ) (i : Branch) (y z : V d) : ℝ :=
  C.B0 D ν β i (C.nextY D ν β i y z) z

def linearValues (ν β : ℝ) (i : Branch) (y : V d) : Set ℝ :=
  C.d0 D ν β i y '' C.face D ν β i y

def secondCost (ν β : ℝ) (i : Branch) (y : V d) : ℝ :=
  C.skewTerm D ν β i y + (∫ z, C.cross D ν β i y z ∂C.noise D) +
    sInf (C.linearValues D ν β i y)

def LinearSelects (ν β : ℝ) (σ : Selector d) : Prop :=
  C.Selects D ν β σ ∧ ∀ x ∈ tangent d,
    let y := C.proj D x
    σ y = σ x ∧ IsLeast (C.linearValues D ν β .optimum y) (C.d0 D ν β .optimum y (σ x))

/-- Independent content of the reduction. Existence and attainment are conclusions. -/
def LinearFormula (ν β : ℝ) (i : Branch) (S : ℝ) : Prop :=
  (∀ y ∈ C.visible D, (∀ x, Summable (C.rowSeries D ν β i y x)) ∧
    Integrable (C.cross D ν β i y) (C.noise D) ∧
    IsLeast (C.linearValues D ν β i y) (sInf (C.linearValues D ν β i y))) ∧
  ∃ π, C.YInvariant D ν β i π ∧ (∀ π', C.YInvariant D ν β i π' → π' = π) ∧
    Integrable (C.secondCost D ν β i) π ∧ S = ∫ y, C.secondCost D ν β i y ∂π
end Cut

end Whittle
