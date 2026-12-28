/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Fluid
public import Whittle.Scaling

/-! # Open obligations for prices, finite changes and loss identities (§4.1–2) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support
variable {d : ℕ} (C : Cut d) (D : Arm d)

def resolvent (x : V d) : V d := ∑' n : ℕ, (C.A D ^ n) x
def psi (x : V d) : ℝ := dot C.H (resolvent C D x)
def gamma : V d := vec fun i => C.s i + psi C D (C.change D i)
def slope (i : State d) : ℝ := C.s i * gamma C D i
def BothPositive : Prop := 0 < slope C D C.j ∧ 0 < slope C D C.ell

def StableMatrixGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  C.A D C.p = C.p ∧ dot C.H C.p = C.q ∧
  (∀ i, C.change D i ∈ tangent d) ∧ (∀ u, C.B D u ∈ tangent d) ∧
  (∃ L r : ℝ, 0 < L ∧ 0 < r ∧ r < 1 ∧ ∀ x ∈ tangent d, ∀ n : ℕ,
    ‖(C.A D ^ n) x‖ ≤ L * r^n * ‖x‖) ∧
  ∀ x ∈ tangent d, C.A D x ∈ tangent d ∧ Summable (fun n : ℕ => (C.A D ^ n) x) ∧
    ∀ z, z = resolvent C D x ↔ z ∈ tangent d ∧ z - C.A D z = x

/-- Extend the threshold rule beyond its optimality interval. This defines
the slope in (4.1) even when the two endpoint prices agree. -/
def Evaluates (ν : ℝ) (z : ℝ × V d) : Prop :=
  (∀ i : State d, i.val = 0 → z.2 i = 0) ∧
  ∀ i, z.1 + z.2 i = D.charged ν z.2 i (C.high i)
def extendedCost (ν : ℝ) (z : ℝ × V d) (i : State d) : ℝ :=
  z.1 + z.2 i - D.charged ν z.2 i (!C.high i)

def PriceGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  (∀ ν, ∃! z, Evaluates C D ν z) ∧
  (∀ ν ξ z z', Evaluates C D ν z → Evaluates C D ξ z' →
    ∀ i, extendedCost C D ξ z' i - extendedCost C D ν z i = (ξ-ν) * gamma C D i) ∧
  (∀ ν ∈ C.prices D, Evaluates C D ν (D.gh ν) ∧
    C.cost D ν C.j = slope C D C.j * (D.index C.j - ν) ∧
    C.cost D ν C.ell = slope C D C.ell * (ν - D.index C.ell)) ∧
  ((D.Uniform C.q C.p ∨ ∃ ν, C.Strict D ν) → BothPositive C D) ∧
  ∀ β x, x ∈ tangent d → ∀ u ∈ C.actions β x,
    dot (gamma C D) u = β + psi C D (C.drift D x u - x)

def QuotaShiftGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  BothPositive C D → ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < |δ| → |δ| < r →
    let i := if 0 < δ then C.ell else C.j
    let a := |δ| / slope C D i
    let p := C.p + a • resolvent C D (C.change D i)
    D.Fixed (C.q + δ) p ∧ Regular (C.q + δ) p ∧
      priorityMass (C.q + δ) p i (!C.high i) = a ∧
      (∀ j, j ≠ i → priorityMass (C.q + δ) p j (!C.high j) = 0) ∧
      D.relaxed (C.q + δ) = D.relaxed C.q + D.index i * δ

/-- The lattice and the upper capacities, in addition to the affine constraint,
characterize the image of all feasible integer count allocations. -/
def IntegerActionsGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard →
  C.Singular D → ∀ (b : Budget) (m : Counts d), ValidCounts b m →
    C.X b m ∈ tangent d ∧
    (∀ l l', Feasible b m l → Feasible b m l' → C.U b m l = C.U b m l' → l = l') ∧
    ∀ u : V d, (∃ l, Feasible b m l ∧ u = C.U b m l) ↔
        u ∈ C.actions (b.beta C.q) (C.X b m) ∧
        ∀ i, b.t * u i ≤ proportions b m i ∧ ∃ k : ℕ, u i / b.t = (k : ℝ)

def LocalPriorityGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard →
  C.Singular D → (∀ β x, C.w β x ∈ C.actions β x) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ (b : Budget) m, ValidCounts b m →
      |b.alpha - C.q| + ‖proportions b m - C.p‖ < r →
        C.U b m (wCounts b m) = C.w (b.beta C.q) (C.X b m)

def OccupationSlackGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard →
  C.Singular D → BothPositive C D → ∃ r : ℝ, 0 < r ∧ ∀ ν ∈ C.prices D, ∀ b : Budget,
    |b.alpha - C.q| < r →
    (∀ law, D.StationaryOccupation b law →
      (D.relaxed b.alpha - ∫ z, countReward D b z.1 z.2 ∂law.toMeasure) / b.t =
        (∫ z, dot (C.cost D ν) (C.U b z.1 z.2) ∂law.toMeasure) - C.k D ν (b.beta C.q)) ∧
    ∀ z, D.feasibleLP b.alpha z →
      (D.relaxed b.alpha - D.payoffLP z) / b.t =
        (∑ i, C.cost D ν i * z i (!C.high i)) / b.t - C.k D ν (b.beta C.q)

end Support

end Whittle
