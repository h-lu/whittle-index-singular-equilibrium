/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Scaling
public import Whittle.Control

/-! # Integer rounding near equilibrium and finite return blocks away from it (§5.3) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {d : ℕ} {b : Budget}

/-- Raise only nonintegral coordinates, and only on the required side of the signed
constraint. Exact totals come from the chosen K-element move. -/
def rounding (z sign : V d) (target : ℝ) (l : Counts d) : Prop :=
  let f := vec fun i => (⌊z i⌋₊ : ℝ)
  let deficit := target - dot sign f
  dot sign (vec fun i => l i) = target ∧
  ∀ i, l i = ⌊z i⌋₊ ∨
    (l i = ⌊z i⌋₊ + 1 ∧ f i < z i ∧ 0 < sign i * deficit)

namespace Cut
variable (C : Cut d)

def tau (x : V d) : ℝ := sSup (Set.range fun i => -x i / C.p i)
def residualMass (x : V d) : V d := x + C.tau x • C.p
def returnChanges (x : V d) : V d := vec fun i => |C.q - C.H i| * C.residualMass x i
def returnDrift (D : Arm d) (x : V d) : V d :=
  let S := (1 - C.q) • D.P false + C.q • D.P true
  linear S.transpose (C.residualMass x) - C.tau x • C.p

/-- Retain the aligned threshold mass. On the remainder, activate fraction q.
Correct to K/N within capacities in state order, before rounding active counts. -/
def returnPlan (b : Budget) (m : Counts d) : V d :=
  let p := proportions b m
  let x := p - C.p
  let a := vec fun i => (1 - C.tau x) * C.H i * C.p i + C.q * C.residualMass x i
  vec fun i => b.N * (a i + Arm.allocation (b.alpha - C.q) (p - a) i -
    Arm.allocation (C.q - b.alpha) a i)

/-- Remaining compulsory steps before the next decision. A far decision starts
a block of length h, including that decision's step. -/
def timer (r : ℝ) (h : ℕ) : Past d b → ℕ
  | [] => 0
  | (x, _) :: hist =>
    let left := timer r h hist
    if 0 < left then left - 1
    else if r / b.t < ‖C.X b (counts x)‖ then h - 1 else 0

def Implements (b : Budget) (σ : Selector d) (r : ℝ) (h : ℕ) (π : Policy d b) : Prop :=
  ∃ table : ℕ → Counts d → Counts d, ∀ hist x, ∀ a ∈ (π hist x).support,
    let m := counts x
    let l := activeCounts x a
    let left := C.timer r h hist
    l = table left m ∧ Feasible b m l ∧
    if left = 0 ∧ ‖C.X b m‖ ≤ r / b.t then
      rounding (b.t⁻¹ • σ (C.X b m)) C.s
        ((b.K : ℝ) - ∑ i, C.H i * m i) (C.changes m l)
    else rounding (C.returnPlan b m) (vec fun _ => 1) b.K l

def ReturnBlock (D : Arm d) (h : ℕ) : Prop :=
  0 < h ∧ ∃ k : ℕ, 0 < k ∧ k ∣ h ∧
    ∀ x ∈ tangent d, ‖(C.returnDrift D)^[k] x‖ ≤ ‖x‖ / natReal 2

/-- A single implemented policy for all initial laws. Its expected Cesàro
averages converge and its per-arm relaxation loss obeys the stated test. -/
def Achieves (D : Arm d) (b : Budget) (σ : Selector d) (r : ℝ) (h : ℕ)
    (test : ℝ → Prop) : Prop :=
  ∃ π, C.Implements b σ r h π ∧ ∀ ι : Initial d b,
    Tendsto (D.cesaro π ι) atTop (𝓝 (D.upper π ι)) ∧
    test (D.relaxed b.alpha - D.upper π ι)

open Classical in
def kappa (D : Arm d) : ℝ := if C.Rank D then 1 else ratio 1 2
end Cut

end Whittle
