/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Control

/-! # Deterministic comparison at zero discrepancy (§6.1) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} (C : Cut d) (D : Arm d)
def deterministicCosts (ν : ℝ) (x : V d) (n : ℕ) : ℝ :=
  C.wCost D ν 0 ((C.f D 0)^[n] x)
def DW (ν : ℝ) (x : V d) : ℝ := ∑' n, C.deterministicCosts D ν x n

def Improving (ν : ℝ) (x u : V d) : Prop :=
  x ∈ tangent d ∧ u ∈ C.actions 0 x ∧
  dot (C.cost D ν) u + C.DW D ν (C.drift D x u) < C.DW D ν x

def gainCoefficient (ν β : ℝ) : ℝ := C.JW D ν β - C.JOpt D ν β
end Cut

end Whittle
