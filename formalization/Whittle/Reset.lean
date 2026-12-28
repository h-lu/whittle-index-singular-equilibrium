/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Population
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Tactic.NormNum

/-! # The fair reset example on page 1 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Reset
def arm : Arm 2 where
  P _ := Matrix.of fun _ _ => 1/2
  r a := if a then ![1, 0] else 0
def cut : Cut 2 := ⟨1/2, vec ![1/2, 1/2], 0, 1⟩

def half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
def shortfall (b : Budget) : ℝ :=
  (∫ k : ℕ, max ((b.K : ℝ) - k) 0 ∂(binomial b.N half)) / b.N
end Reset

end Whittle
