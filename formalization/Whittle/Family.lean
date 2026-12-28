/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Gaussian

/-! # The three-state optimality boundary (§6.3) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Family
def a : ℝ := 2/5
def d0 (lam : ℝ) : ℝ := lam - a
def row (u : ℝ) : State 3 → ℝ := ![u, (1-u)/4, 3*(1-u)/4]
def arm (lam χ : ℝ) : Arm 3 where
  P active := Matrix.of ![row (1/5), row (if active then 1/10 + d0 lam else 1/10), row (23/30)]
  r active := if active then ![1, -d0 lam / (1+a), -χ] else 0
def cut : Cut 3 := ⟨3/7, vec ![3/7, 1/7, 3/7], 0, 1⟩
def parameters (lam χ : ℝ) : Prop :=
  a < lam ∧ lam < 13/10 ∧ 0 < χ ∧ χ ≤ 1
end Family

end Whittle
