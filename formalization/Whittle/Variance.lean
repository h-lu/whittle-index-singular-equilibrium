/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Gaussian

/-! # Variance-driven example and its scalar Poisson equation (§8) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Variance
def passive : Mat 4 := Matrix.of ![
  ![20,20,44,16], ![15,2,66,17], ![15,2,66,17], ![40,47,1,12]]
def active : Mat 4 := Matrix.of ![
  ![20,20,44,16], ![20,63,1,16], ![15,2,66,17], ![45,3,41,11]]

/-- (8.1). Both displayed integer tables are in hundredths. -/
def arm : Arm 4 where
  P a := (1/100 : ℝ) • (if a then active else passive)
  r a := if a then ![1, -1/20, -1, -1/20] else 0
def cut : Cut 4 := ⟨1/5, vec ![1/5, 16/125, 64/125, 4/25], 0, 1⟩
/-- State-to-rank vector for the list 1,4,2,3. -/
def other : State 4 → ℕ := ![0, 2, 3, 1]
def fourth : State 4 := 3
def pB : ℝ := 3/20
def pC : ℝ := 2/5
def d1 : ℝ := 1/20
def sigma : ℝ := Real.sqrt (cut.q * (1-cut.q))
def normal : Measure ℝ := gaussianReal 0 1
def move (β z : ℝ) : ℝ := d1 * max (β - z) 0

def invariant (β : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (μ.prod normal).map (fun x => move β x.1 + sigma * x.2) = μ
def mu (β : ℝ) : Measure ℝ := Classical.epsilon (invariant β)
def Q (β : ℝ) (h : ℝ → ℝ) (z : ℝ) : ℝ := ∫ g, h (move β z + sigma * g) ∂normal
def excess (β z : ℝ) : ℝ := max (z - β) 0
def series (β z : ℝ) (n : ℕ) : ℝ :=
  (Q β)^[n] (excess β) z - (Q β)^[n] (excess β) 0
def bias (β z : ℝ) : ℝ := ∑' n, series β z n
def H (β m : ℝ) : ℝ := ∫ g, bias β (m + sigma * g) ∂normal
def integrand (β z : ℝ) : ℝ := max (β - z) 0 * deriv (deriv (H β)) (move β z)
def coefficient (β : ℝ) : ℝ := d1 * (pC - pB) * ∫ z, integrand β z ∂mu β
end Variance

end Whittle
