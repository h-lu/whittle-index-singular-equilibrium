/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Counts
public import Whittle.Gaussian

/-! # Scaled counts and uniform error notation (§4.2) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {d : ℕ}
namespace Cut
variable (C : Cut d)
def X (b : Budget) (m : Counts d) : V d := b.t⁻¹ • (proportions b m - C.p)
def changes (m l : Counts d) : Counts d :=
  fun i => if C.high i then m i - l i else l i
def U (b : Budget) (m l : Counts d) : V d :=
  vec fun i => b.t * C.changes m l i
def scaledLaw (b : Budget) (π : CountLaw d) : Measure (V d) := π.toMeasure.map (C.X b)
end Cut

/-- The error is little-o uniformly over all integers in each fixed window and all starts. -/
def FirstOrder (q : ℝ) (L : Quantity d) (a : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ b : Budget,
    n₀ ≤ b.N → window q R b → ∀ ι, |L b ι - b.t * a (b.beta q)| ≤ ε * b.t

def Quadratic (q : ℝ) (L : Quantity d) (a : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 < M ∧ ∃ n₀ : ℕ, ∀ b : Budget,
    n₀ ≤ b.N → window q R b → ∀ ι, |L b ι - b.t * a (b.beta q)| ≤ M * b.t^2

end Whittle
