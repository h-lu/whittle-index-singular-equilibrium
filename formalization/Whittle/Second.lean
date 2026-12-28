/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Control

/-! # Gaussian convolution, covariance and skewness corrections (§7.1) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {d : ℕ}

def catThird (p : V d) (i j k : State d) : ℝ :=
  ∑ l, p l * (e l i - p i) * (e l j - p j) * (e l k - p k)

def contract2 (S : Mat d) (h : V d → ℝ) (m : V d) : ℝ :=
  ∑ i, ∑ j, S i j * iteratedFDeriv ℝ 2 h m ![e i, e j]
def contract3 (T : State d → State d → State d → ℝ) (h : V d → ℝ) (m : V d) : ℝ :=
  ∑ i, ∑ j, ∑ k, T i j k * iteratedFDeriv ℝ 3 h m ![e i, e j, e k]

namespace Cut
variable (C : Cut d) (D : Arm d)

def baseCov (i : State d) : Mat d := catCov (D.row i (C.high i))
def deltaCov (i : State d) : Mat d := catCov (D.row i (!C.high i)) - C.baseCov D i
def dotCov (x u : V d) : Mat d :=
  (∑ i, x i • C.baseCov D i) + ∑ i, u i • C.deltaCov D i

def third (i j k : State d) : ℝ :=
  ∑ l, C.p l * catThird (D.row l (C.high l)) i j k

/-- Extend the quotient convolution constantly on orthogonal fibers before
taking derivatives. Its restriction to E is the paper's smoothed bias. -/
def projectedSmooth (h : V d → ℝ) (m : V d) : ℝ :=
  C.smooth D (h ∘ C.proj D) (C.proj D m)

/-- The two terms of (7.2). The categorical tensors live in the tangent space. -/
def correction (h : V d → ℝ) (x u : V d) : ℝ :=
  let H := C.projectedSmooth D h
  let m := C.drift D x u
  contract2 (C.dotCov D x u) H m / natReal 2 + contract3 (C.third D) H m / natReal 6

/-- Centered Poisson series of Lemma 4.4. -/
def wSeries (ν β : ℝ) (x : V d) (n : ℕ) : ℝ :=
  (C.Q D β)^[n] (C.wCost D ν β) x - C.JW D ν β
def hW (ν β : ℝ) (x : V d) : ℝ := ∑' n, C.wSeries D ν β x n
def wIntegrand (ν β : ℝ) (x : V d) : ℝ :=
  C.correction D (C.hW D ν β) x (C.w β x)
def SW (ν β : ℝ) : ℝ := ∫ x, C.wIntegrand D ν β x ∂C.mu D β

/-- The full state-action occupation set in (7.5), allowing randomized minimizers.
Only finite first moments are required. The successor uses independent full noise. -/
def occupations (ν β : ℝ) : Set (Measure (V d × V d)) :=
  {ρ | IsProbabilityMeasure ρ ∧
    Integrable (fun z => ‖z.1‖ + ‖z.2‖) ρ ∧
    (∀ᵐ z ∂ρ, z.1 ∈ tangent d ∧ z.2 ∈ C.minimizers D ν β z.1) ∧
    (ρ.prod (C.noise D)).map (fun z => C.drift D z.1.1 z.1.2 + z.2) = ρ.fst}

def optIntegrand (ν β : ℝ) (z : V d × V d) : ℝ :=
  C.correction D (C.v D ν β) z.1 z.2
def secondValues (ν β : ℝ) : Set ℝ :=
  (fun ρ => ∫ z, C.optIntegrand D ν β z ∂ρ) '' C.occupations D ν β
def SOpt (ν β : ℝ) : ℝ := sInf (C.secondValues D ν β)

def EndpointUnique : Prop :=
  ∀ i, (i = C.j ∨ i = C.ell) → ∀ k, C.cost D (D.index i) k = 0 ↔ k = i
end Cut

end Whittle
