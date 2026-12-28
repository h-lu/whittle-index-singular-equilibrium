/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Population

/-! # Zero-sum fluctuations, observable directions and Gaussian recursion (§4) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {d : ℕ}

/-- Full zero-sum space with the ambient Euclidean norm. -/
def tangent (d : ℕ) : Submodule ℝ (V d) :=
  LinearMap.ker (∑ i : State d, (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)

def linear (S : Mat d) : V d →ₗ[ℝ] V d := Matrix.toEuclideanLin S

def carriedBy (K : Submodule ℝ (V d)) (μ : Measure (V d)) : Prop :=
  ∀ᵐ x ∂μ, x ∈ K

def catCov (p : V d) : Mat d := Matrix.of fun i k =>
  (if i = k then p i else 0) - p i * p k

namespace Cut
variable (C : Cut d) (D : Arm d)

/-- The two operators on columns in (4.5). -/
def A : V d →ₗ[ℝ] V d := linear (D.transition C.high).transpose
def change (i : State d) : V d := D.row i (!C.high i) - D.row i (C.high i)
def B : V d →ₗ[ℝ] V d := linear (Matrix.of fun i k => C.change D k i)
def drift (x u : V d) : V d := C.A D x + C.B D u

/-- The kernel invisible to every future budget under common actions, (4.9).
The zeroth power includes the current observation. -/
def invisible : Submodule ℝ (V d) :=
  tangent d ⊓ ⨅ n : ℕ, LinearMap.ker ((innerSL ℝ C.H).toLinearMap.comp (C.A D ^ n))

def visible : Submodule ℝ (V d) := tangent d ⊓ (C.invisible D)ᗮ
def proj : V d →L[ℝ] V d := (C.visible D).starProjection

def cov : Mat d := ∑ i, C.p i • catCov (D.row i (C.high i))
def noise : Measure (V d) := multivariateGaussian 0 (C.cov D)

/-- (4.10) is surjectivity after projection. The covariance may be singular on E. -/
def Rank : Prop := ∀ y ∈ C.visible D, ∃ z : V d, C.proj D (linear (C.cov D) z) = y

def actions (β : ℝ) (x : V d) : Set (V d) :=
  {u | (∀ i, 0 ≤ u i) ∧ dot C.s u = β - dot C.H x}

def w (β : ℝ) (x : V d) : V d :=
  max (dot C.H x - β) 0 • e C.j + max (β - dot C.H x) 0 • e C.ell
def f (β : ℝ) (x : V d) : V d := C.drift D x (C.w β x)

def Q (β : ℝ) (h : V d → ℝ) (x : V d) : ℝ :=
  ∫ z, h (C.f D β x + z) ∂C.noise D

/-- Independent, fresh noise under the transition in (4.8). -/
def WInvariant (β : ℝ) (μ : Measure (V d)) : Prop :=
  IsProbabilityMeasure μ ∧ carriedBy (tangent d) μ ∧
  (μ.prod (C.noise D)).map (fun a => C.f D β a.1 + a.2) = μ

def mu (β : ℝ) : Measure (V d) := Classical.epsilon (C.WInvariant D β)
def wCost (ν β : ℝ) (x : V d) : ℝ := dot (C.cost D ν) (C.w β x)
def JW (ν β : ℝ) : ℝ := ∫ x, C.wCost D ν β x ∂C.mu D β
def leadW (ν β : ℝ) : ℝ := C.JW D ν β - C.k D ν β
end Cut

/-- Weak convergence and convergence of every positive absolute moment.
Integrability and probability are explicit to exclude totalized integral defaults. -/
def LawLimit (laws : ℕ → Measure (V d)) (μ : Measure (V d)) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ n, IsProbabilityMeasure (laws n)) ∧
  (∀ g : V d → ℝ, Continuous g → (∃ L : ℝ, ∀ x, |g x| ≤ L) →
    Tendsto (fun n => ∫ x, g x ∂laws n) atTop (𝓝 (∫ x, g x ∂μ))) ∧
  ∀ r : ℝ, 0 < r →
    Integrable (fun x => ‖x‖ ^ r) μ ∧ (∀ n, Integrable (fun x => ‖x‖ ^ r) (laws n)) ∧
    Tendsto (fun n => ∫ x, ‖x‖ ^ r ∂laws n) atTop (𝓝 (∫ x, ‖x‖ ^ r ∂μ))

end Whittle
