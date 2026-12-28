/- Canonical comparison for frozen supporting propositions of the Whittle paper. See NOTICE and obligations.tsv. -/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

public import Mathlib.Analysis.Convex.Function

public import Mathlib.Analysis.Calculus.ContDiff.Defs

public import Mathlib.Probability.Distributions.Binomial

public import Mathlib.Tactic.NormNum

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

@[expose] public section

noncomputable section

set_option autoImplicit false

set_option maxRecDepth 4096

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

abbrev State (d : ℕ) := Fin d

abbrev V (d : ℕ) := EuclideanSpace ℝ (State d)

abbrev Mat (d : ℕ) := Matrix (State d) (State d) ℝ

variable {d : ℕ}

def vec (x : State d → ℝ) : V d := WithLp.toLp (↑(2 : ℕ)) x

def e (i : State d) : V d := EuclideanSpace.single i 1

def dot (x y : V d) : ℝ := ∑ i, x i * y i

def mass (x : V d) : ℝ := ∑ i, x i

def simplex (x : V d) : Prop := (∀ i, 0 ≤ x i) ∧ mass x = 1

structure Arm (d : ℕ) where
  P : Bool → Mat d
  r : Bool → State d → ℝ

abbrev Rule (d : ℕ) := State d → Bool

def bit (a : Bool) : ℝ := if a then 1 else 0

namespace Arm

variable (D : Arm d)

def row (i : State d) (a : Bool) : V d := vec (D.P a i)

def transition (f : Rule d) : Mat d := Matrix.of fun i k => D.P (f i) i k

def Stochastic : Prop := 0 < d ∧ ∀ i a, simplex (D.row i a)

def Recurrent : Prop := ∀ f, ∃ n : ℕ, 0 < n ∧ ∀ i k, 0 < (D.transition f ^ n) i k

def charged (ν : ℝ) (h : V d) (i : State d) (a : Bool) : ℝ :=
  D.r a i - ν * bit a + dot (D.row i a) h

def Bellman (ν : ℝ) (z : ℝ × V d) : Prop :=
  (∀ i : State d, i.val = 0 → z.2 i = 0) ∧
  ∀ i, z.1 + z.2 i = max (D.charged ν z.2 i false) (D.charged ν z.2 i true)

def optimalAction (ν : ℝ) (i : State d) (a : Bool) : Prop :=
  ∃ z, D.Bellman ν z ∧ z.1 + z.2 i = D.charged ν z.2 i a

def Indexable : Prop := ∀ ν ν' : ℝ, ν < ν' → ∀ i,
  D.optimalAction ν i false → D.optimalAction ν' i false

def index (i : State d) : ℝ := sInf {ν | D.optimalAction ν i false}

def Standard : Prop := D.Stochastic ∧ D.Recurrent ∧ D.Indexable ∧ Antitone D.index

def allocation (α : ℝ) (m : V d) (i : State d) : ℝ :=
  min (m i) (max (α - ∑ k ∈ Finset.Iio i, m k) 0)

def fluid (α : ℝ) (m : V d) : V d :=
  ∑ i, ((m i - allocation α m i) • D.row i false + allocation α m i • D.row i true)

def Fixed (q : ℝ) (p : V d) : Prop :=
  0 < q ∧ q < 1 ∧ simplex p ∧ D.fluid q p = p

end Arm

structure Cut (d : ℕ) where
  q : ℝ
  p : V d
  j : State d
  ell : State d

def atCut (q : ℝ) (p : V d) (j : State d) : Prop := (∑ i ∈ Finset.Iic j, p i) = q

namespace Cut

variable (C : Cut d) (D : Arm d)

def Singular : Prop :=
  D.Fixed C.q C.p ∧ C.ell.val = C.j.val + 1 ∧ atCut C.q C.p C.j

def high (i : State d) : Bool := decide (i ≤ C.j)

def H : V d := vec fun i => bit (C.high i)

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

structure Budget where
  N : ℕ
  K : ℕ
  pos : 0 < K
  lt : K < N

namespace Budget

variable (b : Budget)

def t : ℝ := (Real.sqrt b.N)⁻¹

end Budget

abbrev Pop (d : ℕ) (b : Budget) := Fin b.N → State d

abbrev Move (b : Budget) := {a : Finset (Fin b.N) // a.card = b.K}

variable {d : ℕ} {b : Budget}

def act (a : Move b) (l : Fin b.N) : Bool := decide (l ∈ a.val)

namespace Arm

variable (D : Arm d)

def step (x : Pop d b) (a : Move b) (y : Pop d b) : ℝ :=
  ∏ l, D.P (act a l) (x l) (y l)

end Arm

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

abbrev Counts (d : ℕ) := State d → ℕ

variable {d : ℕ} {b : Budget}

def counts (x : Pop d b) : Counts d := fun i => (Finset.univ.filter (x · = i)).card

def activeCounts (x : Pop d b) (a : Move b) : Counts d :=
  fun i => (a.val.filter (x · = i)).card

def proportions (b : Budget) (m : Counts d) : V d := vec fun i => (m i : ℝ) / b.N

def ValidCounts (b : Budget) (m : Counts d) : Prop := ∑ i, m i = b.N

def Feasible (b : Budget) (m l : Counts d) : Prop :=
  ValidCounts b m ∧ (∀ i, l i ≤ m i) ∧ (∑ i, l i) = b.K

def groupSize (m l : Counts d) (i : State d) (a : Bool) : ℕ :=
  if a then l i else m i - l i

abbrev Draws (m l : Counts d) :=
  (i : State d) → (a : Bool) → Fin (groupSize m l i a) → State d

def destinations {m l : Counts d} (y : Draws m l) : Counts d := fun k =>
  ∑ i, ∑ a, (Finset.univ.filter (fun r => y i a r = k)).card

namespace Arm

variable (D : Arm d)

def drawWeight {m l : Counts d} (y : Draws m l) : ℝ :=
  ∏ i, ∏ a, ∏ r, D.P a i (y i a r)

end Arm

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ}

def tangent (d : ℕ) : Submodule ℝ (V d) :=
  LinearMap.ker (∑ i : State d, (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)

def linear (S : Mat d) : V d →ₗ[ℝ] V d := Matrix.toEuclideanLin S

def carriedBy (K : Submodule ℝ (V d)) (μ : Measure (V d)) : Prop :=
  ∀ᵐ x ∂μ, x ∈ K

def catCov (p : V d) : Mat d := Matrix.of fun i k =>
  (if i = k then p i else 0) - p i * p k

namespace Cut

variable (C : Cut d) (D : Arm d)

def A : V d →ₗ[ℝ] V d := linear (D.transition C.high).transpose

def change (i : State d) : V d := D.row i (!C.high i) - D.row i (C.high i)

def B : V d →ₗ[ℝ] V d := linear (Matrix.of fun i k => C.change D k i)

def drift (x u : V d) : V d := C.A D x + C.B D u

def invisible : Submodule ℝ (V d) :=
  tangent d ⊓ ⨅ n : ℕ, LinearMap.ker ((innerSL ℝ C.H).toLinearMap.comp (C.A D ^ n))

def visible : Submodule ℝ (V d) := tangent d ⊓ (C.invisible D)ᗮ

def proj : V d →L[ℝ] V d := (C.visible D).starProjection

def cov : Mat d := ∑ i, C.p i • catCov (D.row i (C.high i))

def noise : Measure (V d) := multivariateGaussian 0 (C.cov D)

def Rank : Prop := ∀ y ∈ C.visible D, ∃ z : V d, C.proj D (linear (C.cov D) z) = y

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ}

namespace Cut

variable (C : Cut d)

def X (b : Budget) (m : Counts d) : V d := b.t⁻¹ • (proportions b m - C.p)

def changes (m l : Counts d) : Counts d :=
  fun i => if C.high i then m i - l i else l i

def U (b : Budget) (m l : Counts d) : V d :=
  vec fun i => b.t * C.changes m l i

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ}

namespace Cut

variable (C : Cut d) (D : Arm d)

def baseCov (i : State d) : Mat d := catCov (D.row i (C.high i))

def deltaCov (i : State d) : Mat d := catCov (D.row i (!C.high i)) - C.baseCov D i

def dotCov (x u : V d) : Mat d :=
  (∑ i, x i • C.baseCov D i) + ∑ i, u i • C.deltaCov D i

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ} (C : Cut d) (D : Arm d)

def drawLaw {α : Type} [MeasurableSpace α] {m l : Counts d} (f : Draws m l → α) : Measure α :=
  Measure.sum fun y : Draws m l => ENNReal.ofReal (D.drawWeight y) • Measure.dirac (f y)

def xi (b : Budget) {m l : Counts d} (y : Draws m l) : V d :=
  C.X b (destinations y) - C.drift D (C.X b m) (C.U b m l)

def part (b : Budget) (changed : Bool) {m l : Counts d} (y : Draws m l) : V d :=
  b.t • ∑ i, let a := if changed then !C.high i else C.high i
             ∑ r, (e (y i a r) - D.row i a)

def xiLaw (b : Budget) (m l : Counts d) : Measure (V d) :=
  drawLaw D (fun y : Draws m l => xi C D b y)

def partLaw (b : Budget) (m l : Counts d) (changed : Bool) : Measure (V d) :=
  drawLaw D (fun y : Draws m l => part C D b changed y)

def centeredCov (ρ : Measure (V d)) (S : Mat d) : Prop :=
  IsProbabilityMeasure ρ ∧ carriedBy (tangent d) ρ ∧ Integrable (fun z => ‖z‖^2) ρ ∧
    (∫ z, z ∂ρ) = 0 ∧ ∀ i j, (∫ z, z i * z j ∂ρ) = S i j

def actualCov (b : Budget) (m l : Counts d) : Mat d :=
  C.cov D + b.t • C.dotCov D (C.X b m) (C.U b m l)

def ConditionalNoiseGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d),
  D.Standard → C.Singular D → ∀ (b : Budget) m l, Feasible b m l →
    (∀ y : Draws m l, xi C D b y = part C D b false y + part C D b true y) ∧
    drawLaw D (fun y : Draws m l => (part C D b false y, part C D b true y)) =
      (partLaw C D b m l false).prod (partLaw C D b m l true) ∧
    (actualCov C D b m l).PosSemidef ∧
    centeredCov (xiLaw C D b m l) (actualCov C D b m l) ∧
    centeredCov (partLaw C D b m l false)
      (C.cov D + b.t • ∑ i, (C.X b m i - C.U b m l i) • C.baseCov D i) ∧
    centeredCov (partLaw C D b m l true)
      (b.t • ∑ i, C.U b m l i • catCov (D.row i (!C.high i))) ∧
    ∀ (x : Pop d b) (a : Move b), counts x = m → activeCounts x a = l →
      ∀ g : V d → ℝ, (∑ y, D.step x a y *
        g (C.X b (counts y) - C.drift D (C.X b m) (C.U b m l))) =
          ∫ z, g z ∂xiLaw C D b m l

def Coupling (μ ν : Measure (V d)) (ρ : Measure (V d × V d)) : Prop :=
  IsProbabilityMeasure ρ ∧ ρ.fst = μ ∧ ρ.snd = ν

def RMS (μ ν : Measure (V d)) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∃ ρ, Coupling μ ν ρ ∧
    Integrable (fun z => ‖z.1 - z.2‖^2) ρ ∧ (∫ z, ‖z.1 - z.2‖^2 ∂ρ) ≤ ε^2

def size (x u : V d) : ℝ := 1 + ‖x‖ + ‖u‖

def Lemma_4_3 : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  ∃ M : ℝ, 0 < M ∧ ∀ (b : Budget) m l, Feasible b m l →
    let Λ := size (C.X b m) (C.U b m l)
    let μ := xiLaw C D b m l
    RMS μ (C.noise D) (M * Real.sqrt b.t * Λ) ∧
    (C.Rank D → RMS (μ.map (C.proj D)) ((C.noise D).map (C.proj D)) (M * b.t * Λ)) ∧
    RMS (partLaw C D b m l false) (C.noise D) (M * b.t * Λ) ∧
    RMS μ (multivariateGaussian 0 (actualCov C D b m l)) (M * b.t)

def BinomialGoal : Prop := ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 →
  ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 0 < n →
    let s := Real.sqrt (n * (p : ℝ) * (1 - (p : ℝ)))
    ∃ ρ : Measure (ℕ × ℝ), IsProbabilityMeasure ρ ∧ ρ.fst = binomial n p ∧
      ρ.snd = gaussianReal 0 1 ∧
      Integrable (fun z => ((z.1 : ℝ) - n * (p : ℝ) - s * z.2)^2) ρ ∧
      (∫ z, ((z.1 : ℝ) - n * (p : ℝ) - s * z.2)^2 ∂ρ) ≤ M

def categoryLaw (p : V d) (n : ℕ) : Measure (V d) :=
  Measure.sum fun y : Fin n → State d =>
    ENNReal.ofReal (∏ r, p (y r)) • Measure.dirac (∑ r, (e (y r) - p))

def CategoricalGoal : Prop :=
  ∀ (d : ℕ) (p : V d), simplex p → ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
    RMS (categoryLaw p n) (multivariateGaussian 0 ((n : ℝ) • catCov p)) M

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

inductive Branch where
  | priority
  | optimum

namespace Cut

variable {d : ℕ} (C : Cut d) (D : Arm d)

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace Support.Lattice

variable {d k : ℕ} (C : Cut d) (D : Arm d)

structure Roots (d k : ℕ) where
  root : State d → State d
  vertex : State k → State d

namespace Roots

variable (R : Roots d k)

end Roots

end Support.Lattice

end Whittle

namespace Whittle.Proofs

theorem supportSampling : Whittle.Support.ConditionalNoiseGoal ∧
  Whittle.Support.Lemma_4_3 ∧
  Whittle.Support.BinomialGoal ∧
  Whittle.Support.CategoricalGoal := by
  sorry

end Whittle.Proofs
