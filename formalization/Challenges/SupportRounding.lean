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

def natReal (n : ℕ) : ℝ := n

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

def gh (ν : ℝ) : ℝ × V d := Classical.epsilon (D.Bellman ν)

def slack (ν : ℝ) (i : State d) (a : Bool) : ℝ :=
  (D.gh ν).1 + (D.gh ν).2 i - D.charged ν (D.gh ν).2 i a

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

def s : V d := vec fun i => 1 - natReal 2 * C.H i

def cost (ν : ℝ) : V d := vec fun i => D.slack ν i (!C.high i)

def Strict (ν : ℝ) : Prop :=
  ν ∈ Set.Ioo (D.index C.ell) (D.index C.j) ∧ ∀ i, 0 < C.cost D ν i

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

def alpha : ℝ := (b.K : ℝ) / b.N

def t : ℝ := (Real.sqrt b.N)⁻¹

def beta (q : ℝ) : ℝ := ((b.K : ℝ) - b.N * q) / Real.sqrt b.N

end Budget

abbrev Pop (d : ℕ) (b : Budget) := Fin b.N → State d

abbrev Move (b : Budget) := {a : Finset (Fin b.N) // a.card = b.K}

abbrev Past (d : ℕ) (b : Budget) := List (Pop d b × Move b)

abbrev Initial (d : ℕ) (b : Budget) := PMF (Pop d b)

abbrev Policy (d : ℕ) (b : Budget) := Past d b → Pop d b → PMF (Move b)

variable {d : ℕ} {b : Budget}

def act (a : Move b) (l : Fin b.N) : Bool := decide (l ∈ a.val)

namespace Arm

variable (D : Arm d)

def step (x : Pop d b) (a : Move b) (y : Pop d b) : ℝ :=
  ∏ l, D.P (act a l) (x l) (y l)

def reward (x : Pop d b) (a : Move b) : ℝ :=
  (∑ l, D.r (act a l) (x l)) / b.N

def run (π : Policy d b) (test : Past d b → Pop d b → ℝ) :
    ℕ → Past d b → Pop d b → ℝ
  | 0, h, x => test h x
  | n+1, h, x => ∑ a : Move b, (π h x a).toReal *
      ∑ y : Pop d b, D.step x a y * run π test n ((x,a) :: h) y

def expect (π : Policy d b) (ι : Initial d b) (n : ℕ)
    (test : Past d b → Pop d b → ℝ) : ℝ :=
  ∑ x, (ι x).toReal * D.run π test n [] x

def meanReward (π : Policy d b) (ι : Initial d b) (n : ℕ) : ℝ :=
  D.expect π ι n fun h x => ∑ a, (π h x a).toReal * D.reward x a

def cesaro (π : Policy d b) (ι : Initial d b) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, D.meanReward π ι k) / n

end Arm

def window (q R : ℝ) (b : Budget) : Prop := |b.beta q| ≤ R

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

def countStep (m l m' : Counts d) : ℝ :=
  ∑ y : Draws m l, if destinations y = m' then D.drawWeight y else 0

def StationaryOccupation (b : Budget) (law : PMF (Counts d × Counts d)) : Prop :=
  (∀ z ∈ law.support, Feasible b z.1 z.2) ∧
  ∀ m', ∑' l, (law (m',l)).toReal =
    ∑' z, (law z).toReal * D.countStep z.1 z.2 m'

end Arm

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ} {b : Budget}

def countReward (D : Arm d) (b : Budget) (m l : Counts d) : ℝ :=
  (∑ i, ∑ a, (groupSize m l i a : ℝ) * D.r a i) / b.N

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ}

def tangent (d : ℕ) : Submodule ℝ (V d) :=
  LinearMap.ker (∑ i : State d, (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)

def linear (S : Mat d) : V d →ₗ[ℝ] V d := Matrix.toEuclideanLin S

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

def actions (β : ℝ) (x : V d) : Set (V d) :=
  {u | (∀ i, 0 ≤ u i) ∧ dot C.s u = β - dot C.H x}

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

abbrev Path (d : ℕ) := ℕ → V d × V d

abbrev ControlLaw (d : ℕ) := Measure (Path d)

abbrev Selector (d : ℕ) := V d → V d

variable {d : ℕ}

def pastThrough (n : ℕ) (ω : Path d) : Fin (n+1) → V d × V d := fun k => ω k.val

namespace Cut

variable (C : Cut d) (D : Arm d)

def innovation (n : ℕ) (ω : Path d) : V d :=
  (ω (n+1)).1 - C.drift D (ω n).1 (ω n).2

def Admissible (β : ℝ) (x : V d) (ρ : ControlLaw d) : Prop :=
  IsProbabilityMeasure ρ ∧ (∀ᵐ ω ∂ρ, (ω 0).1 = x) ∧ ∀ n : ℕ,
    (∀ᵐ ω ∂ρ, (ω n).1 ∈ tangent d ∧ (ω n).2 ∈ C.actions β (ω n).1) ∧
    ρ.map (fun ω => (pastThrough n ω, C.innovation D n ω)) =
      (ρ.map (pastThrough n)).prod (C.noise D)

def expectedCost (ν : ℝ) (ρ : ControlLaw d) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (dot (C.cost D ν) (ω n).2) ∂ρ

def average (ν : ℝ) (ρ : ControlLaw d) (n : ℕ) : ℝ≥0∞ :=
  (∑ k ∈ Finset.range n, C.expectedCost D ν ρ k) / n

def infUpper (ν β : ℝ) (x : V d) : ℝ≥0∞ :=
  ⨅ ρ, ⨅ (_ : C.Admissible D β x ρ), limsup (C.average D ν ρ) atTop

def JOpt (ν β : ℝ) : ℝ := (C.infUpper D ν β 0).toReal

def discounted (ν β θ : ℝ) (x : V d) : ℝ≥0∞ :=
  ⨅ ρ, ⨅ (_ : C.Admissible D β x ρ),
    ∑' n : ℕ, ENNReal.ofReal θ ^ n * C.expectedCost D ν ρ n

def relative (ν β θ : ℝ) (x : V d) : ℝ :=
  (C.discounted D ν β θ x).toReal - (C.discounted D ν β θ 0).toReal

def DiscountLimit (ν β : ℝ) (v : V d → ℝ) : Prop :=
  ∃ θ : ℕ → ℝ, (∀ n, θ n ∈ Set.Ioo 0 1) ∧ Tendsto θ atTop (𝓝 1) ∧
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ x ∈ tangent d, ‖x‖ ≤ R → |C.relative D ν β (θ n) x - v x| < ε

def v (ν β : ℝ) (x : V d) : ℝ :=
  Classical.epsilon (C.DiscountLimit D ν β) ((tangent d).starProjection x)

def smooth (h : V d → ℝ) (m : V d) : ℝ := ∫ z, h (m + z) ∂C.noise D

def objective (ν β : ℝ) (x u : V d) : ℝ :=
  dot (C.cost D ν) u + C.smooth D (C.v D ν β) (C.drift D x u)

def residual (ν β : ℝ) (x u : V d) : ℝ :=
  C.objective D ν β x u - (C.JOpt D ν β + C.v D ν β x)

def minimizers (ν β : ℝ) (x : V d) : Set (V d) :=
  {u ∈ C.actions β x | C.residual D ν β x u = 0}

def Selects (ν β : ℝ) (σ : Selector d) : Prop :=
  Measurable σ ∧ ∀ x ∈ tangent d, σ x ∈ C.minimizers D ν β x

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

def size (x u : V d) : ℝ := 1 + ‖x‖ + ‖u‖

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {d : ℕ} {b : Budget}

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

def returnDrift (D : Arm d) (x : V d) : V d :=
  let S := (1 - C.q) • D.P false + C.q • D.P true
  linear S.transpose (C.residualMass x) - C.tau x • C.p

def returnPlan (b : Budget) (m : Counts d) : V d :=
  let p := proportions b m
  let x := p - C.p
  let a := vec fun i => (1 - C.tau x) * C.H i * C.p i + C.q * C.residualMass x i
  vec fun i => b.N * (a i + Arm.allocation (b.alpha - C.q) (p - a) i -
    Arm.allocation (C.q - b.alpha) a i)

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

end Cut

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ} (C : Cut d) (D : Arm d)

def l1 (x : V d) : ℝ := ∑ i, |x i|

def stableNorm (x : V d) : ℝ := ∑' n : ℕ, ‖(C.A D ^ n) x‖

def lyapunov (ν β a b : ℝ) (x : V d) : ℝ := C.v D ν β x + a * stableNorm C D x + b

end Support

end Whittle

namespace Whittle

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Support

variable {d : ℕ} (C : Cut d) (D : Arm d)

def FiniteLowerGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard →
  C.Singular D → C.Strict D ν → ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 < M ∧
    ∀ b : Budget, window C.q R b → let β := b.beta C.q
    (∀ law, D.StationaryOccupation b law →
      (∫ z, ‖C.X b z.1‖ ∂law.toMeasure) ≤
        M * (1 + ∫ z, l1 (C.U b z.1 z.2) ∂law.toMeasure) ∧
      C.JOpt D ν β - M * b.t ≤ ∫ z, dot (C.cost D ν) (C.U b z.1 z.2) ∂law.toMeasure) ∧
    ∀ m l, Feasible b m l →
      let x := C.X b m
      let u := C.U b m l
      let y := C.drift D x u
      let v := C.v D ν β
      let kept := ∫ z, v (y + z) ∂partLaw C D b m l false
      C.smooth D v y - M * b.t * size x u ≤ kept ∧
        kept ≤ ∫ z, v (y + z) ∂xiLaw C D b m l

def NearRound (b : Budget) (m l : Counts d) (u : V d) : Prop :=
  Feasible b m l ∧ rounding (b.t⁻¹ • u) C.s
    ((b.K : ℝ) - ∑ i, C.H i * m i) (C.changes m l)

def FarRound (b : Budget) (m l : Counts d) : Prop :=
  Feasible b m l ∧ rounding (C.returnPlan b m) (vec fun _ => 1) b.K l

def IntegerRoundingGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
    ∀ R : ℝ, 0 < R → ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ ∃ n₀ : ℕ, ∀ b : Budget,
      n₀ ≤ b.N → window C.q R b → ∀ m, ValidCounts b m →
        let x := C.X b m
        let β := b.beta C.q
        (∃ l, FarRound C b m l) ∧
        (∀ l, FarRound C b m l →
          ‖C.drift D x (C.U b m l) - C.returnDrift D x‖ ≤ M * (|β| + b.t)) ∧
        (‖x‖ ≤ r / b.t → ∀ u ∈ C.minimizers D ν β x,
          (∃ l, NearRound C b m l u) ∧
          ∀ l, NearRound C b m l u →
            (∀ i, |C.U b m l i - u i| ≤ b.t ∧ (u i = 0 → C.U b m l i = 0)) ∧
            (C.Rank D → C.residual D ν β x (C.U b m l) ≤ M * b.t^2))

abbrev Table (d : ℕ) := ℕ → Counts d → Counts d

abbrev TimedLaw (d : ℕ) := PMF (ℕ × Counts d)

def near (b : Budget) (r : ℝ) (k : ℕ) (m : Counts d) : Prop :=
  k = 0 ∧ ‖C.X b m‖ ≤ r / b.t

def after (b : Budget) (r : ℝ) (h k : ℕ) (m : Counts d) : ℕ :=
  if 0 < k then k - 1 else if r / b.t < ‖C.X b m‖ then h - 1 else 0

def ValidTable (b : Budget) (σ : Selector d) (r : ℝ) (h : ℕ) (T : Table d) : Prop :=
  ∀ k < h, ∀ m, ValidCounts b m →
    (near C b r k m → NearRound C b m (T k m) (σ (C.X b m))) ∧
    (¬near C b r k m → FarRound C b m (T k m))

def TimedInvariant (b : Budget) (r : ℝ) (h : ℕ) (T : Table d) (ρ : TimedLaw d) : Prop :=
  (∀ z ∈ ρ.support, z.1 < h ∧ ValidCounts b z.2) ∧
  ∀ k m, (ρ (k,m)).toReal = ∑' z, (ρ z).toReal *
    (if after C b r h z.1 z.2 = k then D.countStep z.2 (T z.1 z.2) m else 0)

def TableRealizationGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
    ∀ (b : Budget) (σ : Selector d) (r : ℝ) (h : ℕ) (T : Table d),
      0 < h → ValidTable C b σ r h T →
      ∃ π, C.Implements b σ r h π ∧
        (∀ hist x, ∀ a ∈ (π hist x).support, activeCounts x a =
          T (C.timer r h hist) (counts x)) ∧
        ∀ ι : Initial d b, ∃ ρ, TimedInvariant C D b r h T ρ ∧
          Tendsto (D.cesaro π ι) atTop
            (𝓝 (∫ z, countReward D b z.2 (T z.1 z.2) ∂ρ.toMeasure))

def ReturnTailGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
    ∀ R : ℝ, 0 < R → ∃ c M r : ℝ, 0 < c ∧ 0 < M ∧ 0 < r ∧
    ∃ h n₀ : ℕ, C.ReturnBlock D h ∧ ∀ b : Budget, n₀ ≤ b.N → window C.q R b →
      ∀ σ, C.Selects D ν (b.beta C.q) σ → (∃ T, ValidTable C b σ r h T) ∧
      ∀ T, ValidTable C b σ r h T → ∀ ρ, TimedInvariant C D b r h T ρ →
        ρ.toMeasure.real {z | ¬near C b r z.1 z.2} ≤ M * Real.exp (-c * b.N) ∧
        (∫ z, Real.exp (c * (size (C.X b z.2) (C.U b z.2 (T z.1 z.2)))^2) ∂ρ.toMeasure) ≤ M

def EpochGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
    ∀ R : ℝ, 0 < R → ∃ a v M c r r₁ : ℝ,
      0 < a ∧ 0 < M ∧ 0 < c ∧ 0 < r ∧ 0 < r₁ ∧ r₁ < 1 ∧
      ∃ h n₀ : ℕ, C.ReturnBlock D h ∧ ∀ b : Budget, n₀ ≤ b.N → window C.q R b →
        let β := b.beta C.q
        let L := lyapunov C D ν β a v
        (∀ x ∈ tangent d, (1 + ‖x‖)/M ≤ L x ∧ L x ≤ M * (1 + ‖x‖)) ∧
        ∀ σ, C.Selects D ν β σ → (∃ π, C.Implements b σ r h π) ∧
          ∀ π, C.Implements b σ r h π → ∀ x : Pop d b,
            let y := C.X b (counts x)
            let length := if ‖y‖ ≤ r / b.t then 1 else h
            D.run π (fun _ z => Real.exp (c * (max
              (L (C.X b (counts z)) - r₁ * L y) 0)^2)) length [] x ≤ M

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

theorem supportRounding : Whittle.Support.FiniteLowerGoal ∧
  Whittle.Support.IntegerRoundingGoal ∧
  Whittle.Support.TableRealizationGoal ∧
  Whittle.Support.ReturnTailGoal ∧
  Whittle.Support.EpochGoal := by
  sorry

end Whittle.Proofs
