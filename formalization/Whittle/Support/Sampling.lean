/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.CutAnalysis
public import Whittle.Second
public import Mathlib.Probability.Distributions.Binomial

/-! # Open obligations for conditional noise, covariance and normal coupling (§4 and Appendix A) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support
variable {d : ℕ} (C : Cut d) (D : Arm d)

/-- A pushforward of the very same product of categorical trials used in countStep. -/
def drawLaw {α : Type} [MeasurableSpace α] {m l : Counts d} (f : Draws m l → α) : Measure α :=
  Measure.sum fun y : Draws m l => ENNReal.ofReal (D.drawWeight y) • Measure.dirac (f y)

def xi (b : Budget) {m l : Counts d} (y : Draws m l) : V d :=
  C.X b (destinations y) - C.drift D (C.X b m) (C.U b m l)

/-- false for unchanged arms, true for changed arms. -/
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

/-- Adapted from OAI.Problem358.IsCoupling (openai/math, commit 25d68c0,
Brenier/Basic.lean, Apache-2.0). Use Whittle coordinates and measure marginals. -/
def Coupling (μ ν : Measure (V d)) (ρ : Measure (V d × V d)) : Prop :=
  IsProbabilityMeasure ρ ∧ ρ.fst = μ ∧ ρ.snd = ν

/-- Realized coupling, including both marginal laws and finite square cost. -/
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

/-- Appendix A uses a single fixed success parameter, allowing arbitrary
numbers of trials. It does not require a constant uniform in p. -/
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
