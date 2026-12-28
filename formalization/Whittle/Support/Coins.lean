/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Transfer
public import Whittle.Variance

/-! # Open obligations for the auxiliary count process and variance gain (§8) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace Whittle

namespace Support.Coins
open Variance

def lip : ℝ := 1/(1-d1)
def tau : ℝ := 1/5

/-- All off-index ties and the deterministic reset after the low split. -/
def VarianceDataGoal : Prop :=
  (arm.P false)^3 = Matrix.of (fun _ j => cut.p j) ∧
  (∀ m, simplex m → let F := arm.fluid cut.q
    F m 3 = tau * (1 - F m 0) ∧ cut.q ≤ F (F m) 0 ∧ F^[5] m = cut.p) ∧
  ∀ ν i, (arm.optimalAction ν i true ∧ arm.optimalAction ν i false) ↔
    ν = arm.index i ∨ (i = fourth ∧ ν = 0)

def gN (b : Budget) (n : ℕ) : ℝ := (n - b.K : ℕ)
def massC (b : Budget) (n c : ℕ) : ℝ :=
  ((b.N-n).choose c : ℝ) * tau^c * (1-tau)^(b.N-n-c)

/-- n high coins, then c type C coins, then the remaining B coins.
The auxiliary action raises the first K-n low probabilities even if it has
to include paper state 3. It is not a feasible competitor in the hard problem. -/
def coin (b : Budget) (n c : ℕ) (j : Fin b.N) : ℝ :=
  if j.val < n then cut.q
  else (if j.val < n+c then pC else pB) + if j.val < b.K then d1 else 0
def QN (b : Budget) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ c ∈ Finset.range (b.N-n+1), massC b n c *
    ∑ z : Fin b.N → Bool,
      (∏ j, if z j then coin b n c j else 1 - coin b n c j) *
        f (Finset.univ.filter (fun j => z j = true)).card

def seriesN (b : Budget) (n k : ℕ) : ℝ :=
  (QN b)^[k] (gN b) n - (QN b)^[k] (gN b) 0
def biasN (b : Budget) (n : ℕ) : ℝ := ∑' k, seriesN b n k
def JN (b : Budget) : ℝ := gN b 0 + QN b (biasN b) 0
def invariantN (b : Budget) (ρ : PMF ℕ) : Prop :=
  (∀ n ∈ ρ.support, n ≤ b.N) ∧
    ∀ f : ℕ → ℝ, (∫ n, QN b f n ∂ρ.toMeasure) = ∫ n, f n ∂ρ.toMeasure

def Lemma_8_2 : Prop := ∀ b : Budget, (∃! ρ, invariantN b ρ) ∧
  (∀ ρ, invariantN b ρ → JN b = ∫ n, gN b n ∂ρ.toMeasure) ∧
  (∀ n ≤ b.N, Summable (seriesN b n) ∧ JN b + biasN b n = gN b n + QN b (biasN b) n) ∧
  (∀ n < b.N, |biasN b (n+1) - biasN b n| ≤ lip) ∧
  ∀ n : ℕ, n+2 ≤ b.N → biasN b (n+1) - biasN b n ≤ biasN b (n+2) - biasN b (n+1)

variable {b : Budget}
def stage (x : Pop 4 b) (a : Move b) : ℝ :=
  ((counts x 0 - activeCounts x a 0 : ℕ) : ℝ) + activeCounts x a 2
def total (π : Policy 4 b) (ι : Initial 4 b) (k : ℕ) : ℝ :=
  (∑ n ∈ Finset.range k, arm.expect π ι n fun h x => ∑ a, (π h x a).toReal * stage x a) / k

/-- Comparison given the past and the current high count, before observing low
types. Both sides are multiplied by the probability of the conditioning event. -/
def AuxiliaryComparisonGoal : Prop :=
  cut.cost arm 0 = vec ![1,0,1,0] ∧
  ∀ (b : Budget) (π : Policy 4 b) (ι : Initial 4 b),
    JN b ≤ liminf (total π ι) atTop ∧
    ∀ k : ℕ, 1 ≤ k → ∀ (hist : Past 4 b) (n : ℕ),
      0 ≤ arm.expect π ι k (fun h x =>
        if h = hist ∧ counts x 0 = n then
          (∑ a, (π h x a).toReal *
            (stage x a + ∑ y, arm.step x a y * biasN b (counts y 0))) -
            (JN b + biasN b n)
        else 0)

def OrderGoal : Prop :=
  Function.Injective other ∧ ∀ R : ℝ, 0 < R → ∃ c M : ℝ, 0 < c ∧ 0 < M ∧
    ∀ b : Budget, window cut.q R b → ∀ ι : Initial 4 b,
      limsup (total (priority other) ι) atTop ≤ JN b + M * b.N * Real.exp (-c * b.N) ∧
      ∀ π : Policy 4 b, ∀ k : ℕ, 2 ≤ k →
        arm.expect π ι k (fun _ x =>
          if counts x 3 < b.K - counts x 0 then 1 else 0) ≤ M * Real.exp (-c * b.N)

def eta : V 4 := vec ![cut.q,pB,pB,pC]
def coord (x : V 4) : ℝ × ℝ := (x 0, dot eta x)
def smoothHigh (β m : ℝ) : ℝ := ∫ z, bias β (m+z) ∂gaussianReal 0 (19/125)
def raiseC (β : ℝ) (x : V 4) : V 4 :=
  vec ![max (x 0-β) 0, 0, 0, max (β-x 0) 0]

def ScalarGoal : Prop :=
  (cut.noise arm).map coord = (gaussianReal 0 (19/125)).prod (gaussianReal 0 (1/125)) ∧
  (∀ x ∈ tangent 4, (x ∈ cut.invisible arm ↔ coord x = 0) ∧
    ∀ u, coord (cut.drift arm x u) = (dot eta x + d1*(u 1 + u 3), 0)) ∧
  ∀ β : ℝ, (cut.mu arm β).map coord = (mu β).prod (gaussianReal 0 (1/125)) ∧
    Integrable (excess β) (mu β) ∧ ConvexOn ℝ Set.univ (bias β) ∧
    (∀ z z', |bias β z - bias β z'| ≤ lip * |z-z'|) ∧
    (∀ z, (∫ r, excess β r ∂mu β) + bias β z = excess β z + Q β (bias β) z) ∧
    0 < mu β {z | z < β} ∧ ContDiff ℝ ∞ (smoothHigh β) ∧
    ∀ m, 0 < deriv (deriv (smoothHigh β)) m ∧ 0 < deriv (deriv (H β)) m

def ExchangeGoal : Prop :=
  cut.change arm 1 - cut.change arm 3 = (21/20 : ℝ) • (e 1 - e 2) ∧
  cut.A arm (cut.change arm 1 - cut.change arm 3) = 0 ∧
  ∀ ν ∈ Set.Ioo (0:ℝ) 1, ∀ β : ℝ,
    cut.JW arm ν β = (∫ z, excess β z ∂mu β) + ν * β ∧
    cut.JW arm ν β = cut.JOpt arm ν β ∧
    cut.SW arm ν β - cut.SOpt arm ν β = coefficient β ∧
    cut.LinearSelects arm ν β (raiseC β) ∧
    ∀ x ∈ tangent 4, let y := cut.proj arm x
      (∀ u, u ∈ cut.minimizers arm ν β x ↔
        u ∈ cut.actions β x ∧ u 0 = excess β (x 0) ∧ u 2 = 0) ∧
      cut.d0 arm ν β .optimum y (e 1 - e 3) =
        d1 * (pC - pB) * deriv (deriv (smoothHigh β)) (dot eta x + move β (x 0))

/-- (8.4) uses a common family of laws for every test. The laws are ordered
by stochastic dominance and count at most N-1 successes. -/
def CoinDifferenceGoal : Prop :=
  splitGivenHigh arm 0 3 tau ∧
  ∀ b : Budget, ∃ laws : ℕ → PMF ℕ,
    (∀ h < b.K, (∀ n ∈ (laws h).support, n < b.N) ∧
      ∀ f : ℕ → ℝ, QN b f (b.K-h-1) - QN b f (b.K-h) =
        d1 * ∫ s, f (s+1) - f s ∂(laws h).toMeasure) ∧
    (∀ h : ℕ, h+1 < b.K → ∀ k, (laws h).toMeasure (Set.Ici k) ≤
      (laws (h+1)).toMeasure (Set.Ici k)) ∧
    ∀ n : ℕ, b.K ≤ n → n ≤ b.N → ∀ f : ℕ → ℝ,
      QN b f n = ∑ k ∈ Finset.range (b.N+1),
        (b.N.choose k : ℝ) * cut.q^k * (1-cut.q)^(b.N-k) * f k

end Support.Coins

end Whittle
