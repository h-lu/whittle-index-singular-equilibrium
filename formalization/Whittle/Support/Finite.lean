/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Counts

/-! # Open obligations for the labeled model, count reduction and hard optimum -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support
variable {d : ℕ} {b : Budget}

abbrev LabeledPath (d : ℕ) (b : Budget) := ℕ → Pop d b × Move b
def prefixAt (n : ℕ) (ω : LabeledPath d b) : Past d b :=
  (List.ofFn (fun i : Fin n => ω i.val)).reverse

/-- Cylinder identity for every finite test. The chronological coordinates of
the path agree with the newest-first history used by run. -/
def PopulationProcess (D : Arm d) (π : Policy d b) (ι : Initial d b)
    (ρ : Measure (LabeledPath d b)) : Prop :=
  IsProbabilityMeasure ρ ∧ ∀ n g, (∫ ω, g (prefixAt n ω) (ω n).1 ∂ρ) = D.expect π ι n g

def PathLawGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ (b : Budget) (π : Policy d b) (ι : Initial d b),
    (∃! ρ, PopulationProcess D π ι ρ) ∧
    ∀ ρ, PopulationProcess D π ι ρ → ∀ n : ℕ,
      (∫ ω, D.reward (ω n).1 (ω n).2 ∂ρ) = D.meanReward π ι n ∧
      ∀ (hist : Past d b) (x : Pop d b) (a : Move b) (y : Pop d b),
        ρ.real {ω | prefixAt n ω = hist ∧ ω n = (x,a) ∧ (ω (n+1)).1 = y} =
          ρ.real {ω | prefixAt n ω = hist ∧ (ω n).1 = x} * (π hist x a).toReal * D.step x a y

/-- A law with the prescribed initial distribution and the actual product row
after each observed move. No decision kernel or hidden memory is specified. -/
def CausalPopulation (D : Arm d) (ι : Initial d b) (ρ : Measure (LabeledPath d b)) : Prop :=
  IsProbabilityMeasure ρ ∧ (∀ x, ρ.real {ω | (ω 0).1 = x} = (ι x).toReal) ∧
    ∀ n h x a y,
      ρ.real {ω | prefixAt n ω = h ∧ ω n = (x,a) ∧ (ω (n+1)).1 = y} =
        ρ.real {ω | prefixAt n ω = h ∧ ω n = (x,a)} * D.step x a y

/-- Disintegrating the action on each observed history must recover the whole
law. Null histories are left unrestricted by the joint probability identity. -/
def BehavioralGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ (b : Budget) (ι : Initial d b) ρ,
    CausalPopulation D ι ρ ↔ ∃ π, PopulationProcess D π ι ρ ∧
      ∀ n h x a, ρ.real {ω | prefixAt n ω = h ∧ ω n = (x,a)} =
        ρ.real {ω | prefixAt n ω = h ∧ (ω n).1 = x} * (π h x a).toReal

def countReward (D : Arm d) (b : Budget) (m l : Counts d) : ℝ :=
  (∑ i, ∑ a, (groupSize m l i a : ℝ) * D.r a i) / b.N

/-- Conditional on the chosen move, including when its probabilities depended on
the history, only the counts remain. Every feasible count move has a labeled lift. -/
def CountReductionGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ b : Budget,
    (∀ m, ValidCounts b m → ∃ x : Pop d b, counts x = m) ∧
    (∀ x : Pop d b, ∀ l, Feasible b (counts x) l → ∃ a : Move b, activeCounts x a = l) ∧
    (∀ (x : Pop d b) (a : Move b),
      Feasible b (counts x) (activeCounts x a) ∧
      (∑ y, D.step x a y) = 1 ∧ (∀ y, 0 ≤ D.step x a y) ∧
      D.reward x a = countReward D b (counts x) (activeCounts x a) ∧
      ∀ m', (∑ y : Pop d b, if counts y = m' then D.step x a y else 0) =
        D.countStep (counts x) (activeCounts x a) m') ∧
    (∀ m l, Feasible b m l →
      (∑' m', D.countStep m l m') = 1 ∧
      (∀ m', 0 ≤ D.countStep m l m' ∧ (0 < D.countStep m l m' → ValidCounts b m')))

def Respects (rank : State d → ℕ) (π : Policy d b) : Prop :=
  ∀ h x, ∀ a ∈ (π h x).support, ∀ i ∈ a.val, ∀ j, j ∉ a.val → rank (x i) ≤ rank (x j)

def PriorityLawGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ (b : Budget) (rank : State d → ℕ),
    Function.Injective rank →
    Respects rank (priority rank : Policy d b) ∧ (∃ π, D.Invariant b rank π) ∧
    ∀ π : Policy d b, Respects rank π →
      (∀ h x, ∀ a ∈ (π h x).support, activeCounts x a = byRank b rank (counts x)) ∧
      ∀ ι : Initial d b, Tendsto (D.cesaro π ι) atTop (𝓝 (D.orderValue rank b ι)) ∧
        ∀ n (g : Counts d → ℝ), D.expect π ι n (fun _ x => g (counts x)) =
          D.expect (priority rank) ι n (fun _ x => g (counts x))

/-- Identify the count-chain Cesàro limit without requiring ergodicity of that chain. -/
def StationaryTransferGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ (b : Budget) (rank : State d → ℕ),
    Function.Injective rank → ∀ ι : Initial d b, ∃ π : CountLaw d,
      D.Invariant b rank π ∧
      D.orderValue rank b ι = ∫ m, countReward D b m (byRank b rank m) ∂π.toMeasure

def deterministic (f : Pop d b → Move b) : Policy d b := fun _ x => PMF.pure (f x)

/-- The hard supremum is genuinely attained. Counts suffice despite label-based
history randomization. A single finite stationary rule works from all starts. -/
def FiniteMDPGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ b : Budget,
    ∃ (f : Pop d b → Move b) (g : Counts d → Counts d),
      (∀ x, activeCounts x (f x) = g (counts x)) ∧
      ∀ ι : Initial d b,
        Tendsto (D.cesaro (deterministic f) ι) atTop (𝓝 (D.hard b ι)) ∧
        (∀ π, D.lower π ι ≤ D.upper π ι ∧ D.upper π ι ≤ D.hard b ι) ∧
        ∃ law, D.StationaryOccupation b law ∧
          D.hard b ι = ∫ z, countReward D b z.1 z.2 ∂law.toMeasure

/-- All stationary count occupations can be used by a randomized count rule with
a matching initial law. No claim that all are accessible from a given start. -/
def RealizeOccupationGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ (b : Budget) (law : PMF (Counts d × Counts d)),
    D.StationaryOccupation b law →
    ∃ (κ : Counts d → PMF (Counts d)) (π : Policy d b) (ι : Initial d b),
      (∀ h h' x, π h x = π h' x) ∧
      (∀ h x, (π h x).map (activeCounts x) = κ (counts x)) ∧
      ∀ n : ℕ, ∀ g : Counts d → Counts d → ℝ,
        D.expect π ι n (fun h x => ∑ a, (π h x a).toReal * g (counts x) (activeCounts x a)) =
        ∫ z, g z.1 z.2 ∂law.toMeasure

/-- Expected occupation mass through epoch n-1, with no assumption about
the convergence of the policy or of its sample-path averages. -/
def countEmpirical (D : Arm d) (π : Policy d b) (ι : Initial d b) (n : ℕ)
    (z : Counts d × Counts d) : ℝ :=
  (∑ k ∈ Finset.range n, D.expect π ι k fun h x =>
    ∑ a, if (counts x, activeCounts x a) = z then (π h x a).toReal else 0) / n

def CountLimitsGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ (b : Budget) (π : Policy d b) (ι : Initial d b),
    let converges := fun (k : ℕ → ℕ) (ρ : PMF (Counts d × Counts d)) =>
      ∀ z, Tendsto (fun n => countEmpirical D π ι (k n) z) atTop (𝓝 (ρ z).toReal)
    (∀ k, StrictMono k → ∀ ρ, converges k ρ →
      D.StationaryOccupation b ρ ∧ Tendsto (D.cesaro π ι ∘ k) atTop
        (𝓝 (∫ z, countReward D b z.1 z.2 ∂ρ.toMeasure))) ∧
    ∀ r ∈ ({D.lower π ι, D.upper π ι} : Set ℝ), ∃ k ρ, StrictMono k ∧ converges k ρ ∧
      D.StationaryOccupation b ρ ∧ (∫ z, countReward D b z.1 z.2 ∂ρ.toMeasure) = r

/-- No empty-window shortcut in the critical scaling. In particular there are
approximating sequences for every real displacement at irrational q. -/
def QuotaGoal : Prop :=
  (∀ b : Budget, 1 ≤ b.N ∧ 0 < b.alpha ∧ b.alpha < 1 ∧ 0 < b.t ∧
    ∀ q, b.alpha = q + b.t * b.beta q) ∧
  ∀ q : ℝ, 0 < q → q < 1 → ∀ β : ℝ, ∃ B, Approaches q β B ∧
    ∀ᶠ n in atTop, (B n).N = n ∧ |(B n).beta q - β| ≤ (B n).t

end Support

end Whittle
