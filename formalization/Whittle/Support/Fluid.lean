/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Single

/-! # Open obligations for priority allocations, attraction and concentration (§2) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support
variable {d : ℕ}

def priorityMass (α : ℝ) (m : V d) : Occupation d := fun i a =>
  if a then Arm.allocation α m i else m i - Arm.allocation α m i

def dualPrice (D : Arm d) (q : ℝ) (p : V d) (ν : ℝ) : Prop :=
  (∃ i, 0 < Arm.allocation q p i ∧ Arm.allocation q p i < p i ∧ ν = D.index i) ∨
  ∃ j l, atCut q p j ∧ l.val = j.val + 1 ∧ ν ∈ Set.Icc (D.index l) (D.index j)

def FixedPointGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Standard →
  ∀ q p, D.Fixed q p → D.feasibleLP q (priorityMass q p) ∧ (∀ i, 0 < p i) ∧
    (∀ j j', atCut q p j → atCut q p j' → j = j') ∧
    (Regular q p ↔ ∃! i, 0 < Arm.allocation q p i ∧ Arm.allocation q p i < p i) ∧
    (∃ ν, dualPrice D q p ν) ∧ D.priorityReward q p = D.relaxed q ∧
    ∀ ν, dualPrice D q p ν → D.relaxed q = (D.gh ν).1 + ν * q ∧
      ∀ i a, 0 < priorityMass q p i a → D.slack ν i a = 0

/-- Uniqueness of the one-arm rule and of the occupation at q,
without an attraction hypothesis on WIP. -/
def StrictCutGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard →
  C.Singular D → (∀ ν ∈ C.prices D, D.optimalRule ν C.high ∧
    ∀ i, D.slack ν i (C.high i) = 0) ∧
  ∀ ν ∈ Set.Ioo (D.index C.ell) (D.index C.j),
    (C.Strict D ν ↔ ∀ f, D.optimalRule ν f → f = C.high) ∧
    (C.Strict D ν → ∀ z, D.feasibleLP C.q z → D.payoffLP z = D.relaxed C.q →
      z = priorityMass C.q C.p)

def PriorityMeanGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic →
  (∃ L : ℝ, 0 < L ∧ ∀ α β m m',
    ‖D.fluid α m - D.fluid β m'‖ + |D.priorityReward α m - D.priorityReward β m'| ≤
      L * (|α - β| + ‖m - m'‖)) ∧
  ∀ (b : Budget) m, ValidCounts b m →
    let l := wCounts b m
    Feasible b m l ∧ (∀ i, Arm.allocation b.alpha (proportions b m) i = (l i : ℝ) / b.N) ∧
    D.priorityReward b.alpha (proportions b m) = countReward D b m l ∧
    D.fluid b.alpha (proportions b m) =
      ∑ y : Draws m l, D.drawWeight y • proportions b (destinations y)

/-- Finite intersections of closed half-spaces. A piece is specified by the
restriction of a globally affine map to the simplex intersected with such a set. -/
def Polyhedral (F : V d → V d) : Prop :=
  ∃ n : ℕ, ∃ k : Fin n → ℕ, ∃ a : (j : Fin n) → Fin (k j) → V d,
    ∃ b : (j : Fin n) → Fin (k j) → ℝ, ∃ L : Fin n → V d →ₗ[ℝ] V d, ∃ v : Fin n → V d,
      (∀ m, simplex m → ∃ j, ∀ i, dot (a j i) m ≤ b j i) ∧
      ∀ m, simplex m → ∀ j, (∀ i, dot (a j i) m ≤ b j i) → F m = L j m + v j

/-- Lemma 2.3 includes fixed points on the boundary. -/
def Lemma_2_3 : Prop :=
  ∀ (d : ℕ) (F : V d → V d) (p : V d), simplex p → F p = p →
    ContinuousOn F {m | simplex m} → (∀ m, simplex m → simplex (F m)) → Polyhedral F →
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m, simplex m → ‖F^[n] m - p‖ < ε) →
    ∃ h : ℕ, 0 < h ∧ ∀ m, simplex m → ‖F^[h] m - p‖ ≤ ‖m - p‖ / 2

def AttractionGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ q p, D.Fixed q p →
  Polyhedral (D.fluid q) ∧ ContinuousOn (D.fluid q) {m | simplex m} ∧
  (∀ m, simplex m → simplex (D.fluid q m)) ∧
  (D.Uniform q p ↔ D.Pointwise q p ∧ D.Stable q p) ∧ (D.Uniform q p ↔ D.Halving q p)

/-- The one-step estimate works for any chosen allocation, before averaging
over its history-dependent conditional law. -/
def ConditionalConcentrationGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (b : Budget) m l, Feasible b m l →
    let center := ∑ y : Draws m l, D.drawWeight y • proportions b (destinations y)
    (∑ y : Draws m l, D.drawWeight y *
      Real.exp (c * b.N * ‖proportions b (destinations y) - center‖^2)) ≤ C

/-- (2.10) with the positive part of the scaled excess as Z. -/
def BlockGoal : Prop := ∀ (d : ℕ) (D : Arm d), D.Stochastic → ∀ q p,
  D.Fixed q p → D.Halving q p → ∃ (h : ℕ) (c C : ℝ), 0 < h ∧ 0 < c ∧ 0 < C ∧
    ∀ (b : Budget) (x : Pop d b),
      D.run wip (fun _ y => Real.exp (c * b.N *
        (max (‖proportions b (counts y) - p‖ - ‖proportions b (counts x) - p‖ / 2 -
          C * |b.alpha - q|) 0)^2)) h [] x ≤ C

def ZeroSlackNeighborhoodGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Standard → ∀ q p, D.Fixed q p →
    (Regular q p ∨ ∃ j l : State d, atCut q p j ∧ l.val = j.val + 1 ∧ D.index j = D.index l) →
    ∃ ε ν : ℝ, 0 < ε ∧ dualPrice D q p ν ∧ D.relaxed q = (D.gh ν).1 + ν * q ∧
      ∀ α m, simplex m → |α-q| + ‖m-p‖ < ε →
        ∀ i a, 0 < priorityMass α m i a → D.slack ν i a = 0

end Support

end Whittle
