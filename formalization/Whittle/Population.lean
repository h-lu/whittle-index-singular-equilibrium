/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Arm

/-! # Labeled finite populations and hard-quota policies (§2.1) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

/-- An integer quota strictly between zero and the population size. -/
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

/-- A randomized choice among K-subsets, given every past state and move
(newest first) and the current labeled population. -/
abbrev Policy (d : ℕ) (b : Budget) := Past d b → Pop d b → PMF (Move b)

variable {d : ℕ} {b : Budget}

def act (a : Move b) (l : Fin b.N) : Bool := decide (l ∈ a.val)

/-- Take the first K labels by rank, resolving within-state ties deterministically. -/
def topK (rank : State d → ℕ) (x : Pop d b) : Move b :=
  let order := (List.finRange b.N).mergeSort (fun l r => decide (rank (x l) ≤ rank (x r)))
  ⟨(order.take b.K).toFinset, by
    have h : order.Nodup := (List.nodup_finRange _).mergeSort
    rw [List.toFinset_card_of_nodup (h.sublist (List.take_sublist ..)), List.length_take]
    simp [order, Nat.min_eq_left b.lt.le]⟩

def priority (rank : State d → ℕ) : Policy d b := fun _ x => PMF.pure (topK rank x)
def wip : Policy d b := priority Fin.val

namespace Arm
variable (D : Arm d)

/-- Given the full past and this allocation, all labeled destinations are drawn
simultaneously and independently. Their rows may differ. -/
def step (x : Pop d b) (a : Move b) (y : Pop d b) : ℝ :=
  ∏ l, D.P (act a l) (x l) (y l)

def reward (x : Pop d b) (a : Move b) : ℝ :=
  (∑ l, D.r (act a l) (x l)) / b.N

/-- Finite-dimensional laws as expectations of arbitrary cylinder tests.
The test receives all completed state-action pairs and the final observation. -/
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

def upper (π : Policy d b) (ι : Initial d b) : ℝ := limsup (D.cesaro π ι) atTop
def lower (π : Policy d b) (ι : Initial d b) : ℝ := liminf (D.cesaro π ι) atTop

/-- All causal policies enter the supremum, including those without a limit.
Stationary attainment is a separate obligation. -/
def hard (b : Budget) (ι : Initial d b) : ℝ := ⨆ π : Policy d b, D.upper π ι
def wValue (b : Budget) (ι : Initial d b) : ℝ := D.upper wip ι
def lossW (b : Budget) (ι : Initial d b) : ℝ := D.relaxed b.alpha - D.wValue b ι
def lossOpt (b : Budget) (ι : Initial d b) : ℝ := D.relaxed b.alpha - D.hard b ι
def gain (b : Budget) (ι : Initial d b) : ℝ := D.hard b ι - D.wValue b ι

def orderValue (rank : State d → ℕ) (b : Budget) (ι : Initial d b) : ℝ :=
  D.upper (priority rank) ι
end Arm

/-- Intervals never relax integrality. A scale is specified on actual budgets. -/
def window (q R : ℝ) (b : Budget) : Prop := |b.beta q| ≤ R
abbrev Quantity (d : ℕ) := (b : Budget) → Initial d b → ℝ

def TwoSided (domain : Budget → Prop) (scale : Budget → ℝ) (v : Quantity d) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → domain b →
    ∀ ι, c * scale b ≤ v b ι ∧ v b ι ≤ C * scale b

def OnWindows (q : ℝ) (scale : Budget → ℝ) (v : Quantity d) : Prop :=
  ∀ R : ℝ, 0 < R → TwoSided (window q R) scale v

def Approaches (q β : ℝ) (B : ℕ → Budget) : Prop :=
  Tendsto (fun n => (B n).N) atTop atTop ∧ Tendsto (fun n => (B n).beta q) atTop (𝓝 β)

end Whittle
