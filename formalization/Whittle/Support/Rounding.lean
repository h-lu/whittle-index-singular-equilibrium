/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Average

/-! # Open obligations for the integer policies and stationary comparison (§5.3) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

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

/-- Support preservation is used again in §7. The second-order residual
bound is conditional on rank and only concerns Gaussian Bellman minimizers. -/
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

/-- Ordinary-time estimate with the countdown included in the chain. -/
def ReturnTailGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
    ∀ R : ℝ, 0 < R → ∃ c M r : ℝ, 0 < c ∧ 0 < M ∧ 0 < r ∧
    ∃ h n₀ : ℕ, C.ReturnBlock D h ∧ ∀ b : Budget, n₀ ≤ b.N → window C.q R b →
      ∀ σ, C.Selects D ν (b.beta C.q) σ → (∃ T, ValidTable C b σ r h T) ∧
      ∀ T, ValidTable C b σ r h T → ∀ ρ, TimedInvariant C D b r h T ρ →
        ρ.toMeasure.real {z | ¬near C b r z.1 z.2} ≤ M * Real.exp (-c * b.N) ∧
        (∫ z, Real.exp (c * (size (C.X b z.2) (C.U b z.2 (T z.1 z.2)))^2) ∂ρ.toMeasure) ≤ M

/-- (5.12) is evaluated at the next decision, either one step or h steps later.
The bound is on the actual finite path started with an empty countdown. -/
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
