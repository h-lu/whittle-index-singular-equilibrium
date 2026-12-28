/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Rounding
public import Whittle.Selection

/-! # Open obligations for the optimal face and its projected transition (§7.2–4) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support
variable {d : ℕ} (C : Cut d) (D : Arm d)

def firstCost (ν β : ℝ) (y : V d) : ℝ :=
  sInf (dot (C.cost D ν) '' C.minimizers D ν β y)
def projectedLaw (ν β : ℝ) (i : Branch) : Measure (V d) :=
  Classical.epsilon (C.YInvariant D ν β i)

def Lemma_7_2 : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν → C.Rank D →
  (∀ β, C.DiscountLimit D ν β (C.v D ν β) ∧
    (∀ v, C.DiscountLimit D ν β v → Set.EqOn v (C.v D ν β) (tangent d)) ∧
    (∀ x ∈ tangent d, let y := C.proj D x
      C.minimizers D ν β x = C.minimizers D ν β y ∧
      (C.minimizers D ν β y).Nonempty ∧
      ∀ u ∈ C.minimizers D ν β y, dot (C.cost D ν) u = firstCost C D ν β y ∧
        C.proj D (C.drift D x u) = C.projectedMean D ν β .optimum y) ∧
    (∃! π, C.YInvariant D ν β .optimum π) ∧
    (let π := projectedLaw C D ν β .optimum
     C.YInvariant D ν β .optimum π ∧
     ∀ y ∈ C.visible D, ∀ r : ℝ, 0 < r → 0 < π (Metric.ball y r))) ∧
  Continuous (fun z : ℝ × V d => C.v D ν z.1 (C.proj D z.2)) ∧
  Continuous (fun z : ℝ × V d => firstCost C D ν z.1 (C.proj D z.2)) ∧
  Continuous (fun z : ℝ × V d => C.projectedMean D ν z.1 .optimum (C.proj D z.2)) ∧
  (∀ R : ℝ, 0 < R → ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ β : ℝ, |β| ≤ R →
    SquareTail (projectedLaw C D ν β .optimum) c M) ∧
  (∀ (z : ℕ → ℝ) β, Tendsto z atTop (𝓝 β) →
    LawLimit (fun n => projectedLaw C D ν (z n) .optimum) (projectedLaw C D ν β .optimum))

def polytope {k : ℕ} (L : V d →ₗ[ℝ] V k) (b : V k) : Set (V d) :=
  {u | (∀ i, 0 ≤ u i) ∧ L u = b}

/-- The matrix is fixed before choosing the constant. -/
def HoffmanGoal : Prop := ∀ (d k : ℕ) (L : V d →ₗ[ℝ] V k),
  ∃ M : ℝ, 0 < M ∧ ∀ b, (polytope L b).Nonempty → ∀ w : V d, (∀ i, 0 ≤ w i) →
    Metric.infDist w (polytope L b) ≤ M * ‖L w - b‖

def FaceGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν → C.Rank D →
    ∀ β, ∀ x ∈ tangent d, let y := C.proj D x
    let U := C.minimizers D ν β y
    U.Nonempty ∧ IsCompact U ∧ Convex ℝ U ∧
    U = {u ∈ C.actions β x | C.proj D (C.B D u) =
      C.projectedMean D ν β .optimum y - C.proj D (C.A D x) ∧
      dot (C.cost D ν) u = firstCost C D ν β y} ∧
    ∀ (z : ℕ → ℝ) (w : ℕ → V d), Tendsto z atTop (𝓝 β) →
      (∀ n, w n ∈ C.visible D) → Tendsto w atTop (𝓝 y) →
        Tendsto (fun n => Metric.hausdorffDist (C.minimizers D ν (z n) (w n)) U) atTop (𝓝 0)

def CurvatureGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν → C.Rank D →
  ∀ R : ℝ, 0 < R → ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ β : ℝ, |β| ≤ R →
    let H := C.projectedSmooth D (C.v D ν β)
    StrictConvexOn ℝ (C.visible D : Set (V d)) H ∧
    ∀ m ∈ tangent d, ∀ v ∈ C.visible D,
      c * Real.exp (-M * ‖C.proj D m‖^2) * ‖v‖^2 ≤ iteratedFDeriv ℝ 2 H m ![v,v]

def Lemma_7_3 : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν → C.Rank D →
  ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, |β| ≤ R →
    (∀ x ∈ tangent d, ∀ u ∈ C.actions β x,
      (Metric.infDist u (C.minimizers D ν β (C.proj D x)))^2 ≤
        M * Real.exp (M * (size x u)^2) * C.residual D ν β x u) ∧
    ∀ r : ℝ, 1 ≤ r → ∀ y ∈ C.visible D, ∀ y' ∈ C.visible D, ‖y‖ ≤ r → ‖y'‖ ≤ r →
      ‖C.projectedMean D ν β .optimum y - C.projectedMean D ν β .optimum y'‖ +
      |firstCost C D ν β y - firstCost C D ν β y'| +
      Metric.hausdorffDist (C.minimizers D ν β y) (C.minimizers D ν β y') ≤
        M * Real.exp (M * r^2) * ‖y-y'‖

end Support

end Whittle
