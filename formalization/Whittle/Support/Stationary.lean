/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Sampling

/-! # Open obligations for the observable space, singular noise and Poisson bias (§4.3–4) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support
variable {d : ℕ} (C : Cut d) (D : Arm d)
def SquareTail (μ : Measure (V d)) (c M : ℝ) : Prop :=
  Integrable (fun x => Real.exp (c * ‖x‖^2)) μ ∧ (∫ x, Real.exp (c * ‖x‖^2) ∂μ) ≤ M

def QuotientGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  (∀ x, x ∈ tangent d ↔ mass x = 0) ∧
  (∀ z, z ∈ C.invisible D ↔ z ∈ tangent d ∧ ∀ n : ℕ, dot C.H ((C.A D ^ n) z) = 0) ∧
  (∀ z ∈ C.invisible D, C.A D z ∈ C.invisible D) ∧
  (∀ x ∈ tangent d, C.proj D x ∈ C.visible D ∧ x - C.proj D x ∈ C.invisible D ∧
    ∀ β, C.actions β x = C.actions β (C.proj D x) ∧ C.w β x = C.w β (C.proj D x) ∧
      ∀ u, C.proj D (C.drift D x u) = C.proj D (C.drift D (C.proj D x) u)) ∧
  (C.Rank D ↔ ∀ x ∈ C.visible D, x ≠ 0 → 0 < dot x (linear (C.cov D) x)) ∧
  ((∀ a i j, 0 < D.P a i j) → C.Rank D)

/-- (4.12) including the existence of a first observation influenced by noise. -/
def GramianGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  let P := D.transition C.high
  let sigma := catCov C.p
  let S := LinearMap.range (linear (C.cov D))
  (C.cov D).PosSemidef ∧ IsGaussian (C.noise D) ∧ centeredCov (C.noise D) (C.cov D) ∧
    carriedBy S (C.noise D) ∧
    (∀ z ∈ S, ∀ r : ℝ, 0 < r → 0 < C.noise D (Metric.ball z r)) ∧
    C.cov D = sigma - P.transpose * sigma * P ∧
    HasSum (fun n : ℕ => P.transpose ^ n * C.cov D * P^n) sigma ∧
    dot C.H (linear sigma C.H) = C.q * (1 - C.q) ∧
    ∃ n : ℕ, IsLeast {k : ℕ | ∃ z ∈ S, dot C.H ((C.A D ^ k) z) ≠ 0} n

def evolveW (β : ℝ) (μ : Measure (V d)) : Measure (V d) :=
  (μ.prod (C.noise D)).map (fun z => C.f D β z.1 + z.2)

abbrev Chain (d : ℕ) := ℕ → V d

def stateHistory (n : ℕ) (ω : Chain d) : Fin (n+1) → V d := fun k => ω k.val

/-- The innovation at step n is independent of the entire observed prefix.
This formulation also determines its distribution at the first step. -/
def WProcess (β : ℝ) (μ : Measure (V d)) (ρ : Measure (Chain d)) : Prop :=
  IsProbabilityMeasure ρ ∧ ρ.map (fun ω => ω 0) = μ ∧ ∀ n,
    (∀ᵐ ω ∂ρ, ω n ∈ tangent d) ∧
    ρ.map (fun ω => (stateHistory n ω, ω (n+1) - C.f D β (ω n))) =
      (ρ.map (stateHistory n)).prod (C.noise D)

def GaussianPathGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
    ∀ β μ, IsProbabilityMeasure μ → carriedBy (tangent d) μ →
      (∃! ρ, WProcess C D β μ ρ) ∧ ∀ ρ, WProcess C D β μ ρ →
        (∀ n, ρ.map (fun ω => ω n) = (evolveW C D β)^[n] μ) ∧
        (C.WInvariant D β μ ↔ ∀ n, ρ.map (fun ω => ω n) = μ)

/-- A common component on compact subsets of the invariant slice, without (4.10).
In particular two invariant probabilities cannot be mutually singular. -/
def CommonComponentGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D → D.Uniform C.q C.p →
    (∃ h : ℕ, 0 < h ∧ ∀ x ∈ tangent d, ‖(C.f D 0)^[h] x‖ ≤ ‖x‖ / 2) ∧
    ∀ β, ∃ T : Set (V d), IsClosed T ∧ T.Nonempty ∧ T ⊆ tangent d ∧
      (∀ μ, C.WInvariant D β μ → ∀ᵐ x ∂μ, x ∈ T) ∧
      ∀ K : Set (V d), IsCompact K → K ⊆ T →
        ∃ (n : ℕ) (η : Measure (V d)), 0 < n ∧ 0 < η Set.univ ∧
          ∀ x ∈ K, η ≤ (evolveW C D β)^[n] (Measure.dirac x)

def Lemma_4_2 : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D → D.Uniform C.q C.p →
    (∀ β, (∃! μ, C.WInvariant D β μ) ∧ C.WInvariant D β (C.mu D β) ∧
      0 < C.mu D β {x | β < dot C.H x} ∧ 0 < C.mu D β {x | dot C.H x < β}) ∧
    ∀ R : ℝ, 0 < R → ∃ c M : ℝ, 0 < c ∧ 0 < M ∧
      ∀ β : ℝ, |β| ≤ R → SquareTail (C.mu D β) c M

def LawContinuityGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D → D.Uniform C.q C.p →
    (∀ (z : ℕ → ℝ) β, Tendsto z atTop (𝓝 β) → LawLimit (C.mu D ∘ z) (C.mu D β)) ∧
    ∀ R : ℝ, 0 < R → ∃ c M : ℝ, 0 < c ∧ 0 < M ∧
      ∀ b : Budget, window C.q R b → ∀ π, D.StationaryW b π →
        SquareTail (C.scaledLaw b π) c M ∧
        π.toMeasure.real {m | C.U b m (wCounts b m) ≠ C.w (b.beta C.q) (C.X b m)} ≤
          M * Real.exp (-c * b.N)

def Lemma_4_4 : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D → D.Uniform C.q C.p →
  C.Rank D → ∀ ν ∈ C.prices D,
    Continuous (fun z : ℝ × V d => C.hW D ν z.1 (C.proj D z.2)) ∧
    (∀ β, ∀ x ∈ tangent d, Summable (C.wSeries D ν β x) ∧
      C.hW D ν β x = C.hW D ν β (C.proj D x) ∧
      Integrable (fun z => C.hW D ν β (C.f D β x + z)) (C.noise D) ∧
      C.hW D ν β x - C.Q D β (C.hW D ν β) x = C.wCost D ν β x - C.JW D ν β) ∧
    ∀ R : ℝ, 0 < R → ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ r < 1 ∧
      ∀ β : ℝ, |β| ≤ R → ∀ x ∈ tangent d,
        (∀ n : ℕ, |C.wSeries D ν β x n| ≤ M * r^n * (1 + ‖x‖)) ∧
        |C.hW D ν β x| ≤ M * (1 + ‖x‖) ∧ ∀ y ∈ tangent d,
          |C.hW D ν β x - C.hW D ν β y| ≤ M * (1 + ‖x‖ + ‖y‖) * ‖x-y‖

def PriceIndependenceGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D → D.Uniform C.q C.p →
    ∀ ν ∈ C.prices D, ∀ ξ ∈ C.prices D, C.leadW D ν = C.leadW D ξ ∧
    ∀ β, (0 ≤ β → C.leadW D ν β = slope C D C.j * (D.index C.j - D.index C.ell) *
        ∫ x, max (dot C.H x - β) 0 ∂C.mu D β) ∧
      (β ≤ 0 → C.leadW D ν β = slope C D C.ell * (D.index C.j - D.index C.ell) *
        ∫ x, max (β - dot C.H x) 0 ∂C.mu D β)

def forced (β : ℝ) (z : ℕ → V d) (x : V d) : ℕ → V d
  | 0 => x
  | n+1 => C.f D β (forced β z x n) + z n

/-- (4.13) and the response up to and including the first noisy observation.
Earlier branch decisions coincide even if one of them is on the cut. -/
def HingeGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
    let S := LinearMap.range (linear (C.cov D))
    ∀ β x, x ∈ tangent d →
      C.f D β x = C.A D x + (dot C.H x - β) • C.change D C.j +
        max (β - dot C.H x) 0 • (C.change D C.j + C.change D C.ell) ∧
      ∀ n : ℕ, (∀ j < n, ∀ u ∈ S, dot C.H ((C.A D ^ j) u) = 0) →
        ∀ u ∈ S, ∀ z : ℕ → V d,
          forced C D β z (x + u) n - forced C D β z x n = (C.A D ^ n) u

end Support

end Whittle
