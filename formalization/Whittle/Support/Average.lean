/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Stationary
public import Whittle.Implementation

/-! # Open obligations for causal policies, tracking and average cost (§5) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support
variable {d : ℕ} (C : Cut d) (D : Arm d)

abbrev Observation (d n : ℕ) := (Fin n → V d × V d) × V d
abbrev Feedback (d : ℕ) := (n : ℕ) → Kernel (Observation d n) (V d)
def obs (n : ℕ) (ω : Path d) : Observation d n := (fun i => ω i.val, (ω n).1)
def Uses (κ : Feedback d) (ρ : ControlLaw d) : Prop :=
  ∀ n : ℕ, ρ.map (fun ω => (obs n ω, (ω n).2)) =
    (ρ.map (obs n)).bind (fun h => (κ n h).map (fun u => (h,u)))

def Allowed (β : ℝ) (κ : Feedback d) : Prop :=
  ∀ n, IsMarkovKernel (κ n) ∧
    ∀ h, h.2 ∈ tangent d → ∀ᵐ u ∂κ n h, u ∈ C.actions β h.2

/-- Writing selectors on the ambient space imposes no extra measurability
condition on their restriction to E. -/
def ExtensionGoal : Prop := ∀ d : ℕ,
  (∀ σ : tangent d → V d, Measurable σ →
    ∃ f : Selector d, Measurable f ∧ ∀ x : tangent d, f x = σ x) ∧
  ∀ f : Selector d, Measurable f → Measurable (fun x : tangent d => f x)

/-- Disintegrate on observed histories, and conversely build the path law
for arbitrary randomized decision kernels. No moment bound is imposed. -/
def CausalRepresentationGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D → ∀ β x, x ∈ tangent d →
    (∀ ρ, C.Admissible D β x ρ → ∃ κ, Allowed C β κ ∧ Uses κ ρ) ∧
    (∀ κ, Allowed C β κ → ∃! ρ, C.Admissible D β x ρ ∧ Uses κ ρ) ∧
    (∀ σ : Selector d, Measurable σ → (∀ y ∈ tangent d, σ y ∈ C.actions β y) →
      ∃! ρ, C.Admissible D β x ρ ∧ Cut.follows σ ρ)

def TrackingGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  (∃ L, LipschitzOnWith L (C.returnDrift D) (tangent d)) ∧
  (∃ k : ℕ, C.ReturnBlock D k) ∧
  ∃ M : ℝ, 0 < M ∧ ∀ x ∈ tangent d, C.returnChanges x ∈ C.actions 0 x ∧
    C.drift D x (C.returnChanges x) = C.returnDrift D x ∧
    (∀ a : ℝ, 0 ≤ a → C.returnDrift D (a • x) = a • C.returnDrift D x) ∧
    ‖C.returnChanges x‖ ≤ M * ‖x‖ ∧
    Summable (fun n : ℕ => ‖(C.returnDrift D)^[n] x‖) ∧
    (∑' n : ℕ, ‖(C.returnDrift D)^[n] x‖) ≤ M * ‖x‖ ∧
    (∀ δ : ℝ, ∀ n : ℕ, ‖(fun y => C.returnDrift D y + C.B D (C.w δ 0))^[n] x‖ ≤
      M * (‖x‖ + |δ|)) ∧
    ∀ β δ y, y ∈ tangent d → ∀ u ∈ C.actions β y,
      u + C.returnChanges x + C.w δ 0 ∈ C.actions (β + δ) (y + x)

def discountedRho (ν β θ : ℝ) : ℝ := (1 - θ) * (C.discounted D ν β θ 0).toReal
def discountedObjective (ν β θ : ℝ) (x u : V d) : ℝ :=
  dot (C.cost D ν) u + θ * C.smooth D (C.relative D ν β θ) (C.drift D x u)
def l1 (x : V d) : ℝ := ∑ i, |x i|

def DiscountedGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
  ∀ R : ℝ, 0 < R → ∃ L M, (0 : ℝ) < M ∧ ∀ β : ℝ, |β| ≤ R →
    Tendsto (discountedRho C D ν β) (𝓝[<] 1) (𝓝 (C.JOpt D ν β)) ∧
    ∀ θ ∈ Set.Ioo (0:ℝ) 1, let v := C.relative D ν β θ
    0 ≤ discountedRho C D ν β θ ∧ discountedRho C D ν β θ ≤ M ∧
    ConvexOn ℝ (tangent d : Set (V d)) v ∧ LipschitzOnWith L v (tangent d) ∧
    ∀ x ∈ tangent d, (∀ z ∈ C.invisible D, v (x+z) = v x) ∧
      C.discounted D ν β θ x < ⊤ ∧
      IsLeast (discountedObjective C D ν β θ x '' C.actions β x)
        (discountedRho C D ν β θ + v x)

def Lemma_5_2 : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
    ∀ R : ℝ, 0 < R →
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, |β| ≤ R →
      ∀ θ ∈ Set.Ioo (0:ℝ) 1, ∀ x ∈ tangent d, -M - ε * ‖x‖ ≤ C.relative D ν β θ x) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, |β| ≤ R → ∀ θ ∈ Set.Ioo (0:ℝ) 1, ∀ x ∈ tangent d,
      ∀ u ∈ C.actions β x, (∀ w ∈ C.actions β x,
        discountedObjective C D ν β θ x u ≤ discountedObjective C D ν β θ x w) →
        l1 u ≤ M * (1 + ‖x‖)

def stableNorm (x : V d) : ℝ := ∑' n : ℕ, ‖(C.A D ^ n) x‖
def lyapunov (ν β a b : ℝ) (x : V d) : ℝ := C.v D ν β x + a * stableNorm C D x + b

/-- (5.9)–(5.10) include every feasible action, with a residual penalty. -/
def DriftGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
  ∀ R : ℝ, 0 < R → ∃ a b M r : ℝ, 0 < a ∧ 0 < M ∧ 0 < r ∧ r < 1 ∧
    ∀ β : ℝ, |β| ≤ R → let L := lyapunov C D ν β a b
    ∀ x ∈ tangent d, Summable (fun n : ℕ => ‖(C.A D ^ n) x‖) ∧
      (1 + ‖x‖) / M ≤ L x ∧ L x ≤ M * (1 + ‖x‖) ∧
      (∀ y ∈ tangent d, |L x - L y| ≤ M * ‖x-y‖) ∧
      ∀ u ∈ C.actions β x, 0 ≤ C.residual D ν β x u ∧
        L (C.drift D x u) ≤ r * L x + M + C.residual D ν β x u ∧
        l1 u ≤ M * (1 + ‖x‖ + C.residual D ν β x u)

/-- Here the stage action is feasible and need not be a Bellman minimizer. -/
def Balanced (β : ℝ) (ρ : Measure (V d × V d)) : Prop :=
  IsProbabilityMeasure ρ ∧ Integrable (fun z => ‖z.1‖ + ‖z.2‖) ρ ∧
    (∀ᵐ z ∂ρ, z.1 ∈ tangent d ∧ z.2 ∈ C.actions β z.1) ∧
    (ρ.prod (C.noise D)).map (fun z => C.drift D z.1.1 z.1.2 + z.2) = ρ.fst

def EndpointObstructionGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
    Integrable (fun z => (psi C D z)^2) (C.noise D) ∧
    0 < (∫ z, (psi C D z)^2 ∂C.noise D) ∧
    ∀ β : ℝ, let sign : ℝ := if 0 ≤ β then 1 else -1
    let price := if 0 ≤ β then D.index C.ell else D.index C.j
    (∀ i, C.cost D price i = 0 → 0 < sign * gamma C D i) ∧
    ∀ ρ, Balanced C D β ρ → 0 < (∫ z, dot (C.cost D price) z.2 ∂ρ)

/-- (5.13) on changes free at the endpoint selected by the sign of β. -/
def SignedDriftGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν, D.Standard → C.Singular D → C.Strict D ν →
    ∃ a : ℝ, 0 < a ∧ ∀ β : ℝ,
      let σ : ℝ := if 0 ≤ β then 1 else -1
      let price := if 0 ≤ β then D.index C.ell else D.index C.j
      let scalar := fun x => σ * psi C D x
      ∀ x ∈ tangent d, ∀ u ∈ C.actions β x, dot (C.cost D price) u = 0 →
        a * l1 u ≤ σ * dot (gamma C D) u ∧
        ∀ z ∈ tangent d, scalar (C.drift D x u + z) =
          scalar x - |β| + σ * dot (gamma C D) u + scalar z

end Support

end Whittle
