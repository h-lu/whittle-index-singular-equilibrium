/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Implementation
public import Solutions.Proofs.OptimalOrder

/-! # Theorem 5.1 • Gaussian average control and the hard-budget expansion -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

/-- Theorem 5.1, pp. 16–20. The price is any strict witness. Neither WIP
stability nor full noise rank is required. The two infima are extended reals. -/
theorem theorem_5_1 :
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) (ν : ℝ),
    D.Standard → C.Singular D → C.Strict D ν →
    (∃ L, LipschitzWith L (C.JOpt D ν)) ∧
    (∀ β : ℝ,
      (∀ x ∈ tangent d,
        C.infUpper D ν β x = ENNReal.ofReal (C.JOpt D ν β) ∧
        C.infLower D ν β x = ENNReal.ofReal (C.JOpt D ν β) ∧
        (∀ ρ, C.Admissible D β x ρ →
          ENNReal.ofReal (C.JOpt D ν β) ≤ liminf (C.average D ν ρ) atTop) ∧
        ∀ θ ∈ Set.Ioo (0 : ℝ) 1, C.discounted D ν β θ x < ⊤) ∧
      C.DiscountLimit D ν β (C.v D ν β) ∧
      ConvexOn ℝ (tangent d : Set (V d)) (C.v D ν β) ∧
      (∃ L, LipschitzOnWith L (C.v D ν β) (tangent d)) ∧
      (∀ x ∈ tangent d, ∀ z ∈ C.invisible D, C.v D ν β (x + z) = C.v D ν β x) ∧
      C.v D ν β 0 = 0 ∧
      (∀ m ∈ tangent d, Integrable (fun z => C.v D ν β (m + z)) (C.noise D)) ∧
      C.ACOE D ν β ∧ (∃ σ, C.Selects D ν β σ) ∧
      (∀ σ, C.Selects D ν β σ → C.OptimalSelector D ν β σ) ∧
      0 < C.leadOpt D ν β) ∧
    OnWindows C.q Budget.t D.lossOpt ∧
    ∀ R : ℝ, 0 < R → ∃ M r : ℝ, 0 < M ∧ 0 < r ∧
      ∃ h n₀ : ℕ, C.ReturnBlock D h ∧ ∀ b : Budget, n₀ ≤ b.N → window C.q R b →
        let first := b.t * C.leadOpt D ν (b.beta C.q)
        let err := M * b.t ^ ((1 : ℝ) + C.kappa D)
        (∀ ι, -M * b.t^2 ≤ D.lossOpt b ι - first ∧ D.lossOpt b ι - first ≤ err) ∧
        ∀ σ, C.Selects D ν (b.beta C.q) σ →
          C.Achieves D b σ r h (fun L => L - first ≤ err) := by
  intro d D C ν hS h hs
  obtain ⟨T⟩ := h.trackingData hS ν
  refine ⟨⟨_,T.opt_lip h hS hs⟩,?_,h.opt_windows hS hs,T.bounds h hS hs⟩
  intro β
  have H := T.optimal h hS hs β
  have G := H.normal
  refine ⟨?_,T.v_limit h hS hs β,G.convex,⟨_,G.lip.lip.lipschitzOnWith⟩,
    fun _ hx _ hz => G.coset hx hz,G.zero,fun m _ => G.lip.shift C D m,
    H.acoe,H.select h hS.1,fun _ hσ => H.verify h hS hs hσ,H.positive h hS hs⟩
  intro x hx
  obtain ⟨_,hu,hl⟩ := H.costs h hS hs hx
  exact ⟨hu,hl,fun _ ha => ha.lower_average hS hs G,T.discounted_finite h hS hs β hx⟩

end Whittle
