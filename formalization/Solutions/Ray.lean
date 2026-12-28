/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Comparison
public import Whittle.Scaling
public import Solutions.Proofs.RayLimit

/-! # Supporting proposition • first-order comparison and Proposition 6.1 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

/-- Equations (6.1)–(6.3) and Proposition 6.1, pp. 20–21. The residual test
needs full projected support for the everywhere implication. -/
theorem theorem_6_1 :
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) (ν : ℝ),
    D.Standard → C.Singular D → D.Uniform C.q C.p → C.Strict D ν →
    FirstOrder C.q D.gain (C.gainCoefficient D ν) ∧
    (∀ β, C.gainCoefficient D ν β =
      ∫ x, C.residual D ν β x (C.w β x) ∂C.mu D β) ∧
    (∀ x ∈ tangent d, Summable (C.deterministicCosts D ν x)) ∧
    (C.Rank D →
      Quadratic C.q D.gain (C.gainCoefficient D ν) ∧
      (∀ β, C.JW D ν β = C.JOpt D ν β ↔
        ∀ x ∈ tangent d, C.w β x ∈ C.minimizers D ν β x) ∧
      ((∃ x u, C.Improving D ν x u) →
        (∀ β, C.JOpt D ν β < C.JW D ν β) ∧ OnWindows C.q Budget.t D.gain)) := by
  intro d D C ν hS h hu hs
  obtain ⟨T⟩ := h.trackingData hS ν
  refine ⟨h.gain_first hS hu hs,fun β => ((T.optimal h hS hs β).gain_integral h hS hu).2,
    fun _ hx => h.ray_sum hS hu ν hx,?_⟩
  intro hr
  exact ⟨h.gain_quadratic hS hu hs hr,fun β => (T.optimal h hS hs β).gain_eq h hS hu hr,
    h.improves hS hu hs hr⟩

end Whittle
