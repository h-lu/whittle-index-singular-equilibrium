/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Scaling
public import Solutions.Proofs.QuadraticLoss

/-! # Theorem 4.1 • the stationary Gaussian limit and WIP coefficient -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

/-- Theorem 4.1, pp. 12–13. No rank condition for uniqueness or the limit.
The tied-index estimate holds throughout a fixed neighborhood of q. -/
theorem theorem_4_1 :
  ∀ (d : ℕ) (D : Arm d) (C : Cut d),
    D.Standard → C.Singular D → D.Uniform C.q C.p →
    (∀ β : ℝ, C.WInvariant D β (C.mu D β) ∧
      (∀ μ, C.WInvariant D β μ → μ = C.mu D β) ∧
      ∀ B : ℕ → Budget, Approaches C.q β B →
        ∀ π : ℕ → CountLaw d, (∀ n, D.StationaryW (B n) (π n)) →
          LawLimit (fun n => C.scaledLaw (B n) (π n)) (C.mu D β)) ∧
    (∀ ν ∈ C.prices D,
      (∀ β, Integrable (C.wCost D ν β) (C.mu D β)) ∧
      Continuous (C.leadW D ν) ∧
      (D.index C.ell < D.index C.j → ∀ β, 0 < C.leadW D ν β) ∧
      FirstOrder C.q D.lossW (C.leadW D ν) ∧
      (C.Rank D → Quadratic C.q D.lossW (C.leadW D ν))) ∧
    (D.index C.ell = D.index C.j → ∃ r c M : ℝ, 0 < r ∧ 0 < c ∧ 0 < M ∧
      ∀ b : Budget, |b.alpha - C.q| ≤ r → ∀ ι, D.lossW b ι ≤ M * Real.exp (-c * b.N)) := by
  intro d D C hS h hu
  refine ⟨?_,?_,h.tied_loss hS hu⟩
  · intro β
    have hi := h.stationary hS hu β
    exact ⟨hi,fun _ hm => h.invariant_unique hS hu hm hi,
      fun _ hb _ => h.priority_limit hS hu hb⟩
  · intro ν hv
    exact ⟨h.wCost_int hS hu ν,h.lead_cont hS hu ν,h.lead_positive hS hu hv,
      h.first_order hS hu hv,h.quadratic hS hu hv⟩

end Whittle
