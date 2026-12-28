/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.JetCalculus

/-! # Uniform differentiability estimates for the second Bellman objective -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ} {i : Branch}

theorem Cut.Profile.jets {f : ℝ → V d → ℝ} {L : V d →L[ℝ] V d} (H : C.Profile D k f)
    (hL : C.Lifts D L) (hR : 0 < R) :
    JetBounds R k (fun β => C.projectedSmooth D (f β)) :=
  ⟨H.smooth hL,H.derivative_bound hL hR⟩

def Cut.driftLinear (C : Cut d) (D : Arm d) : V d × V d →L[ℝ] V d :=
  ((C.A D).coprod (C.B D)).toContinuousLinearMap

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem bias_jets (hR : 0 < R) :
    JetBounds R 1 (fun β => C.projectedSmooth D (C.bias D ν β i)) := by
  obtain ⟨L,hL⟩ := H.2.2.1.lift H.2.1 H.1.1
  exact H.bias_profile.jets hL hR

theorem second_jets (hR : 0 < R) :
    JetBounds R (growth i) (fun β => C.smooth D (secondBias C D ν β i)) := by
  obtain ⟨L,hL⟩ := H.2.2.1.lift H.2.1 H.1.1
  rw [show (fun β => C.smooth D (secondBias C D ν β i)) = _ from
    funext fun β => funext (H.second_smooth_eq β)]
  simp_rw [H.row_smooth_eq hL]
  refine JetBounds.add ?_ (H.visible_profile.jets hL hR)
  rw [growth_eq]
  refine JetBounds.add ((H.B0_rows.evaluate (C.regress D L)).jets hL hR) ?_
  rw [add_comm]
  apply JetBounds.sum
  intro j
  let A := (EuclideanSpace.proj (𝕜 := ℝ) j).comp (C.innovationRemainder D L)
  exact (JetBounds.linear R A).bilinear ((H.B0_rows.profile (e j)).jets hL hR)
    (ContinuousLinearMap.mul ℝ ℝ)

theorem bias_higher (hR : 0 < R) {n : ℕ} (hn : n ≠ 0) :
    JetBounds R (rowDegree i) (fun β => iteratedFDeriv ℝ n
      (C.projectedSmooth D (C.bias D ν β i))) := by
  refine ⟨((H.bias_jets hR).jet n).smooth,fun j => ?_⟩
  simp_rw [JetBounds.norm_iterated]
  exact H.bias_derivative hR (show j+n ≠ 0 by omega)

theorem objective_jets (hR : 0 < R) :
    JetBounds R (growth i) (fun β (z : V d × V d) => secondObjective C D ν β i z.1 z.2) := by
  have h2 := (H.bias_higher hR (show 2 ≠ 0 by decide)).right (C.driftLinear D)
  have h3 := (H.bias_higher hR (show 3 ≠ 0 by decide)).right (C.driftLinear D)
  simp_rw [secondObjective,C.correction_forms]
  refine JetBounds.add ?_ ((H.second_jets hR).right (C.driftLinear D))
  rw [growth_eq]
  refine JetBounds.add (JetBounds.add ?_ ?_) ((h3.left (thirdForm (C.third D))).raise (by omega))
  · exact h2.bilinear (JetBounds.linear R (ContinuousLinearMap.fst ℝ (V d) (V d)))
      (secondForm (C.baseCov D))
  · exact h2.bilinear (JetBounds.linear R (ContinuousLinearMap.snd ℝ (V d) (V d)))
      (secondForm (C.deltaCov D))

end Support.BranchData
end Whittle
