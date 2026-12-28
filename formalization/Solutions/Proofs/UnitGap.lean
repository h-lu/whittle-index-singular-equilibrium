/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.DyadicGap
public import Solutions.Proofs.ParameterBias

/-! # Uniform midpoint separation on visible unit vectors and compact parameter intervals -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Gaussian

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν : ℝ}

def unitWindow (C : Cut d) (D : Arm d) (R : ℝ) : Set (ℝ × V d) :=
  Set.Icc (-R) R ×ˢ (Metric.sphere 0 1 ∩ (C.visible D : Set (V d)))

theorem unitWindow_iff {R : ℝ} {p : ℝ × V d} :
    p ∈ C.unitWindow D R ↔ |p.1| ≤ R ∧ ‖p.2‖ = 1 ∧ p.2 ∈ C.visible D := by
  simp [unitWindow,abs_le]

namespace TrackingData
variable (T : C.TrackingData D ν) (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hr : C.Rank D)
include T h hS hs hr

theorem unit_cont (R : ℝ) :
    ContinuousOn (fun p : ℝ × V d => C.tapered D (C.v D ν p.1) p.2 0) (C.unitWindow D R) := by
  have H (β) := (T.optimal h hS hs β).normal
  unfold tapered
  refine continuousOn_of_dominated (bound := fun _ => 2*T.K)
    (fun p _ => (taper_int (sample_int (H p.1).lip C D p.2 0).1).aestronglyMeasurable)
    (fun p hp => ae_of_all _ fun z => ?_) (integrable_const _) (ae_of_all _ fun z => ?_)
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (taper_le z)).trans ?_
    simpa only [(unitWindow_iff.mp hp).2.1,mul_one] using
      (H p.1).lip.mid_bound p.2 (0+C.sample D z)
  · let x := 0+C.sample D z
    have hx : x ∈ tangent d := (tangent d).add_mem (tangent d).zero_mem (sample_tangent h hS.1 z)
    have hu (f : ℝ × V d → V d) (hf : Continuous f)
        (hb : ∀ p ∈ C.unitWindow D R, f p ∈ tangent d) :
        ContinuousOn (fun p => C.v D ν p.1 (f p)) (C.unitWindow D R) :=
      ((T.v_cont h hS hs hr).comp (continuous_fst.prodMk hf)).continuousOn.congr
        (fun p hp => (H p.1).factor _ (hb p hp))
    have hv (p) (hp : p ∈ C.unitWindow D R) := visible_mem (unitWindow_iff.mp hp).2.2
    exact continuousOn_const.mul (((hu (fun p => x+p.2) (by fun_prop)
      (fun p hp => (tangent d).add_mem hx (hv p hp))).add
        (hu (fun p => x-p.2) (by fun_prop) (fun p hp => (tangent d).sub_mem hx (hv p hp)))).sub
      (continuousOn_const.mul (hu (fun _ => x) continuous_const (fun _ _ => hx))))

theorem unit_lower (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ β, |β| ≤ R → ∀ v ∈ C.visible D, ‖v‖ = 1 →
      c ≤ C.tapered D (C.v D ν β) v 0 := by
  have hc : IsCompact (C.unitWindow D R) := isCompact_Icc.prod
    ((isCompact_sphere _ _).inter_right (C.visible D).isClosed_of_finiteDimensional)
  by_cases he : (C.unitWindow D R).Nonempty
  · obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn he (T.unit_cont h hS hs hr R)
    obtain ⟨_,hn,hv⟩ := unitWindow_iff.mp hp
    have hp' : C.proj D p.2 ≠ 0 := by
      rw [proj_self hv,← norm_ne_zero_iff,hn]
      exact one_ne_zero
    refine ⟨C.tapered D (C.v D ν p.1) p.2 0,
      (T.optimal h hS hs p.1).tapered_strict h hS hs hr (visible_mem hv) hp',?_⟩
    intro β hβ v hv' hn'
    have hw : (β,v) ∈ C.unitWindow D R := unitWindow_iff.mpr ⟨hβ,hn',hv'⟩
    have hk := hm hw
    exact hk
  exact ⟨1,one_pos,fun β hβ v hv hn => (he ⟨(β,v),unitWindow_iff.mpr ⟨hβ,hn,hv⟩⟩).elim⟩

end TrackingData
end Cut
end Whittle
