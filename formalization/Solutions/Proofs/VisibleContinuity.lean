/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ProjectInvariant

/-! # Projected stationary laws and continuous dependence of all positive moments -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ} {i : Branch}
    {P : ℕ → Measure (V d)} {μ : Measure (V d)} {z : ℕ → ℝ}

variable (H : BranchData C D ν i)
include H

theorem invariant (β : ℝ) : C.YInvariant D ν β i (projectedLaw C D ν β i) := by
  apply Classical.epsilon_spec
  cases i with
  | priority =>
    have hw : D.Uniform C.q C.p ∧ ν ∈ C.prices D := H.2.2.2
    exact ⟨_,H.project_priority rfl (H.2.1.stationary H.1 hw.1 β)⟩
  | optimum =>
    obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
    obtain ⟨_,hμ⟩ := (T.optimal H.2.1 H.1 H.2.2.2 β).nonempty_occupations H.2.1 H.1 H.2.2.2
    exact ⟨_,H.project_opt rfl hμ⟩

theorem tails (hR : 0 < R) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ β, |β| ≤ R → SquareTail (projectedLaw C D ν β i) c M := by
  cases i with
  | priority =>
    have hw : D.Uniform C.q C.p ∧ ν ∈ C.prices D := H.2.2.2
    obtain ⟨c,M,hc,hM,hh⟩ := H.2.1.stationary_square H.1 hw.1 R
    refine ⟨c,M,hc,hM,fun β hb => ?_⟩
    rw [H.invariant_unique (H.invariant β) (H.project_priority rfl (hh β hb).1)]
    exact (hh β hb).2.project hc C D
  | optimum =>
    have hs : C.Strict D ν := H.2.2.2
    obtain ⟨c,M,hc,hM,hh⟩ := H.2.1.occupation_tails H.1 hs hR
    obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
    refine ⟨c,M,hc,hM,fun β hb => ?_⟩
    obtain ⟨_,hμ⟩ := (T.optimal H.2.1 H.1 hs β).nonempty_occupations H.2.1 H.1 hs
    rw [H.invariant_unique (H.invariant β) (H.project_opt rfl hμ)]
    exact (hh β hb _ hμ).project hc C D

theorem invariant_limit (hz : Tendsto z atTop (𝓝 β)) (hw : WeakL P μ)
    (hi : ∀ n, C.YInvariant D ν (z n) i (P n)) : C.YInvariant D ν β i μ := by
  let f := fun a : ℝ × V d × V d => C.visibleStep D ν a.1 i a.2
  have hc : Continuous f := H.visible_cont
  have he (γ : ℝ) (ρ : Measure (V d)) :
      ((ρ.prod (C.noise D)).map (Prod.mk γ)).map f = C.visibleEvolution D ν γ i ρ := by
    rw [Measure.map_map hc.measurable (show Measurable (fun t : V d × V d => (γ,t)) from by fun_prop)]
    rfl
  have ht := ((hw.prod (WeakL.const (C.noise D))).parameter hz).map hc
  have hh : (fun n => C.visibleEvolution D ν (z n) i (P n)) = P :=
    funext fun n => (hi n).fixed
  simp only [he,hh] at ht
  have hp := hw.carried fun n => (hi n).2.1
  refine ⟨hw.1,hp,?_⟩
  rw [← C.visible_eq D ν β i hp]
  exact ht.unique hw

theorem law_cont (hz : Tendsto z atTop (𝓝 β)) :
    LawLimit (fun n => projectedLaw C D ν (z n) i) (projectedLaw C D ν β i) := by
  obtain ⟨R,hR,_,hb⟩ := bound_sequence hz
  obtain ⟨c,M,hc,hM,hm⟩ := H.tails hR
  refine weak_identify (fun n => (H.invariant _).1) (H.invariant _).1 hc hM.le
    (fun n => hm _ (hb n)) ?_
  intro φ hφ μ hw
  exact H.invariant_unique (H.invariant_limit (hz.comp hφ) hw fun _ => H.invariant _) (H.invariant _)

end Support.BranchData

theorem Proofs.projected : Lemma_7_2 := by
  intro d D C ν hS h hs hr
  obtain ⟨T⟩ := h.trackingData hS ν
  have H : BranchData C D ν .optimum := ⟨hS,h,hr,hs⟩
  have hc := T.mean_cost_cont h hS hs hr
  refine ⟨?_,T.v_cont h hS hs hr,hc.fst,hc.snd,fun _ hR => H.tails hR,fun _ _ => H.law_cont⟩
  intro β
  have ho := T.optimal h hS hs β
  have hi := H.invariant β
  exact ⟨T.v_limit h hS hs β,fun _ => T.discount_unique h hS hs hr,
    fun x hx => ⟨ho.minima_projection h hS.1 hx,ho.minima (C.proj_tangent D x),
      fun _ => ho.common_projected h hS hs hr hx⟩,
    ⟨_,hi,fun _ hj => H.invariant_unique hj hi⟩,hi,H.positive hi⟩

end Whittle
