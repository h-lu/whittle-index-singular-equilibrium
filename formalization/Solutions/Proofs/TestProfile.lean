/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TiltEstimates
public import Solutions.Proofs.Poisson

/-! # Continuous parameter families with uniform polynomial bounds on each window -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Gaussian Support
open Real (exp exp_pos)
open scoped ContDiff
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ} {i : Branch}

namespace Cut
structure Profile (C : Cut d) (D : Arm d) (k : ℕ) (f : ℝ → V d → ℝ) : Prop where
  cont : Continuous (fun p : ℝ × V d => f p.1 (C.proj D p.2))
  growth : ∀ R : ℝ, 0 < R → ∃ A : ℝ, 0 ≤ A ∧
    ∀ β, |β| ≤ R → ∀ x ∈ C.visible D, |f β x| ≤ A*(1+‖x‖)^k

namespace Profile
variable {f : ℝ → V d → ℝ} {L : V d →L[ℝ] V d}
    (H : C.Profile D k f)
include H

theorem cont_fixed (β : ℝ) : Continuous (fun x => f β (C.proj D x)) :=
  H.cont.comp (continuous_const.prodMk continuous_id)

theorem window (hR : 0 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → C.SmoothInput D (f β) A k := by
  obtain ⟨A,hA,hg⟩ := H.growth R hR
  refine ⟨A,hA,fun β hβ => ⟨hA,H.cont_fixed β,fun x => ?_⟩⟩
  refine (hg _ hβ _ (C.proj_mem D x)).trans ?_
  gcongr
  exact C.norm_proj D x

theorem smooth (hL : C.Lifts D L) (β : ℝ) :
    ContDiff ℝ ∞ (C.projectedSmooth D (f β)) := by
  obtain ⟨_,_,ha⟩ := H.window (show 0 < |β| + 1 by positivity)
  exact (ha β (le_add_of_nonneg_right zero_le_one)).smooth hL

theorem joint (hL : C.Lifts D L) (n : ℕ) :
    Continuous (fun p : ℝ × V d => iteratedFDeriv ℝ n (C.projectedSmooth D (f p.1)) p.2) := by
  apply continuous_iff_seqContinuous.mpr
  intro p q hp
  obtain ⟨R,hR,hq,hp'⟩ := bound_sequence hp.fst_nhds
  obtain ⟨A,hA,hs⟩ := H.window hR
  obtain ⟨M,hM⟩ := hp.snd_nhds.norm.bddAbove_range
  let F := fun j => C.probe D (f (p j).1) (p j).2
  let g := C.probe D (f q.1) q.2
  have hb (j z) : ‖F j z‖ ≤ A*(1+M)^k*(1+‖C.sample D‖)^k * exp (k*‖z‖) := by
    refine ((hs _ (hp' j)).probe_bound _ _).trans ?_
    gcongr
    exact hM (Set.mem_range_self j)
  have ht (z) : Tendsto (fun j => F j z) atTop (𝓝 (g z)) := by
    have hx := hp.fst_nhds.prodMk_nhds (hp.snd_nhds.add_const (C.sample D z))
    exact (H.cont.tendsto _).comp hx
  have h₁ (j) : Test (stdGaussian (V d)) (F j) := (hs _ (hp' j)).probe_test _
  have h₂ : Test (stdGaussian (V d)) g := (hs _ hq).probe_test _
  have hh := h₂.deriv_tendsto h₁ L n hb ht
  dsimp only [Function.comp_def]
  rw [(hs _ hq).deriv hL]
  exact hh.congr' (Eventually.of_forall fun j => ((hs _ (hp' j)).deriv hL n _).symm)

end Profile
end Cut

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem bias_profile : C.Profile D 1 (fun β => C.bias D ν β i) := by
  cases i with
  | priority =>
    obtain ⟨hc,_,hb⟩ := Proofs.poisson _ _ _ H.1 H.2.1 H.2.2.2.1 H.2.2.1 ν H.2.2.2.2
    refine ⟨hc,?_⟩
    intro R hR
    obtain ⟨M,_,hM,_,_,he⟩ := hb R hR
    exact ⟨M,hM.le,fun β hβ x hx => by rw [pow_one]; exact (he β hβ x (Cut.visible_mem hx)).2.1⟩
  | optimum =>
    obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
    refine ⟨T.v_cont H.2.1 H.1 H.2.2.2 H.2.2.1,fun _ _ => ⟨T.K,T.k_nonneg,?_⟩⟩
    intro β _ x _
    rw [pow_one]
    exact ((T.optimal H.2.1 H.1 H.2.2.2 β).normal.absolute x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) T.k_nonneg)

theorem bias_factor (β : ℝ) : C.Factors D (C.bias D ν β i) := by
  cases i with
  | priority => exact H.2.1.hW_proj H.1.1 ν β
  | optimum =>
    obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
    exact (T.optimal H.2.1 H.1 H.2.2.2 β).normal.factor

end Support.BranchData
end Whittle
