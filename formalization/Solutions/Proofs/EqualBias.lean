/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SecondPoisson
public import Solutions.Proofs.GainResidual
public import Whittle.Support.Transfer

/-! # Equality of the leading costs fixes the two biases up to a constant -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ} {i : Branch}
    {g : ℝ → V d → ℝ} {x : V d}

theorem Cut.Profile.harmonic (F : C.Profile D (Support.growth i) g) (H : BranchData C D ν i)
    (he : ∀ y ∈ C.visible D, C.Ykernel D ν β i (g β) y = g β y)
    (hx : x ∈ C.visible D) : g β x = g β 0 := by
  have hR : 0 < |β|+1 := by positivity
  obtain ⟨W,φ,M,a,T⟩ := H.weight hR
  obtain ⟨B,K,r,_,_,hr,hr',ht⟩ := T.oscillation H hR F
  have hi (n : ℕ) (y) (hy : y ∈ C.visible D) :
      (C.Ykernel D ν β i)^[n] (g β) y = g β y := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine Eq.trans ?_ (he y hy)
      apply integral_congr_ae
      exact ae_of_all _ fun z => ih _ (C.nextY_mem D ν β i y z)
  have hb (n) : |g β x - g β 0| ≤ K*r^n*((B+W β x)+(B+W β 0)) := by
    obtain ⟨b,hb⟩ := ht β (le_add_of_nonneg_right zero_le_one) n
    have h1 := hb x (visible_mem hx)
    have h2 := hb 0 (tangent d).zero_mem
    rw [proj_self hx,hi _ _ hx] at h1
    rw [map_zero,hi _ _ (C.visible D).zero_mem] at h2
    rw [← sub_sub_sub_cancel_right _ _ b,mul_add]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hv := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul K).mul_const
    ((B+W β x)+(B+W β 0))
  rw [mul_zero,zero_mul] at hv
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' hv hb))

namespace Support.BranchData
variable (H : BranchData C D ν .optimum)
include H

theorem priority_data (hu : D.Uniform C.q C.p) : BranchData C D ν .priority :=
  ⟨H.1,H.2.1,H.2.2.1,hu,Cut.Strict.mem H.2.2.2⟩

theorem priority_selects (hu : D.Uniform C.q C.p) (he : C.JW D ν β = C.JOpt D ν β) :
    C.Selects D ν β (C.w β) := by
  obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
  have F := T.optimal H.2.1 H.1 H.2.2.2 β
  exact ⟨C.w_measurable β,(F.gain_eq H.2.1 H.1 hu H.2.2.1).mp he⟩

theorem equal_bias (hu : D.Uniform C.q C.p) (he : C.JW D ν β = C.JOpt D ν β) :
    ∃ a : ℝ, ∀ x ∈ tangent d, C.hW D ν β x = C.v D ν β x + a := by
  have P := H.priority_data hu
  have F := P.bias_profile.sub H.bias_profile
  let g := fun β x => C.hW D ν β x - C.v D ν β x
  have G : C.Profile D (growth .priority) g := F.raise
  have hd (y) (hy : y ∈ C.visible D) : C.Ykernel D ν β .priority (g β) y = g β y := by
    have ht := Cut.visible_mem hy
    have hb := H.priority_selects hu he
    have h₁ := (Proofs.poisson _ _ _ H.1 H.2.1 hu H.2.2.1 ν (Cut.Strict.mem H.2.2.2)).2.1 β y ht
    have h₂ := (hb.2 y ht).2
    have hm := C.f_mem H.1.1 β ht
    obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
    have hi := (T.optimal H.2.1 H.1 H.2.2.2 β).normal.lip.shift C D (C.f D β y)
    have hq : C.Ykernel D ν β .priority (g β) y =
        C.Q D β (C.hW D ν β) y - C.smooth D (C.v D ν β) (C.f D β y) := by
      rw [Cut.Q,Cut.smooth,← integral_sub h₁.2.2.1 hi]
      apply integral_congr_ae
      filter_upwards [(H.2.1.centered H.1.1).2.1] with z hz
      have ha := (tangent d).add_mem hm hz
      have hg : g β (C.f D β y+z) = g β (C.proj D (C.f D β y+z)) :=
        congrArg₂ (· - ·) (P.bias_factor β _ ha) (H.bias_factor β _ ha)
      rw [Cut.nextY,Cut.priority_mean,← map_add]
      exact hg.symm
    rw [hq]
    have hw := h₁.2.2.2
    rw [Cut.wCost,he] at hw
    rw [Cut.residual,Cut.objective] at h₂
    unfold g Cut.f
    linarith only [hw,h₂]
  refine ⟨g β 0,fun x hx => sub_eq_iff_eq_add'.mp ?_⟩
  exact (congrArg₂ (· - ·) (P.bias_factor β x hx) (H.bias_factor β x hx)).trans
    (G.harmonic P hd (C.proj_mem D x))

end Support.BranchData
end Whittle
