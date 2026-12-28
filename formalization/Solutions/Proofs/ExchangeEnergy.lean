/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ActionExchange
public import Solutions.Proofs.SmoothDifferences

/-! # Mixed-difference bounds for a pair of exchanged controls -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K L : ℝ} {x y u w p v : V d}

def MixBound (C : Cut d) (D : Arm d) (ν β L : ℝ) :=
  ∀ a ∈ tangent d, ∀ b ∈ tangent d, ∀ z ∈ tangent d,
    let g := C.smooth D (C.v D ν β)
    |(g a - g (a-z)) - (g b - g (b-z))| ≤ L*‖a-b‖*‖z‖

namespace Candidate
variable (H : C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β))
    (h : C.Singular D) (hD : D.Stochastic)
include H h hD

theorem mean_residual (hx : x ∈ tangent d) (u : V d) :
    C.residual D ν β x u = dot (C.cost D ν) u +
      C.smooth D (C.v D ν β) (C.actionMean D x u) - (C.JOpt D ν β + C.v D ν β x) := by
  rw [residual,objective,H.smooth_mean h hD hx,actionMean,
    H.normal.factor.projected_eq h hD (C.proj_tangent D _)]

theorem exchange_energy (hl : C.MixBound D ν β L) (hx : x ∈ tangent d) (hy : y ∈ tangent d)
    (hu : u ∈ C.minimizers D ν β x) (hw : w ∈ C.minimizers D ν β y)
    (hp : w+p ∈ C.actions β x) :
    C.residual D ν β y (u-p) ≤
      L * ‖C.actionMean D y w - C.actionMean D y (u-p)‖ * ‖C.actionMean D (x-y) p‖ := by
  let z := C.actionMean D (x-y) p
  have ha : C.actionMean D x (w+p)-z = C.actionMean D y w := by
    simp only [z,actionMean,drift,map_add,map_sub]
    abel
  have hb : C.actionMean D x u-z = C.actionMean D y (u-p) := by
    simp only [z,actionMean,drift,map_add,map_sub]
    abel
  have ht := (abs_le.mp (hl _ (visible_mem (C.actionMean_mem D x (w+p)))
    _ (visible_mem (C.actionMean_mem D x u))
    z (visible_mem (C.actionMean_mem D (x-y) p)))).2
  have he : C.actionMean D x (w+p)-C.actionMean D x u =
      C.actionMean D y w - C.actionMean D y (u-p) := by rw [← ha,← hb,sub_sub_sub_cancel_right]
  rw [ha,hb,he] at ht
  have hn := H.residual_nonneg hx hp
  have hu' : C.residual D ν β x u = 0 := hu.2
  have hw' : C.residual D ν β y w = 0 := hw.2
  simp only [H.mean_residual h hD hx,H.mean_residual h hD hy,dot_add,dot_sub] at hn hu' hw' ⊢
  unfold z at ht
  linarith only [hn,hu',hw',ht]

end Candidate

theorem Singular.exchange_bound (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    (hr : C.Rank D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ β, ∀ x ∈ tangent d, ∀ y ∈ tangent d, ∀ u ∈ C.minimizers D ν β x,
      ∃ p, u-p ∈ C.actions β y ∧ ‖p‖ ≤ ‖C.H‖ * ‖x-y‖ ∧
        ∀ w ∈ C.minimizers D ν β y,
          C.residual D ν β y (u-p) ≤ M * ‖(u-p)-w‖ * ‖x-y‖ := by
  obtain ⟨T⟩ := h.trackingData hS ν
  obtain ⟨L,hL,hl⟩ := hr.mixed h hS.1 T.K
  obtain ⟨A,hA,ha⟩ := linear_bound (C.A D)
  obtain ⟨B,hB,hb⟩ := linear_bound (C.B D)
  refine ⟨L*B*(A+B*‖C.H‖),by positivity,?_⟩
  intro β x hx y hy u hu
  have H := T.optimal h hS hs β
  obtain ⟨v,hv⟩ := H.minima hy
  obtain ⟨p,hp,hq,hp'⟩ := exchange hu.1 hv.1
  refine ⟨p,hp,hp',?_⟩
  intro w hw
  have he : C.actionMean D y v = C.actionMean D y w :=
    (H.common h hS hs hr hy hv).2.trans (H.common h hS hs hr hy hw).2.symm
  have ht := H.exchange_energy h hS.1 (hl _ H.normal.factor H.normal.lip) hx hy hu hv hq
  rw [he,norm_sub_rev,actionMean_sub] at ht
  have hz : ‖C.actionMean D (x-y) p‖ ≤ (A+B*‖C.H‖)*‖x-y‖ := by
    refine (C.norm_proj _ _).trans ((norm_add_le _ _).trans ?_)
    rw [add_mul,mul_assoc B]
    exact add_le_add (ha _) ((hb _).trans (mul_le_mul_of_nonneg_left hp' hB))
  refine ht.trans ((mul_le_mul (mul_le_mul_of_nonneg_left
    ((C.norm_proj _ _).trans (hb _)) hL) hz (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

end Cut
end Whittle
