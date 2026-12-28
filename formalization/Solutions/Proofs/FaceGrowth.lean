/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.MinimumTransport

/-! # Quadratic residual growth and joint Lipschitz bounds for optimal faces -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos)
open Metric Support

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β R P r : ℝ} {x y : V d}

theorem TransportBound.dist (H : C.TransportBound D ν β P) (hP : 0 < P)
    (hr : 1 ≤ r) (hx : x ∈ tangent d) (hy : y ∈ tangent d) (hrx : ‖x‖ ≤ r) (hry : ‖y‖ ≤ r) :
    hausdorffDist (C.minimizers D ν β x) (C.minimizers D ν β y) ≤ expQuad P r * ‖x-y‖ := by
  apply hausdorffDist_le_of_infDist (mul_nonneg (expQuad_pos hP _).le (norm_nonneg _))
  · intro u hu
    obtain ⟨v,hv,hb⟩ := H r hr x hx y hy hrx hry u hu
    exact (infDist_le_dist_of_mem hv).trans (by rwa [dist_eq_norm])
  intro u hu
  obtain ⟨v,hv,hb⟩ := H r hr y hy x hx hry hrx u hu
  exact (infDist_le_dist_of_mem hv).trans (by rwa [dist_eq_norm,norm_sub_rev x])

theorem Singular.face_lip (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    (hr : C.Rank D) (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ β, |β| ≤ R → ∀ r : ℝ, 1 ≤ r →
      ∀ x ∈ tangent d, ∀ y ∈ tangent d, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖C.projectedMean D ν β .optimum x - C.projectedMean D ν β .optimum y‖ +
      |firstCost C D ν β x - firstCost C D ν β y| +
      hausdorffDist (C.minimizers D ν β x) (C.minimizers D ν β y) ≤ expQuad M r * ‖x-y‖ := by
  obtain ⟨T⟩ := h.trackingData hS ν
  obtain ⟨P,hP,ht⟩ := h.transport_bound hS hs hr hR
  obtain ⟨A,hA,ha⟩ := linear_bound (C.A D)
  obtain ⟨B,hB,hb⟩ := linear_bound (C.B D)
  let L := A + (B+‖C.cost D ν‖+1)*P
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨L+P,by positivity,?_⟩
  intro β hβ r hr' x hx y hy hrx hry
  have H := T.optimal h hS hs β
  obtain ⟨u,hu⟩ := H.minima hx
  obtain ⟨w,hw,he⟩ := ht β hβ r hr' x hx y hy hrx hry u hu
  obtain ⟨hc,hm⟩ := H.common h hS hs hr hx hu
  obtain ⟨hc',hm'⟩ := H.common h hS hs hr hy hw
  rw [← hc,← hc',← hm,← hm',← dot_sub,← map_sub,drift,drift,add_sub_add_comm,← map_sub,← map_sub]
  have hd := (C.norm_proj D _).trans ((norm_add_le _ _).trans
    (add_le_add (ha (x-y)) ((hb (u-w)).trans (mul_le_mul_of_nonneg_left he hB))))
  have hl := (abs_dot (C.cost D ν) (u-w)).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  refine (add_le_add (add_le_add hd hl) ((ht β hβ).dist hP hr' hx hy hrx hry)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (expQuad_combine hL
    (le_add_of_nonneg_right hP.le) (le_add_of_nonneg_left hL) r) (norm_nonneg _))
  have hh := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA
    (Real.one_le_exp (by positivity : 0 ≤ P*r^2))) (norm_nonneg (x-y))
  unfold expQuad L
  linarith only [hh]

end Cut

theorem Proofs.faceGrowth : Lemma_7_3 := by
  intro d D C ν hS h hs hr R hR
  obtain ⟨T⟩ := h.trackingData hS ν
  obtain ⟨A,hA,ha⟩ := h.near_minimum hS hs hr hR
  obtain ⟨B,hB,hb⟩ := h.face_lip hS hs hr hR
  refine ⟨A+B,by positivity,?_⟩
  intro β hβ
  constructor
  · intro x hx u hu
    have H := T.optimal h hS hs β
    obtain ⟨w,hw,he⟩ := ha β hβ x hx u hu
    rw [← H.minima_projection h hS.1 hx]
    have ht := infDist_le_dist_of_mem (x := u) hw
    rw [dist_eq_norm] at ht
    exact (pow_le_pow_left₀ infDist_nonneg ht 2).trans (he.trans
      (mul_le_mul_of_nonneg_right (expQuad_mono hA.le (le_add_of_nonneg_right hB.le) _)
        (H.residual_nonneg hx hu)))
  intro r hr' x hx y hy hrx hry
  exact (hb β hβ r hr' x (Cut.visible_mem hx) y (Cut.visible_mem hy) hrx hry).trans
    (mul_le_mul_of_nonneg_right (expQuad_mono hB.le (le_add_of_nonneg_left hA.le) _)
      (norm_nonneg _))

end Whittle
