/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ExchangeEnergy

/-! # Lipschitz transport from each optimizer to a nearby optimal face -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos)
open Metric Support

variable {d : ℕ} {a b : ℝ}

theorem cancel_square (hb : 0 ≤ b) (he : a^2 ≤ b*a) : a ≤ b := by
  by_contra! ht
  nlinarith only [he,mul_lt_mul_of_pos_right ht (hb.trans_lt ht)]

namespace Cut
variable {C : Cut d} {D : Arm d} {ν β R r : ℝ} {x y u : V d}

def TransportBound (C : Cut d) (D : Arm d) (ν β M : ℝ) :=
  ∀ r, 1 ≤ r → ∀ x ∈ tangent d, ∀ y ∈ tangent d, ‖x‖ ≤ r → ‖y‖ ≤ r →
    ∀ u ∈ C.minimizers D ν β x, ∃ w ∈ C.minimizers D ν β y,
      ‖u-w‖ ≤ expQuad M r * ‖x-y‖

theorem Singular.transport_bound (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    (hr : C.Rank D) (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ β, |β| ≤ R → C.TransportBound D ν β M := by
  obtain ⟨U,hU,hb⟩ := h.minimum_bound hS hs hR
  obtain ⟨L,hL,hl⟩ := h.exchange_bound hS hs hr
  obtain ⟨A,hA,ha⟩ := h.near_minimum hS hs hr hR
  let P := 2+2*U+2*‖C.H‖
  have hP : 0 < P := by unfold P; positivity
  let M := ‖C.H‖ + A*L + A*P^2
  refine ⟨M,by unfold M; positivity,?_⟩
  intro β hβ r hr' x hx y hy hrx hry u hu
  obtain ⟨p,hp,hp',hg⟩ := hl _ x hx y hy u hu
  have hu' := hb β hβ x hx u hu
  have hc : size y (u-p) ≤ P*r := by
    have hh := hp'.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add hrx hry)) (norm_nonneg _))
    unfold size P
    linarith only [norm_sub_le u p,hu',hh,hry,hr',
      mul_le_mul_of_nonneg_left hrx hU.le,mul_le_mul_of_nonneg_left hr' hU.le]
  obtain ⟨w,hw,hw'⟩ := ha β hβ y hy (u-p) hp
  have hk := mul_le_mul_of_nonneg_left (hg _ hw) (expQuad_pos hA (size y (u-p))).le
  have ht : ‖u-p-w‖ ≤ A*exp (A*P^2*r^2)*L*‖x-y‖ := by
    apply cancel_square (by positivity)
    refine hw'.trans (hk.trans ?_)
    have hh := expQuad_scale hA.le (size_pos y (u-p)).le hc
    apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ L*‖u-p-w‖*‖x-y‖)).trans_eq
    ring
  refine ⟨w,hw,?_⟩
  have hz := (norm_add_le p (u-p-w)).trans (add_le_add hp' ht)
  rw [show p+(u-p-w) = u-w by abel,← add_mul] at hz
  refine hz.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hc' := le_mul_of_one_le_right (norm_nonneg C.H)
    (Real.one_le_exp (by positivity : 0 ≤ A*P^2*r^2))
  refine le_trans ?_ (expQuad_combine (A := ‖C.H‖+A*L) (B := A*P^2) (M := M) (by positivity)
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)) r)
  linarith only [hc']

end Cut
end Whittle
