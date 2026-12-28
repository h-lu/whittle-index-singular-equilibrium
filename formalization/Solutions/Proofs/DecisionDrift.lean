/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ReturnTrajectories

/-! # Lyapunov errors at rounded decisions and after contracted return blocks -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
open Real (exp exp_pos)
namespace Epoch
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {σ : Selector d} {π : Policy d b}
    {ν R K M c B r s : ℝ} {k : ℕ} {L : V d → ℝ}

def nextError (C : Cut d) (D : Arm d) (b : Budget) (π : Policy d b) (L : V d → ℝ)
    (s c : ℝ) (x : Pop d b) (n : ℕ) :=
  D.run π (fun _ y => radial c (L (C.X b (counts y)) - s*L (C.X b (counts x)))) n [] x

variable (H : C.StableControl D ν (b.beta C.q) (C.JOpt D ν (b.beta C.q))
  (C.v D ν (b.beta C.q)) L M s)
include H

theorem far_decision (h : C.Singular D) (hD : D.Stochastic) (hw : window C.q R b)
    (hh : ∀ x ∈ tangent d, ‖(C.returnDrift D)^[k] x‖ ≤ s/M^2*‖x‖)
    (hc : 0 < c) (hf : FarBound C D R k c B) {x : Pop d b}
    (hp : C.FarPath b π k [] x) :
    nextError C D b π L s (scale c d M) x k ≤ exp 1 + B + 1 := by
  let z := C.X b (counts x)
  let X := (C.returnDrift D)^[k] z
  have hm := H.pos
  have hx := h.X_mem (counts_valid x)
  have hv : M*‖X‖ ≤ s*L z := by
    have hu : ‖X‖ ≤ s/M^2*‖z‖ := hh z hx
    have he : M*(s/M^2*‖z‖) = s*(‖z‖/M) := by field_simp
    exact (mul_le_mul_of_nonneg_left hu hm.le).trans (he.trans_le
      (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) hm.le).trans (H.lower z hx)) H.rate.le))
  refine run_compare hD π k [] x _ (fun y => ‖C.X b (counts y)-X‖)
    hc hm ?_ (hf b hw π [] x hp)
  intro y
  let w := C.X b (counts y)
  have ht : ‖w‖ ≤ ‖w-X‖+‖X‖ := by simpa using norm_add_le (w-X) X
  change L w-s*L z ≤ M*(1+‖w-X‖+0)
  linarith only [H.upper w (h.X_mem (counts_valid y)),hv,mul_le_mul_of_nonneg_left ht hm.le]

theorem near_decision (h : C.Singular D) (hD : D.Stochastic) (hk : 0 ≤ K)
    (hb : ∀ u, ‖C.B D u‖ ≤ K * ‖u‖)
    (hσ : C.Selects D ν (b.beta C.q) σ) (hp : C.Implements b σ r k π)
    {x : Pop d b} (hx : ‖C.X b (counts x)‖ ≤ r/b.t) :
    nextError C D b π L s (scale 1 d (M*(1+K*d))) x 1 ≤ exp 1 + 1 + bound d := by
  let z := C.X b (counts x)
  let u := σ z
  let q := C.drift D z u
  have hz := h.X_mem (counts_valid x)
  have hu := hσ.2 z hz
  have hm := H.pos
  have hq : L q ≤ s*L z + M := (H.minimizer hz hu).1
  rw [nextError,Arm.run]
  apply pmf_le
  intro a ha
  have hn := hp.near_round (hist := []) rfl hx ha
  let v := C.U b (counts x) (activeCounts x a)
  have he : ‖C.drift D z v-q‖ ≤ K*d := by
    unfold q
    rw [Cut.drift,Cut.drift,add_sub_add_left_eq_sub,← map_sub]
    have ht : ‖v-u‖ ≤ d*b.t := hn.norm hu.1
    exact (hb _).trans (mul_le_mul_of_nonneg_left
      (ht.trans (mul_le_of_le_one_right (by positivity) b.t_le_one)) hk)
  apply shock_estimate h hD
  intro y
  rw [Arm.run]
  let w := C.X b (counts y)
  have ht : ‖w-q‖ ≤ shock C D x a y + K*d :=
    (norm_sub_le_norm_sub_add_norm_sub w (C.drift D z v) q).trans (add_le_add le_rfl he)
  have hl : L w - L q ≤ M*‖w-q‖ :=
    (le_abs_self _).trans (H.lip w (h.X_mem (counts_valid y)) q (C.drift_mem hD hz u))
  have hd : L w - s*L z ≤ M*(1+K*d)*(1+0+shock C D x a y) := by
    have h0 : 0 ≤ shock C D x a y := norm_nonneg _
    linarith only [hl,hq,mul_le_mul_of_nonneg_left ht hm.le,
      show 0 ≤ M*K*d*shock C D x a y by positivity]
  simpa using split one_pos hD.1 (show 0 < M*(1+K*d) by positivity) hd

end Epoch
end Whittle
