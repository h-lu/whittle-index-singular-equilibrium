/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.InvariantUnique

/-! # A Lipschitz Lyapunov function from a finite block of deterministic iterates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
variable {d : ℕ}
namespace Cut
variable (C : Cut d) (D : Arm d)

@[simp] theorem w_zero : C.w 0 0 = 0 := by simp [w,dot]

@[simp] theorem f_zero : C.f D 0 0 = 0 := by simp [f,drift]

def gauge (k : ℕ) (x : V d) := ∑ i ∈ range k, ‖(C.f D 0)^[i] x‖

theorem gauge_zero (k : ℕ) : C.gauge D k 0 = 0 := by
  unfold gauge
  simp [Function.iterate_fixed (C.f_zero D)]

theorem gauge_ge {k : ℕ} (hk : 0 < k) (x : V d) : ‖x‖ ≤ C.gauge D k x := by
  simpa only [gauge,Function.iterate_zero_apply] using
    (single_le_sum (f := fun i => ‖(C.f D 0)^[i] x‖) (fun i _ => norm_nonneg _) (mem_range.mpr hk))

theorem gauge_cont (k : ℕ) : Continuous (C.gauge D k) :=
  continuous_finsetSum _ fun i _ => ((C.continuous_f D 0).iterate i).norm

theorem gauge_bound (k : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x y, |C.gauge D k x - C.gauge D k y| ≤ L * ‖x-y‖ := by
  obtain ⟨P,hP,h⟩ := C.f_bound_same D
  have hl : 0 ≤ P := zero_le_one.trans hP
  have ht (i : ℕ) (x y : V d) : ‖(C.f D 0)^[i] x - (C.f D 0)^[i] y‖ ≤ P^i * ‖x-y‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (h _ _ _).trans (mul_le_mul_of_nonneg_left ih hl)
  refine ⟨1 + ∑ i ∈ range k, P^i,le_add_of_nonneg_right (by positivity),fun x y => ?_⟩
  rw [gauge,gauge,← sum_sub_distrib,add_mul,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ =>
    (abs_norm_sub_norm_le _ _).trans (ht i x y))).trans (le_add_of_nonneg_left (by positivity)))

theorem gauge_step (k : ℕ) (x : V d) :
    C.gauge D k (C.f D 0 x) = C.gauge D k x + ‖(C.f D 0)^[k] x‖ - ‖x‖ := by
  have he := sum_range_succ' (fun i => ‖(C.f D 0)^[i] x‖) k
  rw [sum_range_succ] at he
  rw [eq_sub_iff_add_eq]
  exact he.symm

structure Gauge (k : ℕ) (L P a : ℝ) : Prop where
  pos : 0 < k
  Lip : 1 ≤ L
  beta : 1 ≤ P
  nonneg : 0 ≤ a
  lt : a < 1
  lower : ∀ x, ‖x‖ ≤ C.gauge D k x
  upper : ∀ x, C.gauge D k x ≤ L * ‖x‖
  perturbed : ∀ x ∈ tangent d, ∀ β z,
    C.gauge D k (C.f D β x + z) ≤ a * C.gauge D k x + P * (|β| + ‖z‖)

variable {C D}

theorem Singular.gauge (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p) :
    ∃ k L P a, C.Gauge D k L P a := by
  obtain ⟨k,hk,hh⟩ := h.half hS hu
  obtain ⟨L,hL,hl⟩ := C.gauge_bound D k
  obtain ⟨P,hP,hp⟩ := C.f_bound D
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hb (x) : C.gauge D k x ≤ L * ‖x‖ := by
    simpa only [gauge_zero,sub_zero] using (le_abs_self _).trans (hl x 0)
  have ha : 0 ≤ 1-1/(2*L) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  refine ⟨k,L,L*P,1-1/(2*L),hk,hL,one_le_mul_of_one_le_of_one_le hL hP,
    ha,sub_lt_self _ (by positivity),C.gauge_ge D hk,hb,?_⟩
  intro x hx β z
  have hd := (le_abs_self _).trans (hl (C.f D β x + z) (C.f D 0 x))
  have h1 := hp β 0 x x
  rw [sub_self,norm_zero,zero_add,sub_zero] at h1
  have he : ‖C.f D β x + z - C.f D 0 x‖ ≤ P * (|β| + ‖z‖) := by
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (by nlinarith [norm_nonneg z])
  have hi : 1 / (2*L) * C.gauge D k x ≤ ‖x‖ / 2 := by
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    nlinarith [hb x]
  rw [gauge_step] at hd
  linarith [hh x hx,mul_le_mul_of_nonneg_left he hL'.le]

end Cut
end Whittle
