/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ReturnPotential

/-! # Summability of tracking errors and robustness to a persistent quota shift -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {x : V d} {G : V d → ℝ} {L : ℝ}

theorem w_shift (C : Cut d) (β : ℝ) : ‖C.w β 0‖ ≤ 2 * |β| := by
  simpa using C.w_bound β 0 0 0

theorem shift_drift (C : Cut d) (D : Arm d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ, ‖C.B D (C.w δ 0)‖ ≤ A*|δ| := by
  obtain ⟨P,hP,hp⟩ := linear_bound (C.B D)
  refine ⟨P*2,by positivity,fun δ => ?_⟩
  rw [mul_assoc]
  exact (hp _).trans (mul_le_mul_of_nonneg_left (C.w_shift _) hP)

theorem Track.perturb (H : C.Track D G L) (h : C.Singular D) (hD : D.Stochastic) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ tangent d, ∀ δ : ℝ, ∀ n : ℕ,
      ‖(fun y => C.returnDrift D y + C.B D (C.w δ 0))^[n] x‖ ≤ M*(‖x‖+|δ|) := by
  obtain ⟨r,hr,hr',he⟩ := H.shrink
  obtain ⟨A,hA,ha⟩ := C.shift_drift D
  have hL := H.pos
  have hr'' := sub_pos.mpr hr'
  let P := L*A/(1-r)
  have hp : 0 ≤ P := by unfold P; positivity
  refine ⟨L+P,by positivity,?_⟩
  intro x hx δ n
  let a := C.B D (C.w δ 0)
  let f := fun y => C.returnDrift D y + a
  have ht (n : ℕ) : f^[n] x ∈ tangent d ∧ G (f^[n] x) ≤ L*‖x‖+P*|δ| := by
    induction n with
    | zero => exact ⟨hx,(H.upper _).trans (le_add_of_nonneg_right (by positivity))⟩
    | succ n ih =>
      let y := f^[n] x
      rw [Function.iterate_succ_apply']
      refine ⟨(tangent d).add_mem (h.return_mem hD ih.1) (C.B_mem hD _),?_⟩
      have hl := (le_abs_self _).trans (H.lip (C.returnDrift D y+a) (C.returnDrift D y))
      rw [add_sub_cancel_left] at hl
      have hy : G (C.returnDrift D y) ≤ r*(L*‖x‖+P*|δ|) :=
        (he _ ih.1).trans (mul_le_mul_of_nonneg_left ih.2 hr)
      have hb : P*(1-r) = L*A := div_mul_cancel₀ _ hr''.ne'
      change G (C.returnDrift D y+a) ≤ _
      have hd : ‖a‖ ≤ A*|δ| := ha _
      linarith only [hl,hy,mul_le_mul_of_nonneg_left hd hL.le,
        congrArg (· * |δ|) hb,mul_nonneg hr''.le (mul_nonneg hL.le (norm_nonneg x))]
  exact (H.lower _ (ht n).1).trans ((ht n).2.trans (by
    nlinarith [mul_nonneg hp (norm_nonneg x),mul_nonneg hL.le (abs_nonneg δ)]))

theorem Singular.return_half (h : C.Singular D) (hS : D.Standard) :
    ∃ k : ℕ, 0 < k ∧ ∀ x ∈ tangent d, ‖(C.returnDrift D)^[k] x‖ ≤ ‖x‖ / 2 := by
  obtain ⟨G,L,H⟩ := h.potential hS
  obtain ⟨r,hr,hr',he⟩ := H.decay h hS.1
  have hL := H.pos
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < (1/2)/L by positivity) hr'
  rw [lt_div_iff₀ hL] at hk
  have hk' : 0 < k := Nat.pos_of_ne_zero fun ha => by
    rw [ha,pow_zero,one_mul] at hk
    linarith [H.one]
  refine ⟨k,hk',fun x hx => (he x hx _).trans ?_⟩
  linarith [mul_le_mul_of_nonneg_right hk.le (norm_nonneg x)]

theorem Singular.return_block (h : C.Singular D) (hS : D.Standard) :
    ∃ k : ℕ, C.ReturnBlock D k := by
  obtain ⟨k,hk,hb⟩ := h.return_half hS
  exact ⟨k,hk,k,hk,dvd_refl _,by simpa [natReal] using hb⟩

end Cut

theorem Proofs.tracking : TrackingGoal := by
  intro d D C hS h
  obtain ⟨K,hK,hk⟩ := h.return_lip hS
  obtain ⟨G,L,H⟩ := h.potential hS
  obtain ⟨r,hr,hr',he⟩ := H.decay h hS.1
  obtain ⟨M,hM,hm⟩ := H.perturb h hS.1
  let A := (1-r)⁻¹*L
  have hL := H.pos
  have ha : 0 ≤ A := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hr'.le)) hL.le
  refine ⟨⟨⟨K,hK.le⟩,(lipschitzWith_iff_norm_sub_le.mpr hk).lipschitzOnWith⟩,
    h.return_block hS,L+A+M,by positivity,?_⟩
  intro x hx
  have hs := (summable_geometric_of_lt_one hr hr').mul_right (L*‖x‖)
  have ht := Summable.of_nonneg_of_le (fun i => norm_nonneg _) (he x hx) hs
  refine ⟨h.return_allowed hS hx,h.return_eq x,fun _ hu => C.return_homogeneous D hu x,
    (H.changes _ hx).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),ht,
    (ht.tsum_le_tsum (he x hx) hs).trans ?_,?_,fun _ δ _ _ _ hu => h.track hS hx δ hu⟩
  · rw [tsum_mul_right,tsum_geometric_of_lt_one hr hr',← mul_assoc]
    exact mul_le_mul_of_nonneg_right (show A ≤ _ by linarith) (norm_nonneg _)
  · intro δ n
    exact (hm _ hx δ n).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Whittle
