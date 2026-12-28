/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.UpperSlope

/-! # Directions of sublinear growth are invisible to every future quota -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K J M r : ℝ}
    {g W : V d → ℝ} {x u : V d}

theorem StableControl.drift_bound (S : C.StableControl D ν β J g W M r)
    (hD : D.Stochastic) (hx : x ∈ tangent d) (hu : u ∈ C.actions β x)
    (he : C.bell D ν 1 g x u = J + g x) :
    ‖C.drift D x u‖ ≤ (M*M)*(2+‖x‖) := by
  have hM := S.pos
  have hd := C.drift_mem hD hx u
  have hp := (S.step x hx u hu 0 le_rfl (by rw [he,add_zero])).1
  have h₁ := (div_le_iff₀ hM).mp (S.lower _ hd)
  have h₂ : W (C.drift D x u) ≤ M*(1+‖x‖)+M := by
    have h₃ : 0 ≤ W x := le_trans (by positivity) (S.lower _ hx)
    linarith only [hp,S.upper _ hx,mul_le_of_le_one_left h₃ S.lt.le]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hM.le]

namespace Candidate
variable (H : C.Candidate D ν β K J g) (hS : D.Standard) (hs : C.Strict D ν)
include H hS hs

theorem slope_step (hx : x ∈ tangent d) (hf : UpperSlopeZero (fun n => g ((n:ℝ) • x))) :
    dot C.H x = 0 ∧ UpperSlopeZero (fun n => g ((n:ℝ) • C.A D x)) := by
  let X := fun n : ℕ => (n:ℝ) • x
  have hX (n) : X n ∈ tangent d := (tangent d).smul_mem _ hx
  choose u hu he using fun n => H.normal.equation.attained (hX n)
  let Y := fun n => C.drift D (X n) (u n)
  have hY (n) : Y n ∈ tangent d := C.drift_mem hS.1 (hX n) _
  obtain ⟨W,M,r,S⟩ := H.stable hS hs
  have hM := S.pos
  have hn : UpperSlopeZero (fun n => -g (Y n)) := by
    refine H.negative_slope hY (show 0 < M*M*(2+‖x‖) by positivity) (fun n => ?_)
    refine (S.drift_bound hS.1 (hX n) (hu n) (he n)).trans ?_
    unfold X
    rw [norm_smul,Real.norm_eq_abs,Nat.abs_cast,mul_assoc (M*M)]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg x,Nat.cast_nonneg (α := ℝ) n])
      (by positivity)
  let E := J + K * ∫ z, ‖z‖ ∂C.noise D
  have hb (n) : dot (C.cost D ν) (u n) + g (Y n) ≤ E + g (X n) := by
    have ht : dot (C.cost D ν) (u n) + C.smooth D g (Y n) = J + g (X n) := by
      simpa only [bell,one_mul] using he n
    have hp := (abs_le.mp (H.normal.lip.smooth_error C D (Y n))).1
    unfold E
    linarith only [ht,hp]
  obtain ⟨a,ha,hc⟩ := hs.coercive
  have hc' : UpperSlopeZero (fun n => a*‖u n‖) := by
    apply (((UpperSlopeZero.const E).add hf).add hn).mono
    intro n
    refine ((hc _ _ _ (hu n)).1.trans (hc _ _ _ (hu n)).2).trans ?_
    exact (le_sub_iff_add_le.mpr (hb n)).trans_eq (sub_eq_add_neg _ _)
  have hu' : UpperSlopeZero (fun n => ‖u n‖) :=
    (hc'.scale (inv_pos.mpr ha).le).mono (fun n => (inv_mul_cancel_left₀ ha.ne' _).symm.le)
  constructor
  · apply UpperSlopeZero.abs_slope
    apply ((UpperSlopeZero.const |β|).add (hu'.scale (norm_nonneg C.s))).mono
    intro n
    have hz := (hu n).2
    unfold X at hz
    rw [dot_smul] at hz
    rw [show (n:ℝ)*dot C.H x = β-dot C.s (u n) by linarith only [hz]]
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_dot _ _))
  obtain ⟨P,hP,hp⟩ := linear_bound (C.B D)
  apply (((UpperSlopeZero.const E).add hf).add ((hu'.scale hP).scale H.normal.lip.pos)).mono
  intro n
  have hv := (le_abs_self _).trans (H.normal.lip.bound ((n:ℝ) • C.A D x) (Y n))
  have ht : ‖(n:ℝ) • C.A D x - Y n‖ = ‖C.B D (u n)‖ := by
    unfold Y X
    rw [drift,map_smul,sub_add_cancel_left,norm_neg]
  rw [ht] at hv
  change g _ ≤ E + g (X n) + _
  linarith only [hv,hb n,hs.cost_nonneg (hu n),mul_le_mul_of_nonneg_left
    (hp (u n)) H.normal.lip.pos]

theorem slope_invisible (hx : x ∈ tangent d)
    (hf : UpperSlopeZero (fun n => g ((n:ℝ) • x))) : x ∈ C.invisible D := by
  have ht (k : ℕ) : UpperSlopeZero (fun n => g ((n:ℝ) • (C.A D ^ k) x)) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact (H.slope_step hS hs (C.pow_mem hS.1 hx k) ih).2
  exact (C.mem_invisible D x).mpr ⟨hx,fun k => (H.slope_step hS hs
    (C.pow_mem hS.1 hx k) (ht k)).1⟩

end Candidate
end Cut
end Whittle
