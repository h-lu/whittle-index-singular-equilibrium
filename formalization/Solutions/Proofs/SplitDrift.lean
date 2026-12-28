/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TailSplit

/-! # One-step transport of the optimized decomposition by the true drawing kernel -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration TailSplit
open Real (exp exp_pos)
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}
    {ν β M r c : ℝ} {L : V d → ℝ} {x u : V d}

theorem Support.BranchData.residual_nn (H : BranchData C D ν .optimum)
    (hx : x ∈ tangent d) (hu : u ∈ C.actions β x) :
    0 ≤ C.residual D ν β x u := by
  obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
  exact (T.optimal H.2.1 H.1 H.2.2.2 β).residual_nonneg hx hu

namespace Cut.StableControl

theorem action_step (S : C.StableControl D ν β (C.JOpt D ν β) (C.v D ν β) L M r)
    (hx : x ∈ tangent d) (hu : u ∈ C.actions β x) (he : 0 ≤ C.residual D ν β x u) :
    L (C.drift D x u) ≤ r*L x + M + C.residual D ν β x u ∧
    size x u ≤ ((1+M)*M)*L x + M*C.residual D ν β x u := by
  obtain ⟨ha,hb⟩ := S.step x hx u hu _ he (by rw [bell_one,residual,add_sub_cancel])
  refine ⟨ha,?_⟩
  have ht := (div_le_iff₀ S.pos).mp (S.lower _ hx)
  rw [size]
  linarith only [(norm_le_l1 _).trans hb,ht,mul_le_mul_of_nonneg_left ht S.pos.le]

theorem split_step (S : C.StableControl D ν (b.beta C.q) (C.JOpt D ν (b.beta C.q))
      (C.v D ν (b.beta C.q)) L M r)
    (H : BranchData C D ν .optimum) (hf : Feasible b m l)
    (hn : ∀ t x y z e : ℝ, 0 < t → 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ e →
      y ≤ r*x + M*(1+z) + e →
      value c t y ≤ r*value c t x + (1-r)*exp (Concentration.rate d)*exp (Concentration.rate d*z^2) + e/t) :
    countNext D b (fun m => value c b.t (L (C.X b m))) (m,l) ≤
      r*value c b.t (L (C.X b m)) + (1-r)*exp (Concentration.rate d)*bound d +
      C.scaledResidual D ν b (m,l) / b.t := by
  let x := C.X b m
  let u := C.U b m l
  let a := C.scaledResidual D ν b (m,l)
  have hx := H.2.1.X_mem hf.1
  have hu := H.2.1.U_mem hf
  have ha : 0 ≤ a := H.residual_nn hx hu
  have ht := (S.action_step hx hu ha).1
  let μ := xiLaw C D b m l
  have hZ := Trial.xi_centered H.2.1 H.1.1 hf
  have hi (f : V d → ℝ) : Integrable f μ := atoms.integrable _ _ _
  have he : (∫ z, value c b.t (L (C.drift D x u + z)) ∂μ) ≤
      ∫ z, r*value c b.t (L x) + (1-r)*exp (Concentration.rate d)*exp (Concentration.rate d*‖z‖^2) + a/b.t ∂μ := by
    apply integral_mono_ae (hi _) (hi _)
    filter_upwards [hZ.2.1] with z hz
    have hh := C.drift_mem H.1.1 hx u
    have hy := (tangent d).add_mem hh hz
    have hb := (le_abs_self _).trans (S.lip _ hy _ hh)
    rw [add_sub_cancel_left] at hb
    refine hn _ _ _ _ _ b.t_pos (S.positive hx).le (S.positive hy).le (norm_nonneg _) ha ?_
    unfold x u a scaledResidual
    dsimp only at *
    linarith only [ht,hb]
  rw [Trial.next_test C H.1.1 hf (fun x => value c b.t (L x))]
  have : IsProbabilityMeasure μ := hZ.1
  rw [integral_add (hi _) (hi _),integral_add (hi _) (hi _),integral_const_mul ((1-r)*exp (Concentration.rate d)),
    integral_const,integral_const,probReal_univ,one_smul,one_smul] at he
  exact he.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Trial.xi_exp H.2.1 H.1.1 hf) (mul_nonneg (sub_nonneg.mpr S.lt.le) (exp_pos _).le))) le_rfl)

end Cut.StableControl
end Whittle
