/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.MeanEnergy
public import Solutions.Proofs.OptimalFiber

/-! # Quadratic control of the full equality system by the Bellman residual -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos exp_le_exp)
open Support
variable {d : ℕ}

theorem max_square_bound {a b T : ℝ} (ha : a^2 ≤ T) (hb : b^2 ≤ T) :
    max a b ^ 2 ≤ T := by rcases le_total a b with h|h <;> simp [h,ha,hb]

theorem radius_exp {r B : ℝ} (hB : 1 ≤ B) : r ≤ exp (B*r^2) := by
  have hh := le_mul_of_one_le_left (sq_nonneg r) hB
  linarith only [sq_nonneg (r-1/2),hh,Real.add_one_le_exp (B*r^2)]

namespace Cut
variable {C : Cut d} {D : Arm d} {ν β K r R : ℝ} {x u w : V d}

theorem Candidate.cost_energy (H : C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β))
    (h : C.Singular D) (hD : D.Stochastic) (hx : x ∈ tangent d)
    (hu : u ∈ C.actions β x) (hw : w ∈ C.minimizers D ν β x) (hru : ‖u‖ ≤ r) (hrw : ‖w‖ ≤ r) :
    dot (C.cost D ν) (u-w) ^ 2 ≤ 4 * ‖C.cost D ν‖ * r * C.residual D ν β x u +
      K^2 * ‖C.actionMean D x u - C.actionMean D x w‖^2 := by
  let a := dot (C.cost D ν) (u-w)
  let b := C.smooth D (C.v D ν β) (C.actionMean D x u) -
    C.smooth D (C.v D ν β) (C.actionMean D x w)
  have he : C.residual D ν β x u = a+b := by
    have hw' : C.residual D ν β x w = 0 := hw.2
    have ht (v) := H.normal.factor.smooth h hD (C.drift_mem hD hx v)
      (C.proj_tangent D _) (C.proj_proj D (C.drift D x v)).symm
    unfold a b actionMean
    rw [residual,objective,dot_sub,← ht,← ht]
    rw [residual,objective] at hw'
    linarith only [hw']
  have hb : b^2 ≤ K^2 * ‖C.actionMean D x u - C.actionMean D x w‖^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((H.normal.lip.smooth C D).bound _ _) 2
  have ha : a ≤ ‖C.cost D ν‖ * (r+r) := (le_abs_self a).trans ((abs_dot _ _).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hru hrw)) (norm_nonneg _)))
  have hp := mul_le_mul_of_nonneg_right ha (H.residual_nonneg hx hu)
  rw [he] at hp ⊢
  change a^2 ≤ _
  linarith only [hb,hp,sq_nonneg (a+b)]

theorem Singular.matrix_energy (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    (hr : C.Rank D) (hR : 0 < R) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ β, |β| ≤ R → ∀ x ∈ tangent d, ∀ u ∈ C.actions β x,
      ∀ w ∈ C.minimizers D ν β x, ∀ r, ‖x‖ ≤ r → ‖u‖ ≤ r → ‖w‖ ≤ r →
        ‖C.optimalMatrix D ν (u-w)‖^2 ≤ A*exp (B*r^2) * C.residual D ν β x u := by
  obtain ⟨T⟩ := h.trackingData hS ν
  obtain ⟨A,B,hA,hB,hg⟩ := h.mean_energy hS hs hr hR
  let P := 4 * ‖C.cost D ν‖ + (1+T.K^2)*A
  have hp : 0 < P := by unfold P; positivity
  refine ⟨P,B+1,hp,by positivity,?_⟩
  intro β hβ x hx u hu w hw r hrx hru hrw
  have H := T.optimal h hS hs β
  have hn := H.residual_nonneg hx hu
  have hm := (hg β hβ x hx u hu w hw r hrx hru hrw).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (sq_nonneg r))) hA.le) hn)
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (radius_exp (r := r) (le_add_of_nonneg_left hB.le))
      (show 0 ≤ 4 * ‖C.cost D ν‖ by positivity)) hn
  change ‖(dot C.s (u-w),C.proj D (C.B D (u-w)),dot (C.cost D ν) (u-w))‖^2 ≤ _
  rw [Prod.norm_def,Prod.norm_def,dot_sub C.s,hu.2,hw.1.2,sub_self,norm_zero,
      ← actionMean_sub, Real.norm_eq_abs]
  refine max_square_bound (by norm_num; positivity) (max_square_bound ?_ ?_)
  · refine hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
      (exp_pos _).le) hn)
    unfold P
    linarith only [norm_nonneg (C.cost D ν),mul_nonneg (sq_nonneg T.K) hA.le]
  rw [sq_abs]
  unfold P
  linarith only [H.cost_energy h hS.1 hx hu hw hru hrw,ht,
    mul_le_mul_of_nonneg_left hm (sq_nonneg T.K),hm,
    sq_nonneg ‖C.actionMean D x u - C.actionMean D x w‖]

end Cut
end Whittle
