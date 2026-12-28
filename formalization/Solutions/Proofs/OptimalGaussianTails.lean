/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.BalancedDrift

/-! # Uniform square-exponential tails of all optimal Gaussian state marginals -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_pos exp_le_exp)
variable {d : ℕ} {C : Cut d} {D : Arm d} {β ν r M R c : ℝ} {W : V d → ℝ}
    {μ : Measure (V d × V d)}

theorem gaussian_exp_step (C : Cut d) (D : Arm d) (hM : 0 < M)
    (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ (c : ℝ) (φ : V d → ℝ), 0 < c ∧ Integrable φ (C.noise D) ∧
      (∀ z, 0 ≤ φ z) ∧ ∀ x y : ℝ, ∀ z : V d, 0 ≤ y →
        y ≤ r*x + M*(1+‖z‖) → exp (c*y^2) ≤ r*exp (c*x^2) + (1-r)*φ z := by
  obtain ⟨b,hb,hi⟩ := IsGaussian.exists_integrable_exp_sq (C.noise D)
  let B := M / (1-r)
  have hB := div_pos hM (sub_pos.mpr hr')
  let c := b / (2 * B^2)
  have hc : 0 < c := by unfold c B; positivity
  have hcb : c * (2 * B^2) = b := div_mul_cancel₀ _ (by unfold B; positivity)
  refine ⟨c,fun z => exp b * exp (b*‖z‖^2),hc,hi.const_mul _,fun _ => by positivity,?_⟩
  intro x y z hy he
  have hs : M*(1+‖z‖) = (1-r)*(B*(1+‖z‖)) := by
    rw [← mul_assoc,show (1-r)*B = M from mul_div_cancel₀ _ (sub_pos.mpr hr').ne']
  rw [hs] at he
  refine (exp_square_mix hr hr'.le hc.le hy he).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hr'.le)) _)
  dsimp only
  rw [← Real.exp_add]
  apply exp_le_exp.mpr
  calc
    _ ≤ c * B^2 * (2*(1+‖z‖^2)) := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1-‖z‖)]) (by positivity)
    _ = _ := by rw [← hcb]; ring

namespace Cut

theorem StableControl.positive (S : C.StableControl D ν β (C.JOpt D ν β) (C.v D ν β) W M r)
    {x : V d} (hx : x ∈ tangent d) : 0 < W x :=
  lt_of_lt_of_le (div_pos (by positivity) S.pos) (S.lower x hx)

theorem StableControl.stationary (S : C.StableControl D ν β (C.JOpt D ν β) (C.v D ν β) W M r)
    (h : C.Singular D) (hD : D.Stochastic) (hμ : μ ∈ C.occupations D ν β) (hc : 0 < c)
    {φ : V d → ℝ} (hi : Integrable φ (C.noise D)) (hp : ∀ z, 0 ≤ φ z)
    (he : ∀ x y : ℝ, ∀ z : V d, 0 ≤ y →
      y ≤ r*x + M*(1+‖z‖) → exp (c*y^2) ≤ r*exp (c*x^2) + (1-r)*φ z) :
    SquareTail μ.fst (c/M^2) (1+∫ z, φ z ∂C.noise D) := by
  obtain ⟨H,ha⟩ := occupations_iff.mp hμ
  have := H.1
  let F := fun x => exp (c*(tangentExt W x)^2)
  have hf : Continuous F := (continuous_const.mul (S.extended.cont.pow 2)).rexp
  have hd : ∀ᵐ z ∂μ.prod (C.noise D), F (C.successor D z) ≤ r*F z.1.1 + (1-r)*φ z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (H.2.2.1.and ha),
      Measure.quasiMeasurePreserving_snd.ae (h.centered hD).2.1] with z hw hz
    have hx := hw.1.1
    have hy : C.successor D z ∈ tangent d :=
      (tangent d).add_mem (C.drift_mem hD hx _) hz
    unfold F
    rw [tangentExt_eq hx,tangentExt_eq hy]
    exact he _ _ _ (S.positive hy).le (S.arrival hD hx hw.2 hz)
  obtain ⟨hF,hb⟩ := H.drift hf (fun _ => (exp_pos _).le) hi hp S.lt hd
  refine square_major hF (hb.trans (le_add_of_nonneg_left zero_le_one)) ?_
  have ht : carriedBy (tangent d) μ.fst :=
    (ae_map_iff measurable_fst.aemeasurable (tangent d).isClosed_of_finiteDimensional.measurableSet).mpr
      (H.2.2.1.mono fun _ hz => hz.1)
  filter_upwards [ht] with x hx
  unfold F sqWeight
  rw [tangentExt_eq hx,exp_le_exp,div_mul_eq_mul_div, mul_div_assoc,← div_pow]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have hM := S.pos
  exact pow_le_pow_left₀ (by positivity)
    ((div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hM.le).trans (S.lower x hx)) _

theorem Singular.occupation_tails (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hR : 0 < R) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ β, |β| ≤ R → ∀ μ ∈ C.occupations D ν β, SquareTail μ.fst c M := by
  obtain ⟨T⟩ := h.trackingData hS ν
  obtain ⟨_,_,M,r,_,hM,hr,hr',hd⟩ := T.drift h hS hs hR
  obtain ⟨c,φ,hc,hi,hp,he⟩ := gaussian_exp_step C D hM hr.le hr'
  exact ⟨c/M^2,_,by positivity,add_pos_of_pos_of_nonneg one_pos (integral_nonneg hp),
    fun _ hb _ hμ => (hd _ hb).stationary h hS.1 hμ hc hi hp he⟩

end Cut
end Whittle
