/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Gauge

/-! # Uniform exponential Lyapunov inequality for bounded quota shifts -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos exp_le_exp)
variable {d : ℕ}

theorem exp_square_mix {a c x y z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hc : 0 ≤ c)
    (hy : 0 ≤ y) (he : y ≤ a*x + (1-a)*z) :
    exp (c*y^2) ≤ a * exp (c*x^2) + (1-a) * exp (c*z^2) := by
  have hd : (a*x + (1-a)*z)^2 ≤ a*x^2 + (1-a)*z^2 := by
    have h := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) (sq_nonneg (x-z))
    linarith
  have ht := (pow_le_pow_left₀ hy he 2).trans hd
  have hm := convexOn_exp.2 (Set.mem_univ (c*x^2)) (Set.mem_univ (c*z^2))
    ha (sub_nonneg.mpr ha') (by ring)
  simp only [smul_eq_mul] at hm
  exact (exp_le_exp.mpr (show c*y^2 ≤ a * (c*x^2) + (1-a)*(c*z^2)
    from (mul_le_mul_of_nonneg_left ht hc).trans_eq (by ring))).trans hm

namespace Cut
variable {C : Cut d} {D : Arm d} {k : ℕ} {L P a : ℝ}

theorem Gauge.exponential (g : C.Gauge D k L P a) (R : ℝ) :
    ∃ (c : ℝ) (φ : V d → ℝ), 0 < c ∧ Integrable φ (C.noise D) ∧
      ∀ x ∈ tangent d, ∀ β : ℝ, |β| ≤ R → ∀ z,
        exp (c * C.gauge D k (C.f D β x + z)^2) ≤
          a * exp (c * C.gauge D k x ^ 2) + (1-a) * φ z := by
  obtain ⟨b,hb,hi⟩ := IsGaussian.exists_integrable_exp_sq (C.noise D)
  have ha := g.nonneg
  have ha' := g.lt
  have hP := zero_lt_one.trans_le g.beta
  let B := P / (1-a)
  have hB : 0 < B := div_pos hP (by linarith)
  let c := b / (2 * B^2)
  have hc : 0 < c := by unfold c; positivity
  have hcb : c * (2 * B^2) = b := div_mul_cancel₀ _ (by positivity)
  refine ⟨c,fun z => exp (b*R^2) * exp (b*‖z‖^2),hc,hi.const_mul _,?_⟩
  intro x hx β hβ z
  have ht := (g.perturbed x hx β z).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left hβ _) hP.le) _)
  have he : P * (R+‖z‖) = (1-a) * (B*(R+‖z‖)) := by
    rw [← mul_assoc,show (1-a)*B = P from mul_div_cancel₀ _ (by linarith)]
  rw [he] at ht
  refine (exp_square_mix ha ha'.le hc.le ((norm_nonneg _).trans (g.lower _)) ht).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ha'.le)) _)
  dsimp only
  rw [← Real.exp_add]
  apply exp_le_exp.mpr
  calc
    _ ≤ c * B^2 * (2 * (R^2 + ‖z‖^2)) := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (R-‖z‖)]) (by positivity)
    _ = _ := by rw [← hcb]; ring

end Cut

theorem evolve_drift {C : Cut d} {D : Arm d} {μ : Measure (V d)} [IsProbabilityMeasure μ]
    (ht : carriedBy (tangent d) μ) {f φ : V d → ℝ} (hf : Continuous f)
    (hn : ∀ y, 0 ≤ f y) (hi : Integrable f μ) (hj : Integrable φ (C.noise D))
    {a β : ℝ} (hd : ∀ x ∈ tangent d, ∀ z, f (C.f D β x + z) ≤ a*f x + (1-a)*φ z) :
    Integrable f (Support.evolveW C D β μ) ∧
      (∫ y, f y ∂Support.evolveW C D β μ) ≤ a*(∫ x, f x ∂μ) + (1-a)*(∫ z, φ z ∂C.noise D) := by
  let T := fun q : V d × V d => C.f D β q.1 + q.2
  have hm : Measurable T := (C.step_cont D β).measurable
  have he : (f ∘ T) ≤ᵐ[μ.prod (C.noise D)] (fun q => a*f q.1 + (1-a)*φ q.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht] with q hq
    exact hd q.1 hq q.2
  have hu := (hi.const_mul a).comp_fst (C.noise D)
  have hv := (hj.const_mul (1-a)).comp_snd μ
  have hw := (hu.add hv).mono_nonneg (hf.measurable.comp hm).aestronglyMeasurable
    (ae_of_all _ fun _ => hn _) he
  unfold Support.evolveW
  rw [integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  refine ⟨hw,(integral_mono_ae hw (hu.add hv) he).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hu hv,integral_prod _ hu,integral_prod _ hv]
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul]

end Whittle
