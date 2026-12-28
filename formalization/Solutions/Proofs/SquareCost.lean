/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Sampling

/-! # Mean-square estimates and realized couplings -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}
    {E : Type*} [NormedAddCommGroup E] {X Y : Ω → E} {A B : ℝ}

def SqBound (μ : Measure Ω) (X : Ω → E) (A : ℝ) :=
  Integrable (fun x => ‖X x‖^2) μ ∧ (∫ x, ‖X x‖^2 ∂μ) ≤ A

namespace SqBound

theorem nonneg (hx : SqBound μ X A) : 0 ≤ A :=
  (integral_nonneg fun _ => sq_nonneg _).trans hx.2

theorem mono (hx : SqBound μ X A) (hab : A ≤ B) : SqBound μ X B :=
  ⟨hx.1,hx.2.trans hab⟩

theorem real {R : Ω → ℝ} (hi : Integrable (fun x => (R x)^2) μ)
    (hb : (∫ x, (R x)^2 ∂μ) ≤ A) : SqBound μ R A := by
  simpa only [SqBound,Real.norm_eq_abs,sq_abs] using And.intro hi hb

theorem dominate {g : Ω → ℝ} (hm : AEStronglyMeasurable X μ) (hi : Integrable g μ)
    (hb : ∀ᵐ x ∂μ, ‖X x‖^2 ≤ g x) (ha : (∫ x, g x ∂μ) ≤ A) : SqBound μ X A := by
  have ht := hi.mono_nonneg (hm.norm.pow 2) (ae_of_all _ fun _ => sq_nonneg _) hb
  exact ⟨ht,(integral_mono_ae ht hi hb).trans ha⟩

theorem add (hx : SqBound μ X A) (hy : SqBound μ Y B)
    (hm : AEStronglyMeasurable (fun x => X x + Y x) μ) :
    SqBound μ (fun x => X x + Y x) (2*(A+B)) := by
  have hi : Integrable (fun x => ‖X x‖^2 + ‖Y x‖^2) μ := hx.1.add hy.1
  apply dominate hm (hi.const_mul 2)
  · filter_upwards with x
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (X x) (Y x)) 2).trans
      (by nlinarith [sq_nonneg (‖X x‖ - ‖Y x‖)])
  · rw [integral_const_mul,integral_add hx.1 hy.1]
    exact mul_le_mul_of_nonneg_left (add_le_add hx.2 hy.2) (by norm_num)

theorem fiber [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {W : Ω × Ξ → E}
    (hm : AEStronglyMeasurable W (μ.prod ν)) (hf : ∀ x, SqBound ν (fun y => W (x,y)) A) :
    SqBound (μ.prod ν) W A := by
  let f := fun z => ‖W z‖^2
  have he (x : Ω) (y : Ξ) : ‖f (x,y)‖ = f (x,y) :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (sq_nonneg _))
  have hs : AEStronglyMeasurable f (μ.prod ν) := hm.norm.pow 2
  have hi : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff hs).mpr
    refine ⟨ae_of_all _ fun x => (hf x).1,?_⟩
    simp_rw [he]
    exact (integrable_const A).mono_nonneg hs.integral_prod_right'
      (ae_of_all _ fun x => integral_nonneg fun y => sq_nonneg _) (ae_of_all _ fun x => (hf x).2)
  refine ⟨hi,?_⟩
  change (∫ z, f z ∂μ.prod ν) ≤ A
  rw [integral_prod _ hi]
  simpa using integral_mono hi.integral_prod_left (integrable_const A)
    (show (fun x => ∫ y, f (x,y) ∂ν) ≤ (fun _ => A) from fun x => (hf x).2)

theorem outer [SFinite μ] [SFinite ν] [NormedSpace ℝ E] {R : Ω → ℝ} {G : Ξ → E}
    (hr : SqBound μ R A) (hg : SqBound ν G B) :
    SqBound (μ.prod ν) (fun z => R z.1 • G z.2) (A*B) := by
  simp only [SqBound,norm_smul,mul_pow]
  refine ⟨hr.1.mul_prod hg.1,?_⟩
  rw [integral_prod_mul (fun x => ‖R x‖^2) (fun y => ‖G y‖^2)]
  exact mul_le_mul hr.2 hg.2 (integral_nonneg fun _ => sq_nonneg _) hr.nonneg

variable {d : ℕ}

theorem rms {f g : Ω → V d} [IsProbabilityMeasure μ] (hf : Measurable f) (hg : Measurable g)
    (h : SqBound μ (fun x => f x - g x) A) (hb : 0 ≤ B) (hu : A ≤ B^2) :
    RMS (μ.map f) (μ.map g) B := by
  let W := fun x => (f x,g x)
  have hw := hf.prodMk hg
  let D := fun z : V d × V d => ‖z.1-z.2‖^2
  have hd : Measurable D := by unfold D; fun_prop
  refine ⟨hb,μ.map W,⟨⟨by rw [Measure.map_apply hw MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩,?_,?_⟩,
    (integrable_map_measure hd.aestronglyMeasurable hw.aemeasurable).mpr h.1,?_⟩
  · rw [Measure.fst,Measure.map_map measurable_fst hw]; rfl
  · rw [Measure.snd,Measure.map_map measurable_snd hw]; rfl
  · change (∫ z, D z ∂μ.map W) ≤ B^2
    rw [integral_map hw.aemeasurable hd.aestronglyMeasurable]
    exact h.2.trans hu

end SqBound
end Whittle
