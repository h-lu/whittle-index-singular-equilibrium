/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SelectorFlow

/-! # First moments for controlled laws started on the projected equilibrium -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β M r : ℝ} {σ : Selector d}
    {μ : Measure (V d)} {W : V d → ℝ}

namespace Cut.StableControl
variable (S : C.StableControl D ν β (C.JOpt D ν β) (C.v D ν β) W M r)
include S

theorem advance_integral (h : C.Singular D) (hD : D.Stochastic)
    (hσ : C.Selects D ν β σ) [IsProbabilityMeasure μ] (ht : carriedBy (tangent d) μ)
    (hi : Integrable (tangentExt W) μ) :
    let Q := (μ.prod (C.noise D)).map (C.advance D σ)
    Integrable (tangentExt W) Q ∧
    ∫ x, tangentExt W x ∂Q ≤ r * (∫ x, tangentExt W x ∂μ) + M*(1+C.firstNoise D) := by
  have hm := C.advance_meas D hσ.1
  have hc := S.extended.cont
  dsimp only
  rw [integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]
  have hh : ∀ᵐ z ∂μ.prod (C.noise D), 0 ≤ tangentExt W (C.advance D σ z) ∧
      tangentExt W (C.advance D σ z) ≤ r * tangentExt W z.1 + M*(1+‖z.2‖) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ht,
      Measure.quasiMeasurePreserving_snd.ae (h.centered hD).2.1] with z hx hz
    have hy : C.advance D σ z ∈ tangent d := (tangent d).add_mem (C.drift_mem hD hx _) hz
    rw [tangentExt_eq hx,tangentExt_eq hy]
    exact ⟨(S.positive hy).le,S.arrival hD hx (hσ.2 _ hx) hz⟩
  have h1 := (hi.comp_fst (C.noise D)).const_mul r
  have h2 := (((integrable_const (1:ℝ)).add (C.noise_int D)).comp_snd μ).const_mul M
  have hj := (h1.add h2).mono_nonneg (hc.measurable.comp hm).aestronglyMeasurable
    (hh.mono fun _ hz => hz.1) (hh.mono fun _ hz => hz.2)
  refine ⟨hj,(integral_mono_ae hj (h1.add h2) (hh.mono fun _ hz => hz.2)).trans ?_⟩
  rw [integral_add' h1 h2,integral_const_mul,integral_const_mul,
    integral_fun_fst,integral_fun_snd,integral_add' (integrable_const _) (C.noise_int D)]
  simp [firstNoise]

theorem pair_integral (hσ : C.Selects D ν β σ) (ht : carriedBy (tangent d) μ)
    (hi : Integrable (tangentExt W) μ) :
    Integrable (fun z => ‖z‖) (graphLaw σ μ) ∧
      ∫ z, ‖z‖ ∂graphLaw σ μ ≤ (1+M)*M * ∫ x, tangentExt W x ∂μ := by
  have hm := measurable_id.prodMk hσ.1
  rw [graphLaw,integrable_map_measure continuous_norm.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable continuous_norm.aestronglyMeasurable,← integral_const_mul]
  have hb : ∀ᵐ x ∂μ, ‖(id x,σ x)‖ ≤ (1+M)*M*tangentExt W x := by
    filter_upwards [ht] with x hx
    have hu := hσ.2 x hx
    have hh := (S.step x hx _ hu.1 0 le_rfl (by rw [(mem_minimizers.mp hu).2,add_zero])).2
    rw [add_zero] at hh
    have hM := S.pos
    rw [Prod.norm_def,id_eq,tangentExt_eq hx]
    have he := (div_le_iff₀ hM).mp (S.lower _ hx)
    have ha := (norm_le_l1 _).trans hh
    have hd := mul_le_mul_of_nonneg_left he hM.le
    have hp := S.positive hx
    apply max_le <;> nlinarith only [he,ha,hd,mul_nonneg hM.le hp.le,
      mul_nonneg hM.le (mul_nonneg hM.le hp.le)]
  have hj := hi.const_mul ((1+M)*M)
  have hk := hj.mono_nonneg hm.norm.aestronglyMeasurable
    (ae_of_all _ fun _ => norm_nonneg _) hb
  exact ⟨hk, integral_mono_ae hk hj hb⟩

end Cut.StableControl

theorem Support.BranchData.trace_bound (H : BranchData C D ν .optimum)
    (hσ : C.LinearSelects D ν β σ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      Integrable (fun z => ‖z‖) (graphLaw σ (C.traceLaw D ν β σ n)) ∧
      ∫ z, ‖z‖ ∂graphLaw σ (C.traceLaw D ν β σ n) ≤ B := by
  obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
  obtain ⟨W,M,r,S⟩ := (T.optimal H.2.1 H.1 H.2.2.2 β).stable H.1 H.2.2.2
  obtain ⟨_,_,hc,_,ht⟩ := H.tails (show 0 < |β|+1 by positivity)
  have hi := ((ht β (le_add_of_nonneg_right zero_le_one)).first hc).1
  let P := C.traceLaw D ν β σ
  let f := tangentExt W
  let A := max |∫ x, f x ∂P 0| (M*(1+C.firstNoise D)/(1-r))
  have ha : 0 ≤ A := (abs_nonneg _).trans (le_max_left _ _)
  have hb : M*(1+C.firstNoise D) ≤ A*(1-r) :=
    (div_le_iff₀ (sub_pos.mpr S.lt)).mp (le_max_right _ _)
  have hu (n) : Integrable f (P n) ∧ ∫ x, f x ∂P n ≤ A := by
    induction n with
    | zero =>
      have : IsProbabilityMeasure (P 0) := (H.trace_info hσ 0).1
      exact ⟨S.extended.comp_int measurable_id hi,(le_abs_self _).trans (le_max_left _ _)⟩
    | succ n ih =>
      obtain ⟨hp,hh,_⟩ := H.trace_info hσ n
      obtain ⟨hj,he⟩ := S.advance_integral H.2.1 H.1.1 hσ.1 hh ih.1
      refine ⟨hj,he.trans ?_⟩
      change r * (∫ x, f x ∂P n) + _ ≤ A
      linarith only [hb,mul_le_mul_of_nonneg_left ih.2 S.rate.le]
  have hm := S.pos
  refine ⟨(1+M)*M*A,by positivity,fun n => ?_⟩
  obtain ⟨hj,he⟩ := S.pair_integral hσ.1 (H.trace_info hσ n).2.1 (hu n).1
  exact ⟨hj,he.trans (mul_le_mul_of_nonneg_left (hu n).2 (by positivity))⟩

end Whittle
