/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Solutions.Proofs.OptimalPrice
public import Solutions.Proofs.InnovationRate
public import Solutions.Proofs.ConditionalNoise
public import Whittle.Support.Rounding

/-! # Lipschitz comparison and conditional Jensen for the switched trials -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {μ ν : Measure (V d)} {g : V d → ℝ}
    {K ε : ℝ} {x : V d} {b : Budget} {m l : Counts d}

theorem SqBound.firstMoment {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → E} (hx : SqBound P X (ε^2))
    (hm : AEStronglyMeasurable X P) (he : 0 ≤ ε) :
    Integrable (fun a => ‖X a‖) P ∧ ∫ a, ‖X a‖ ∂P ≤ ε := by
  have h₁ : SqBound P (fun _ => (1:ℝ)) (1^2) := by simp [SqBound]
  have h₂ : SqBound P (fun a => ‖X a‖) (ε^2) := by simpa only [SqBound,norm_norm] using hx
  simpa only [one_mul] using h₁.pair h₂ aestronglyMeasurable_const hm.norm zero_le_one he

theorem ValueLip.rms (hg : ValueLip g K) (h : RMS μ ν ε)
    (hi : Integrable (fun z => g (x+z)) μ) (hj : Integrable (fun z => g (x+z)) ν) :
    |(∫ z, g (x+z) ∂μ) - ∫ z, g (x+z) ∂ν| ≤ K*ε := by
  obtain ⟨he,ρ,⟨hp,hμ,hν⟩,hc,ht⟩ := h
  have hd : SqBound ρ (fun z => z.1-z.2) (ε^2) := ⟨hc,ht⟩
  obtain ⟨hl,hu⟩ := hd.firstMoment (by fun_prop) he
  change ρ.map Prod.fst = μ at hμ
  change ρ.map Prod.snd = ν at hν
  subst μ ν
  have h₀ : Integrable (fun z => g (x+z.1)) ρ := hi.comp_measurable measurable_fst
  have h₁ : Integrable (fun z => g (x+z.2)) ρ := hj.comp_measurable measurable_snd
  rw [integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hj.aestronglyMeasurable,
    ← integral_sub h₀ h₁,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (h₀.sub h₁).norm
    (hl.const_mul K) ?_).trans ?_)
  · intro z
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    simpa only [add_sub_add_left_eq_sub] using hg.bound (x+z.1) (x+z.2)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hu hg.pos

namespace Trial

theorem part_centered (C : Cut d) (hD : D.Stochastic) (b : Budget) (m l : Counts d) (k : Bool) :
    centeredCov (partLaw C D b m l k)
      (Draw.dispersion (row D : Slot m l → V d) (weight C b.t k)) := by
  rw [part_law]
  exact Draw.weighted_cov (simple hD) _

theorem separate (h : C.Singular D) (hD : D.Stochastic) (hf : Feasible b m l)
    (g : V d → ℝ) (x : V d) :
    (∫ z, g (x+z) ∂xiLaw C D b m l) =
      ∫ y, ∫ z, g (x+y+z) ∂partLaw C D b m l true ∂partLaw C D b m l false := by
  have := (part_centered C hD b m l false).1
  have := (part_centered C hD b m l true).1
  have hi : Integrable (fun p => g (x+p.1+p.2))
      ((partLaw C D b m l false).prod (partLaw C D b m l true)) := by
    rw [← independent C hD]
    exact atoms.integrable _ _ _
  rw [← integral_prod _ hi,← independent C hD,xiLaw,integral_draw hD,integral_draw hD]
  simp only [xi_packed h hf,← combine C D b,add_assoc]

theorem keep (h : C.Singular D) (hD : D.Stochastic) (hf : Feasible b m l)
    (hc : Continuous g) (hg : ConvexOn ℝ (tangent d : Set (V d)) g) (hx : x ∈ tangent d) :
    (∫ z, g (x+z) ∂partLaw C D b m l false) ≤ ∫ z, g (x+z) ∂xiLaw C D b m l := by
  have h₀ := part_centered C hD b m l false
  have h₁ := part_centered C hD b m l true
  have := h₁.1
  rw [separate h hD hf]
  apply integral_mono_ae (atoms.integrable _ _ _) (atoms.integrable _ _ _)
  filter_upwards [h₀.2.1] with y hy
  have he : ∀ᵐ z ∂partLaw C D b m l true, x+y+z ∈ tangent d :=
    h₁.2.1.mono fun _ hz => (tangent d).add_mem ((tangent d).add_mem hx hy) hz
  have hl := hg.map_integral_le (f := fun z => x+y+z) hc.continuousOn
    (tangent d).isClosed_of_finiteDimensional he (atoms.integrable _ _ _) (atoms.integrable _ _ _)
  have hi : Integrable (fun z => z) (partLaw C D b m l true) := atoms.integrable _ _ _
  rwa [integral_add (integrable_const _) hi,h₁.2.2.2.1,
    integral_const,probReal_univ,one_smul,add_zero] at hl

end Trial
end Whittle
