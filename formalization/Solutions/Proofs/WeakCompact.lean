/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianMoments
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Solutions.Proofs.Tail

/-! # Probability subsequences under a uniform first-moment bound -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

def WeakL (P : ℕ → Measure E) (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ i, IsProbabilityMeasure (P i)) ∧
    ∀ g : E → ℝ, Continuous g → (∃ L : ℝ, ∀ x, |g x| ≤ L) →
      Tendsto (fun n => ∫ x, g x ∂P n) atTop (𝓝 (∫ x, g x ∂μ))

omit [BorelSpace E] in
theorem norm_mass {μ : Measure E} [IsFiniteMeasure μ] {M R : ℝ}
    (hi : Integrable (fun x => ‖x‖) μ) (hm : ∫ x, ‖x‖ ∂μ ≤ M) :
    R * μ.real (Metric.closedBall 0 R)ᶜ ≤ M := by
  by_cases hr : 0 ≤ R
  · have hs : (Metric.closedBall (0:E) R)ᶜ ⊆ {x | R ≤ ‖x‖} := by
      intro x hx
      exact le_of_lt (lt_of_not_ge fun ht => hx (mem_closedBall_zero_iff.mpr ht))
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hs) hr).trans
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ norm_nonneg) hi R).trans hm)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hr) measureReal_nonneg).trans
      ((integral_nonneg norm_nonneg).trans hm)

omit [BorelSpace E] in
theorem tight_first [ProperSpace E] {S : Set (Measure E)} {M : ℝ}
    (hh : ∀ μ ∈ S, IsFiniteMeasure μ ∧ Integrable (fun x => ‖x‖) μ ∧ ∫ x, ‖x‖ ∂μ ≤ M) :
    IsTightMeasureSet S := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases ht : ε = ⊤
  · exact ⟨∅,isCompact_empty,fun _ _ => ht.symm ▸ le_top⟩
  have hp := ENNReal.toReal_pos hε.ne' ht
  obtain ⟨R,hR⟩ := exists_gt (max 0 (M/ε.toReal))
  obtain ⟨hr,hm⟩ := max_lt_iff.mp hR
  refine ⟨Metric.closedBall (0:E) R,isCompact_closedBall _ _,?_⟩
  intro μ hμ
  obtain ⟨hf,hi,hb⟩ := hh μ hμ
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ht]
  exact le_of_mul_le_mul_left ((norm_mass hi hb).trans ((div_lt_iff₀ hp).mp hm).le) hr

theorem tight_subseq [ProperSpace E] [SecondCountableTopology E] {P : ℕ → Measure E}
    (hp : ∀ n, IsProbabilityMeasure (P n)) (ht : IsTightMeasureSet (Set.range P)) :
    ∃ (φ : ℕ → ℕ) (μ : Measure E), StrictMono φ ∧ WeakL (P ∘ φ) μ := by
  let Q : ℕ → ProbabilityMeasure E := fun n => ⟨P n,hp n⟩
  have hc : IsCompact (closure (Set.range Q)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert ht using 1
    ext μ
    constructor
    · rintro ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨Q n,⟨n,rfl⟩,rfl⟩
  obtain ⟨μ,_,φ,hφ,hlim⟩ := hc.tendsto_subseq (x := Q)
    (fun n => subset_closure (Set.mem_range_self _))
  refine ⟨φ,μ,hφ,inferInstance,fun n => hp _,?_⟩
  rintro g hg ⟨L,hL⟩
  let f := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ (L + L) (fun x y => by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add (hL x) (hL y)))
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f

variable {d : ℕ} {c M : ℝ} {P : ℕ → Measure (V d)} {μ : Measure (V d)}

theorem Support.SquareTail.first (h : SquareTail μ c M) (hc : 0 < c) :
    Integrable (fun x => ‖x‖) μ ∧ ∫ x, ‖x‖ ∂μ ≤ (1+1/c) * M := by
  have hh := h.1.const_mul (1+1/c)
  have he : (fun x : V d => ‖x‖) ≤ᵐ[μ] (fun x => (1+1/c) * sqWeight c x) :=
    ae_of_all _ fun x => Concentration.scalar_first hc ‖x‖
  have hi := hh.mono_nonneg continuous_norm.aestronglyMeasurable (ae_of_all _ norm_nonneg) he
  refine ⟨hi,(integral_mono_ae hi hh he).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 (by positivity)

theorem square_subseq (hp : ∀ n, IsProbabilityMeasure (P n))
    (hc : 0 < c) (ht : ∀ i, SquareTail (P i) c M) :
    ∃ (φ : ℕ → ℕ) (μ : Measure (V d)), StrictMono φ ∧ WeakL (P ∘ φ) μ := by
  refine tight_subseq hp (tight_first (M := (1+1/c) * M) ?_)
  rintro _ ⟨n,rfl⟩
  have := hp n
  exact ⟨inferInstance,(ht n).first hc⟩

end Whittle
