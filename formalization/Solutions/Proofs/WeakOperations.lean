/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WeakClosed
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! # Products, continuous maps and uniqueness of limits for probability laws -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace WeakL
variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
  {P : ℕ → Measure E} {Q : ℕ → Measure F} {μ ν : Measure E} {ρ : Measure F}

theorem unique (h : WeakL P μ) (h' : WeakL P ν) : μ = ν := by
  have := h.1
  have := h'.1
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hb : ∃ L, ∀ x, |f x| ≤ L :=
    ⟨‖f‖,fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _⟩
  exact tendsto_nhds_unique (h.2.2 _ f.continuous hb) (h'.2.2 _ f.continuous hb)

def bundle (μ : Measure E) (hp : IsProbabilityMeasure μ) : ProbabilityMeasure E := ⟨μ,hp⟩

theorem tendsto (h : WeakL P μ) :
    Tendsto (fun n => bundle (P n) (h.2.1 n)) atTop
      (𝓝 (bundle μ h.1)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  exact h.2.2 _ f.continuous ⟨‖f‖,fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _⟩

theorem of_tendsto {p : ℕ → ProbabilityMeasure E} {q : ProbabilityMeasure E}
    (h : Tendsto p atTop (𝓝 q)) : WeakL (fun i => (p i).toMeasure) q.toMeasure := by
  refine ⟨inferInstance,fun i => inferInstance,?_⟩
  rintro g hg ⟨L,hL⟩
  let f := BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ (L + L) (fun x y => by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add (hL x) (hL y)))
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f

theorem prod [SecondCountableTopology E] [SecondCountableTopology F]
    (h : WeakL P μ) (h' : WeakL Q ρ) : WeakL (fun i => (P i).prod (Q i)) (μ.prod ρ) := by
  have ht := h.tendsto.prodMk_nhds h'.tendsto
  exact of_tendsto (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp ht)

theorem dirac {u : ℕ → E} {x : E} (h : Tendsto u atTop (𝓝 x)) :
    WeakL (fun n => Measure.dirac (u n)) (Measure.dirac x) := by
  refine ⟨inferInstance,fun n => inferInstance,?_⟩
  intro f hf _
  simp only [integral_dirac]
  exact (hf.tendsto x).comp h

omit [BorelSpace E] in
theorem const (μ : Measure E) [IsProbabilityMeasure μ] : WeakL (fun _ => μ) μ :=
  ⟨inferInstance,fun _ => inferInstance,fun _ _ _ => tendsto_const_nhds⟩

theorem map (h : WeakL P μ) {f : E → F} (hf : Continuous f) :
    WeakL (fun n => (P n).map f) (μ.map f) := by
  have := h.1
  have hp := h.2.1
  refine ⟨inferInstance,fun n => inferInstance,?_⟩
  rintro g hg ⟨L,hb⟩
  simp_rw [integral_map hf.aemeasurable hg.aestronglyMeasurable]
  exact h.2.2 _ (hg.comp hf) ⟨L,fun x => hb _⟩

theorem parameter [SecondCountableTopology E] [SecondCountableTopology F]
    (h : WeakL P μ) {u : ℕ → F} {x : F} (hu : Tendsto u atTop (𝓝 x)) :
    WeakL (fun i => (P i).map (Prod.mk (u i))) (μ.map (Prod.mk x)) := by
  have ht := (dirac hu).prod h
  have := h.1
  have hp := h.2.1
  simpa only [Measure.dirac_prod] using ht

omit [BorelSpace E] in
theorem sub (h : WeakL P μ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    WeakL (P ∘ φ) μ :=
  ⟨h.1,fun _ => h.2.1 _,fun g hg hb => (h.2.2 g hg hb).comp hφ⟩

omit [BorelSpace E] in
theorem of_subseq (hp : ∀ i, IsProbabilityMeasure (P i)) (hμ : IsProbabilityMeasure μ)
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∃ ψ : ℕ → ℕ, WeakL (P ∘ φ ∘ ψ) μ) :
    WeakL P μ := by
  refine ⟨hμ,hp,?_⟩
  intro g hg hb
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ψ,hψ⟩ := h φ hφ
  exact ⟨ψ,hψ.2.2 _ hg hb⟩

end WeakL
end Whittle
