/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PathIdentification
public import Solutions.Proofs.Gramian
public import Solutions.Proofs.LocalHalving

/-! # Existence and uniqueness of the uncontrolled chain for every tangent initial law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Trajectory
variable {d : ℕ} {D : Arm d} {C : Cut d} {β : ℝ} {μ : Measure (V d)}

theorem Cut.w_cont (C : Cut d) : Continuous (fun z : ℝ × V d => C.w z.1 z.2) := by
  have hc := dot_continuous C.H
  unfold Cut.w
  fun_prop

theorem Cut.f_cont (C : Cut d) (D : Arm d) :
    Continuous (fun z : ℝ × V d => C.f D z.1 z.2) :=
  ((C.A D).continuous_of_finiteDimensional.comp continuous_snd).add
    ((C.B D).continuous_of_finiteDimensional.comp C.w_cont)

theorem Cut.continuous_f (C : Cut d) (D : Arm d) (β : ℝ) :
    Continuous (C.f D β) := by
  have ht := (C.f_cont D).comp (show Continuous (fun x : V d => (β,x)) from by fun_prop)
  simpa only [Function.comp_def] using ht

theorem Cut.step_cont (C : Cut d) (D : Arm d) (β : ℝ) :
    Continuous (fun z : V d × V d => C.f D β z.1 + z.2) :=
  ((C.continuous_f D β).comp continuous_fst).add continuous_snd

instance Support.evolveW_prob (C : Cut d) (D : Arm d) (β : ℝ) (μ : Measure (V d))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (evolveW C D β μ) := by
  unfold evolveW
  infer_instance

theorem carriedBy.map {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {f : Ω → V d} {K : Submodule ℝ (V d)} (hf : Measurable f) :
    carriedBy K (ρ.map f) ↔ ∀ᵐ x ∂ρ, f x ∈ K :=
  ae_map_iff hf.aemeasurable K.isClosed_of_finiteDimensional.measurableSet

theorem Cut.Singular.evolve_mem (h : C.Singular D) (hD : D.Stochastic)
    (hμ : carriedBy (tangent d) μ) (β : ℝ) : carriedBy (tangent d) (evolveW C D β μ) := by
  rw [evolveW,carriedBy.map (C.step_cont D β).measurable]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
    Measure.quasiMeasurePreserving_snd.ae (h.centered hD).2.1] with z hx hy
  exact (tangent d).add_mem (C.f_mem hD β hx) hy

theorem Cut.Singular.iterate_mem (h : C.Singular D) (hD : D.Stochastic)
    (hμ : carriedBy (tangent d) μ) (β : ℝ) (n : ℕ) :
    carriedBy (tangent d) ((evolveW C D β)^[n] μ) := by
  induction n with
  | zero => exact hμ
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.evolve_mem hD ih β

theorem innovations_marginals {ρ : Measure (Chain d)}
    (H : Innovations (C.f D β) μ (C.noise D) ρ) (n : ℕ) :
    ρ.map (fun ω => ω n) = (evolveW C D β)^[n] μ := by
  induction n with
  | zero => exact H.2.1
  | succ n ih =>
    rw [H.marginal (C.continuous_f D β).measurable,ih,Function.iterate_succ_apply']
    rfl

theorem Support.WProcess.innovations {ρ : Measure (Chain d)} (h : WProcess C D β μ ρ) :
    Innovations (C.f D β) μ (C.noise D) ρ := ⟨h.1,h.2.1,fun n => (h.2.2 n).2⟩

theorem Proofs.gaussianPath : GaussianPathGoal := by
  intro d D C hS h β μ hp hμ
  have hg := (C.continuous_f D β).measurable
  constructor
  · obtain ⟨ρ,H⟩ := exists_innovations hg μ (C.noise D)
    refine ⟨ρ,⟨H.1,H.2.1,fun n => ⟨?_,H.2.2 n⟩⟩,fun σ H' => H'.innovations.unique H hg⟩
    apply (carriedBy.map (show Measurable (fun ω : Chain d => ω n) from measurable_pi_apply n)).mp
    rw [innovations_marginals H]
    exact h.iterate_mem hS.1 hμ β n
  · intro ρ H
    have he := innovations_marginals H.innovations
    refine ⟨he,fun hI n => (he n).trans (Function.iterate_fixed
      (show evolveW C D β μ = μ from hI.2.2) n),
      fun ht => ⟨hp,hμ,(he 1).symm.trans (ht 1)⟩⟩

end Whittle
