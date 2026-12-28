/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LawAverages

/-! # Continuity of the Gaussian transition and invariance of Cesàro limit points -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {β L : ℝ} {μ : Measure (V d)}
  {g : V d → ℝ}

theorem Cut.evolve_integral [IsFiniteMeasure μ] (hg : Integrable g (evolveW C D β μ)) :
    Integrable (C.Q D β g) μ ∧
      ∫ y, g y ∂evolveW C D β μ = ∫ x, C.Q D β g x ∂μ := by
  have hm := (C.step_cont D β).measurable
  have hi := hg.comp_measurable hm
  refine ⟨hi.integral_prod_left,?_⟩
  rw [evolveW,integral_map hm.aemeasurable hg.aestronglyMeasurable]
  exact integral_prod _ hi

theorem Cut.Q_cont (C : Cut d) (D : Arm d) (hg : Continuous g) (hb : ∀ x, |g x| ≤ L) :
    Continuous (fun z : ℝ × V d => C.Q D z.1 g z.2) := by
  refine continuous_of_dominated (bound := fun _ => L) (μ := C.noise D)
    (F := fun q : ℝ × V d => fun x => g (C.f D q.1 q.2 + x)) ?_ ?_ (integrable_const _) ?_
  · intro q
    exact (hg.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · intro q
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _
  · exact ae_of_all _ fun x => hg.comp ((C.f_cont D).add continuous_const)

theorem Cut.Q_bdd (C : Cut d) (D : Arm d) (β : ℝ) (hb : ∀ x, |g x| ≤ L) (x : V d) :
    |C.Q D β g x| ≤ L := int_bound fun _ => hb _

theorem Cut.Q_continuous (C : Cut d) (D : Arm d) (β : ℝ) (hg : Continuous g)
    (hb : ∀ x, |g x| ≤ L) : Continuous (C.Q D β g) := by
  simpa only [Function.comp_def] using (C.Q_cont D hg hb).comp
    (show Continuous (fun x : V d => (β,x)) from by fun_prop)

theorem Cut.trans_balance (C : Cut d) (D : Arm d) (β : ℝ) (x : V d) (hg : Continuous g)
    (hb : ∀ y, |g y| ≤ L) :
    let P := fun i => C.trans D β i x
    Tendsto (fun n => (∫ y, C.Q D β g y ∂meanLaw P n) - ∫ y, g y ∂meanLaw P n) atTop (𝓝 0) := by
  intro P
  refine meanLaw_balance (P := P) (fun _ => bounded_int hg hb)
    (fun _ => bounded_int (C.Q_continuous D β hg hb) (C.Q_bdd D β hb)) ?_
    (fun _ => int_bound hb)
  intro n
  unfold P
  rw [trans_next]
  exact (Cut.evolve_integral (bounded_int hg hb)).2.symm

theorem Cut.Singular.mean_invariant (h : C.Singular D) (hD : D.Stochastic)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hw : WeakL (meanLaw (fun i => C.trans D β i 0) ∘ φ) μ) : C.WInvariant D β μ := by
  have := hw.1
  refine ⟨hw.1,hw.carried (fun _ => meanLaw_ae
    (fun i => h.trans_mem hD β i (Submodule.zero_mem _)) _),?_⟩
  change evolveW C D β μ = μ
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hb (x) : |f x| ≤ ‖f‖ := by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm _
  rw [(Cut.evolve_integral (C := C) (D := D) (β := β) (μ := μ)
    (bounded_int f.continuous hb)).2]
  apply sub_eq_zero.mp
  exact tendsto_nhds_unique ((hw.2.2 _ (C.Q_continuous D β f.continuous hb)
      ⟨_,C.Q_bdd D β hb⟩).sub (hw.2.2 _ f.continuous ⟨_,hb⟩))
    ((C.trans_balance D β 0 f.continuous hb).comp hφ.tendsto_atTop)

end Whittle
