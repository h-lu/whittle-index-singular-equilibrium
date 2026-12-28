/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Average
public import Solutions.Proofs.GaussianPath
public import Solutions.Proofs.ThresholdRule
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Disintegration into feedback kernels and completion on null histories -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support

theorem Proofs.extension : ExtensionGoal := by
  intro d
  constructor
  · intro σ hσ
    let P : V d → tangent d := fun x =>
      ⟨(tangent d).starProjection x,Submodule.starProjection_apply_mem _ _⟩
    have hp : Measurable P := (tangent d).starProjection.continuous.measurable.subtype_mk
    refine ⟨σ ∘ P,hσ.comp hp,?_⟩
    intro x
    exact congrArg σ (Subtype.ext (Submodule.starProjection_eq_self_iff.mpr x.property))
  · exact fun _ hf => hf.comp measurable_subtype_coe

namespace Decision
variable {A B Ω : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]

theorem bind_kernel (P : Measure A) [SFinite P] (κ : Kernel A B) [IsMarkovKernel κ] :
    P.bind (fun x => (κ x).map (fun y => (x,y))) = P ⊗ₘ κ := by
  have he (x : A) : (κ x).map (fun y => (x,y)) = (Kernel.id ×ₖ κ) x := by
    rw [Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod]
  simp_rw [he]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,Measure.compProd_apply hs]
  apply lintegral_congr
  intro x
  rw [← he,Measure.map_apply (f := fun y => (x,y)) (by fun_prop) hs]

theorem kernel_of_joint [StandardBorelSpace B] [Nonempty B]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → A} {U : Ω → B}
    (hx : Measurable X) (hu : Measurable U)
    {p : A → B → Prop} (hp : MeasurableSet {z : A × B | p z.1 z.2})
    (he : ∀ᵐ ω ∂P, p (X ω) (U ω)) {g : A → B} (hg : Measurable g)
    (hg' : ∀ x, p x (g x)) :
    ∃ κ : Kernel A B, IsMarkovKernel κ ∧ (∀ x, ∀ᵐ u ∂κ x, p x u) ∧
      P.map (fun ω => (X ω,U ω)) = P.map X ⊗ₘ κ := by
  classical
  let ρ := P.map (fun ω => (X ω,U ω))
  have hr : ρ.fst = P.map X := Measure.fst_map_prodMk hx hu
  have ha : ∀ᵐ z ∂ρ, p z.1 z.2 := (ae_map_iff (hx.prodMk hu).aemeasurable hp).mpr he
  have hd := ρ.disintegrate ρ.condKernel
  rw [hr] at hd
  have hb := Measure.ae_ae_of_ae_compProd (p := fun z => p z.1 z.2)
    (show ∀ᵐ z ∂P.map X ⊗ₘ ρ.condKernel, p z.1 z.2 by rw [hd]; exact ha)
  obtain ⟨s,hs,hms,hs'⟩ := hb.exists_measurable_mem
  let κ := Kernel.piecewise hms ρ.condKernel (Kernel.deterministic g hg)
  refine ⟨κ,inferInstance,?_,hd.symm.trans (Measure.compProd_congr ?_)⟩
  · intro x
    rw [show κ x = _ from Kernel.piecewise_apply x]
    split
    · exact hs' x ‹_›
    · rw [Kernel.deterministic_apply]
      rw [ae_dirac_eq]
      exact hg' x
  · filter_upwards [hs] with x hx'
    rw [show κ x = _ from Kernel.piecewise_apply x,ite_eq_left hx']

variable {d n : ℕ} {C : Cut d} {D : Arm d} {β : ℝ} {x : V d} {ρ : ControlLaw d}

theorem obs_measurable (n : ℕ) : Measurable (obs (d := d) n) :=
  (Measurable.of_eval (fun _ => measurable_pi_apply _)).prodMk (measurable_pi_apply _).fst

theorem action_measurable {y u : A → V d} (hy : Measurable y) (hu : Measurable u) :
    MeasurableSet {a | u a ∈ C.actions β (y a)} := by
  change MeasurableSet {a | (∀ i, 0 ≤ u a i) ∧ dot C.s (u a) = β - dot C.H (y a)}
  rw [Set.ofPred_and,Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_) ?_
  · exact measurableSet_le measurable_const ((coord_continuous i).measurable.comp hu)
  · exact measurableSet_eq_fun ((dot_continuous _).measurable.comp hu)
      (measurable_const.sub ((dot_continuous _).measurable.comp hy))

theorem represent (h : C.Singular D) (H : C.Admissible D β x ρ) :
    ∃ κ, Allowed C β κ ∧ Uses κ ρ := by
  have := H.1
  have hw (n : ℕ) : Measurable (fun a : Observation d n => C.w β a.2) := by
    simpa only [Function.comp_def] using C.w_cont.measurable.comp
      (show Measurable (fun a : Observation d n => (β,a.2)) by fun_prop)
  have ht (n : ℕ) := kernel_of_joint (P := ρ) (obs_measurable n)
    (measurable_pi_apply n).snd (p := fun a u => u ∈ C.actions β a.2)
    (action_measurable measurable_fst.snd measurable_snd)
    ((H.2.2 n).1.mono (fun _ e => e.2))
    (g := fun a => C.w β a.2) (hw n)
    (fun _ => h.w_mem _ _)
  choose κ hκ hm he using ht
  refine ⟨κ,fun n => ⟨hκ n,fun a _ => hm n a⟩,?_⟩
  intro n
  have := hκ n
  rw [bind_kernel]
  exact he n

end Decision
end Whittle
