/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.DrawDecision

/-! # Existence of the trajectory under randomized decisions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Trajectory
namespace Decision
variable {d n : ℕ} {C : Cut d} {D : Arm d} {β : ℝ} {x : V d} {ρ : ControlLaw d}
    {κ : Feedback d}

def tape (n : ℕ) (a : Block (V d × V d) n) : Tape d (n+1) :=
  fun i => a ⟨i.val,Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩

theorem tape_measurable (n : ℕ) : Measurable (tape (d := d) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

def next (C : Cut d) (D : Arm d) (κ : Feedback d) : Step (V d × V d) :=
  fun n => draw (tape_measurable n) (shift_measurable C D n) (C.noise D) (κ (n+1))

instance next_markov (C : Cut d) (D : Arm d) (κ : Feedback d) [∀ n, IsMarkovKernel (κ n)]
    (n : ℕ) : IsMarkovKernel (next C D κ n) := by unfold next; infer_instance

theorem joint_next (C : Cut d) (D : Arm d) (κ : Feedback d) [∀ n, IsMarkovKernel (κ n)]
    (μ : Measure (V d × V d)) [IsProbabilityMeasure μ] (n : ℕ) :
    let ρ := law μ (next C D κ)
    ρ.map (joint (n+1)) =
      ((ρ.map (pastThrough n)).prod (C.noise D)).map (advance C D n) ⊗ₘ κ (n+1) := by
  let ρ := law μ (next C D κ)
  have he := draw_joint (tape_measurable n) (shift_measurable C D n)
    (ρ.map (first n)) (C.noise D) (κ (n+1))
  have ht : Measurable (fun a : Block (V d × V d) n × (V d × V d) =>
    ((tape n a.1,a.2.1),a.2.2)) :=
    (((tape_measurable n).comp measurable_fst).prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have hs : ρ.map (fun ω => (first n ω,ω (n+1))) =
      ρ.map (first n) ⊗ₘ draw (tape_measurable n) (shift_measurable C D n) (C.noise D) (κ (n+1)) :=
    law_step μ (next C D κ) n
  rw [← hs,Measure.map_map ht ((first_measurable n).prodMk (measurable_pi_apply _)),
    Measure.map_map (tape_measurable n) (first_measurable n)] at he
  exact he

theorem joint_zero (C : Cut d) (D : Arm d) (κ : Feedback d) [∀ n, IsMarkovKernel (κ n)]
    (x : V d) :
    let μ := (κ 0 (empty x)).map (Prod.mk x)
    (law μ (next C D κ)).map (joint 0) = Measure.dirac (empty x) ⊗ₘ κ 0 := by
  let F := fun a : V d × V d => (empty a.1,a.2)
  have hm : Measurable F := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have he : joint (d := d) 0 = F ∘ (fun ω => ω 0) := by
    funext ω
    exact Prod.ext (Prod.ext (funext fun i => Fin.elim0 i) rfl) rfl
  dsimp only
  rw [he,← Measure.map_map hm (measurable_pi_apply 0),law_zero,
    Measure.map_map hm (measurable_prodMk_left)]
  exact initial_joint Fin.elim0 x (κ 0)

theorem joint_fst (n : ℕ) (ρ : ControlLaw d) :
    (ρ.map (joint n)).fst = ρ.map (obs n) :=
  Measure.fst_map_prodMk (obs_measurable _) (measurable_pi_apply _).snd

theorem build (C : Cut d) (D : Arm d) (hκ : Allowed C β κ) (x : V d) :
    ∃ ρ : ControlLaw d, IsProbabilityMeasure ρ ∧ (∀ᵐ ω ∂ρ, (ω 0).1 = x) ∧
      Transitions C D ρ ∧ Decisions κ ρ := by
  have hM (n : ℕ) := (hκ n).1
  let μ := (κ 0 (empty x)).map (Prod.mk x)
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [show μ = (κ 0 (empty x)).map (Prod.mk x) from rfl,Measure.map_apply measurable_prodMk_left MeasurableSet.univ,Set.preimage_univ,measure_univ]
  let ρ := law μ (next C D κ)
  have ht : Transitions C D ρ := by
    intro n
    rw [← joint_fst,joint_next C D κ μ,Measure.fst_compProd]
  have hz : ∀ᵐ ω ∂ρ, (ω 0).1 = x := by
    apply ae_of_ae_map (μ := ρ) (measurable_pi_apply 0).aemeasurable (p := fun a : V d × V d => a.1 = x)
    rw [show ρ.map (fun ω => ω 0) = μ from law_zero _ _]
    unfold μ
    rw [ae_map_iff measurable_prodMk_left.aemeasurable (measurableSet_eq_fun measurable_fst measurable_const)]
    exact Eventually.of_forall fun _ => rfl
  refine ⟨ρ,inferInstance,hz,ht,?_⟩
  rintro (_|n)
  · rw [initial hz]
    exact joint_zero C D κ x
  · rw [ht]
    exact joint_next C D κ μ n

end Decision
end Whittle
