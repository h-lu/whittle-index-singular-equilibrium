/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RecursiveNoise

/-! # Identification of path laws from the innovations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Trajectory
variable {d : ℕ} {μ ν : Measure (V d)} {g : V d → V d} {ρ σ : Measure (Chain d)}

def Innovations (g : V d → V d) (μ ν : Measure (V d)) (ρ : Measure (Chain d)) : Prop :=
  IsProbabilityMeasure ρ ∧ ρ.map (fun ω => ω 0) = μ ∧ ∀ n,
    ρ.map (fun ω => (stateHistory n ω,ω (n+1) - g (ω n))) = (ρ.map (stateHistory n)).prod ν

theorem exists_innovations (hg : Measurable g) (μ ν : Measure (V d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : ∃ ρ, Innovations g μ ν ρ := by
  refine ⟨(source μ ν).map (recur g),inferInstance,?_,recur_law μ ν hg⟩
  rw [Measure.map_map (measurable_pi_apply 0) (measurable_recur hg)]
  exact law_zero μ (fun _ => Kernel.const _ ν)

def append (g : V d → V d) (n : ℕ) (a : (Fin (n+1) → V d) × V d) :
    Fin (n+2) → V d := Fin.snoc (α := fun _ => V d) a.1 (g (a.1 (Fin.last n)) + a.2)

theorem measurable_append (hg : Measurable g) (n : ℕ) : Measurable (append g n) := by
  apply Measurable.of_eval
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [append,Fin.snoc_last]
    fun_prop
  | cast i =>
    simp only [append,Fin.snoc_castSucc]
    exact (measurable_pi_apply _).comp measurable_fst

theorem innovation_meas (hg : Measurable g) (n : ℕ) :
    Measurable (fun ω : Chain d => ω (n+1) - g (ω n)) :=
  (measurable_pi_apply _).sub (hg.comp (measurable_pi_apply _))

theorem Innovations.next (h : Innovations g μ ν ρ) (hg : Measurable g) (n : ℕ) :
    ρ.map (stateHistory (n+1)) = ((ρ.map (stateHistory n)).prod ν).map (append g n) := by
  rw [← h.2.2 n,Measure.map_map (measurable_append hg n)
    ((measurable_history n).prodMk (innovation_meas hg n))]
  apply congrArg (fun f => ρ.map f)
  funext ω i
  induction i using Fin.lastCases with
  | last =>
    simp only [Function.comp_apply,append,Fin.snoc_last,stateHistory,Fin.val_last,
      add_sub_cancel]
  | cast i => rw [Function.comp_apply,append,Fin.snoc_castSucc]; rfl

theorem Innovations.unique (h : Innovations g μ ν ρ) (h' : Innovations g μ ν σ)
    (hg : Measurable g) : ρ = σ := by
  have ht (n : ℕ) : ρ.map (stateHistory n) = σ.map (stateHistory n) := by
    induction n with
    | zero =>
      have he (P : Measure (Chain d)) : P.map (stateHistory 0) =
          (P.map (fun ω => ω 0)).map (fun x => fun _ : Fin 1 => x) := by
        rw [Measure.map_map (show Measurable (fun x : V d => fun _ : Fin 1 => x) by fun_prop) (measurable_pi_apply 0)]
        apply congrArg (fun r => P.map r)
        funext ω i
        rw [show i = 0 from Fin.ext (by simp)]
        rfl
      rw [he,he σ,h.2.1,h'.2.1]
    | succ n ih => rw [h.next hg,h'.next hg,ih]
  have := h.1
  apply Trajectory.unique
  intro n
  let f := fun (u : Fin (n+1) → V d) (i : ↥(Finset.Iic n)) =>
    u ⟨i.val,Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have he := congrArg (fun P => Measure.map f P) (ht n)
  rw [Measure.map_map hf (measurable_history n),Measure.map_map hf (measurable_history n)] at he
  exact he

theorem Innovations.marginal [SFinite ν] (h : Innovations g μ ν ρ) (hg : Measurable g) (n : ℕ) :
    ρ.map (fun ω => ω (n+1)) =
      ((ρ.map (fun ω => ω n)).prod ν).map (fun a => g a.1 + a.2) := by
  have ht : ρ.map (fun ω => (ω n,ω (n+1) - g (ω n))) = (ρ.map (fun ω => ω n)).prod ν :=
    independent_prefix (measurable_history n) (innovation_meas hg n) (h.2.2 n)
      (measurable_pi_apply (Fin.last n))
  have hm : Measurable (fun a : V d × V d => g a.1 + a.2) :=
    (hg.comp measurable_fst).add measurable_snd
  rw [← ht,Measure.map_map hm ((measurable_pi_apply n).prodMk (innovation_meas hg n))]
  simp only [Function.comp_def,add_sub_cancel]

end Trajectory
end Whittle
