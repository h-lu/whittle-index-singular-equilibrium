/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Trajectories
public import Whittle.Support.Stationary

/-! # Independent innovations on the trajectory space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support

theorem independent_prefix {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {ν : Measure Y} [SFinite ν]
    {u : Ω → X} {v : Ω → Y} (hu : Measurable u) (hv : Measurable v)
    (h : P.map (fun ω => (u ω,v ω)) = (P.map u).prod ν)
    {f : X → Z} (hf : Measurable f) :
    P.map (fun ω => (f (u ω),v ω)) = (P.map (f ∘ u)).prod ν := by
  have he := Measure.map_prod_map (P.map u) ν hf measurable_id
  rw [Measure.map_id,Measure.map_map hf hu,← h,Measure.map_map
    (hf.prodMap measurable_id) (hu.prodMk hv)] at he
  exact he.symm

namespace Trajectory
variable {d : ℕ} {g : V d → V d}

def recur (g : V d → V d) (ω : Chain d) : Chain d
  | 0 => ω 0
  | n+1 => g (recur g ω n) + ω (n+1)

theorem measurable_recur (hg : Measurable g) : Measurable (recur g) := by
  apply Measurable.of_eval
  intro n
  induction n with
  | zero => exact measurable_pi_apply _
  | succ n ih => exact (hg.comp ih).add (measurable_pi_apply _)

theorem measurable_history (n : ℕ) : Measurable (stateHistory (d := d) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

def pad (n : ℕ) (x : Block (V d) n) : Chain d :=
  fun i => if h : i ≤ n then x ⟨i,Finset.mem_Iic.mpr h⟩ else 0

theorem measurable_pad (n : ℕ) : Measurable (pad (d := d) n) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i ≤ n
  · simp only [pad,dite_eq_left hi]
    exact measurable_pi_apply _
  · simp only [pad,dite_eq_right hi]
    exact measurable_const

theorem history_recur (n : ℕ) (ω : Chain d) :
    stateHistory n (recur g (pad n (first n ω))) = stateHistory n (recur g ω) := by
  have he (i : ℕ) (hi : i ≤ n) : recur g (pad n (first n ω)) i = recur g ω i := by
    induction i with
    | zero => simp only [recur,pad,dite_eq_left hi]; rfl
    | succ i ih =>
      simp only [recur,pad,dite_eq_left hi]
      exact congrArg (fun a => g a + ω (i+1)) (ih (Nat.le_of_succ_le hi))
  exact funext fun i => he _ (Nat.le_of_lt_succ i.isLt)

variable (μ ν : Measure (V d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

abbrev source := law μ (fun _ => Kernel.const _ ν)

theorem recur_law (hg : Measurable g) (n : ℕ) :
    let P := (source μ ν).map (recur g)
    P.map (fun ω => (stateHistory n ω,ω (n+1) - g (ω n))) = (P.map (stateHistory n)).prod ν := by
  have h := law_step μ (fun _ => Kernel.const _ ν) n
  rw [Measure.compProd_const] at h
  let f := stateHistory n ∘ recur g ∘ pad n
  have hf : Measurable f :=
    (measurable_history n).comp ((measurable_recur hg).comp (measurable_pad n))
  have he : f ∘ first n = stateHistory n ∘ recur g := funext (history_recur n)
  have ha := independent_prefix (first_measurable n) (measurable_pi_apply _) h hf
  rw [he] at ha
  dsimp only
  have hm : Measurable (fun ω : Chain d => (stateHistory n ω,ω (n+1) - g (ω n))) :=
    (measurable_history (d := d) n).prodMk
    ((measurable_pi_apply (n+1)).sub (hg.comp (measurable_pi_apply n)))
  rw [Measure.map_map hm (measurable_recur hg),
    Measure.map_map (measurable_history n) (measurable_recur hg)]
  refine Eq.trans ?_ ha
  apply congrArg (fun r => (source μ ν).map r)
  funext ω
  rw [Function.comp_apply,show f (first n ω) = stateHistory n (recur g ω) from congrFun he ω]
  simp only [recur,add_sub_cancel_left]

end Trajectory
end Whittle
