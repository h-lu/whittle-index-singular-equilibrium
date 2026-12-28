/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Trajectories
public import Solutions.Proofs.FiniteLaw

/-! # Newest-first histories, finite traces and determining events -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Trajectory
scoped instance listSpace {Y : Type*} : MeasurableSpace (List Y) := ⊤

scoped instance listDiscrete {Y : Type*} : MeasurableSingletonClass (List Y) :=
  ⟨fun _ => trivial⟩

variable {X : Type*} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]

def hist (n : ℕ) (ω : ℕ → X) : List X := (List.ofFn (fun i : Fin n => ω i.val)).reverse

def past (n : ℕ) (v : Block X n) : List X :=
  (List.ofFn (fun i : Fin n => v ⟨i.val, mem_Iic.mpr i.isLt.le⟩)).reverse

def full (n : ℕ) (v : Block X n) : List X :=
  (List.ofFn (fun i : Fin (n+1) => v ⟨i.val, mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩)).reverse

omit [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X] in
@[simp] theorem length_hist (n : ℕ) (ω : ℕ → X) : (hist n ω).length = n := by simp [hist]

omit [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X] in
theorem hist_succ (n : ℕ) (ω : ℕ → X) : hist (n+1) ω = ω n :: hist n ω := by
  rw [hist, List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  rfl

omit [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X] in
theorem full_injective (n : ℕ) : Function.Injective (full (X := X) n) := by
  intro u v he
  have h := List.ofFn_injective (List.reverse_injective he)
  funext i
  exact congrFun h (⟨i.val,Nat.lt_succ_of_le (mem_Iic.mp i.property)⟩ : Fin (n+1))

theorem measurable_hist (n : ℕ) : Measurable (hist (X := X) n) :=
  (measurable_of_countable (past n)).comp (first_measurable n)

theorem measurable_full (n : ℕ) : Measurable (full (X := X) n) :=
  measurable_of_countable _

theorem integral_if {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {P : Ω → Prop} [DecidablePred P] (h : MeasurableSet {ω | P ω}) (a : ℝ) :
    (∫ ω, if P ω then a else 0 ∂ρ) = ρ.real {ω | P ω} * a := by
  simpa [Set.indicator] using integral_indicator_const (μ := ρ) a h

theorem integral_if_one {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {P : Ω → Prop} [DecidablePred P] (h : MeasurableSet {ω | P ω}) :
    (∫ ω, if P ω then (1:ℝ) else 0 ∂ρ) = ρ.real {ω | P ω} := by
  rw [integral_if h, mul_one]

theorem hist_unique {ρ σ : Measure (ℕ → X)} [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (he : ∀ n (f : List X → ℝ), ∫ ω, f (hist n ω) ∂ρ = ∫ ω, f (hist n ω) ∂σ) : ρ = σ := by
  classical
  apply unique
  intro n
  apply Measure.ext_of_measureReal_singleton
  intro v
  rw [map_measureReal_apply (first_measurable n) (measurableSet_singleton _),
      map_measureReal_apply (first_measurable n) (measurableSet_singleton _)]
  have hm : MeasurableSet {ω : ℕ → X | hist (n+1) ω = full n v} :=
    measurableSet_eq_fun (measurable_hist _) measurable_const
  have h := he (n+1) (fun l => if l = full n v then 1 else 0)
  rw [integral_if_one hm, integral_if_one hm] at h
  have hs : first (X := X) n ⁻¹' {v} = {ω | hist (n+1) ω = full n v} := by
    ext ω
    exact (full_injective n).eq_iff.symm
  rwa [hs]

/-- Integrating a finite-valued observation specified by a finite carrier. -/
theorem finite_partition {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {ρ : Measure Ω} [IsFiniteMeasure ρ] {s : Finset Y}
    {F : Ω → Y} (hm : Measurable F) (hs : ∀ ω, F ω ∈ s) (g : Y → ℝ) :
    (∫ ω, g (F ω) ∂ρ) = ∑ y ∈ s, ρ.real {ω | F ω = y} * g y := by
  classical
  have he : (fun ω => g (F ω)) = fun ω =>
      ∑ y ∈ s, if F ω = y then g y else 0 := by
    funext ω
    exact (sum_ite_eq_of_mem _ _ g (hs ω)).symm
  rw [he, integral_finsetSum]
  · exact sum_congr rfl fun j _ => integral_if
      (hm (measurableSet_singleton j)) (g j)
  · intro j _
    have H : MeasurableSet {ω | F ω = j} := hm (measurableSet_singleton j)
    exact ((integrable_const (μ := ρ) (g j)).indicator H).congr
      (Eventually.of_forall fun ω => by simp [Set.indicator])

def histories (X : Type*) [Fintype X] [DecidableEq X] (n : ℕ) : Finset (List X) :=
  (univ : Finset (Fin n → X)).image (fun f => (List.ofFn f).reverse)

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem hist_mem [DecidableEq X] (n : ℕ) (ω : ℕ → X) : hist n ω ∈ histories X n :=
  mem_image.mpr ⟨fun i => ω i.val,mem_univ _,rfl⟩

end Trajectory
end Whittle
