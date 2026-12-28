/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CommonComponent
public import Mathlib.MeasureTheory.Measure.Sub

/-! # Order and cancellation for finite invariant measures -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {β : ℝ} {μ ν ρ : Measure (V d)}

theorem finite_of_le [IsFiniteMeasure μ] (hle : ρ ≤ μ) : IsFiniteMeasure ρ :=
  ⟨(hle Set.univ).trans_lt (measure_lt_top _ _)⟩

theorem evolve_mono (C : Cut d) (D : Arm d) (β : ℝ) (hle : μ ≤ ν) :
    evolveW C D β μ ≤ evolveW C D β ν :=
  Measure.map_mono (Measure.prod_mono hle le_rfl) (C.step_cont D β).measurable

theorem evolve_total (C : Cut d) (D : Arm d) (β : ℝ) (μ : Measure (V d)) :
    evolveW C D β μ Set.univ = μ Set.univ := by
  rw [evolveW,Measure.map_apply (C.step_cont D β).measurable MeasurableSet.univ,
    Set.preimage_univ,← Set.univ_prod_univ,Measure.prod_prod,measure_univ (μ := C.noise D),mul_one]

theorem evolve_add (C : Cut d) (D : Arm d) (β : ℝ) (μ ν : Measure (V d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    evolveW C D β (μ+ν) = evolveW C D β μ + evolveW C D β ν := by
  rw [evolveW,Measure.add_prod,Measure.map_add _ _ (C.step_cont D β).measurable]
  rfl

theorem evolve_inf [IsFiniteMeasure μ]
    (hμ : evolveW C D β μ = μ) (hν : evolveW C D β ν = ν) :
    evolveW C D β (μ ⊓ ν) = μ ⊓ ν := by
  have ht : evolveW C D β (μ ⊓ ν) ≤ μ ⊓ ν :=
    le_inf ((evolve_mono _ _ _ inf_le_left).trans_eq hμ)
      ((evolve_mono _ _ _ inf_le_right).trans_eq hν)
  have := finite_of_le (ht.trans inf_le_left)
  exact Measure.eq_of_le_of_measure_univ_eq ht (evolve_total _ _ _ _)

theorem evolve_sub [IsFiniteMeasure μ]
    (hμ : evolveW C D β μ = μ) (hρ : evolveW C D β ρ = ρ) (hle : ρ ≤ μ) :
    evolveW C D β (μ-ρ) = μ-ρ := by
  have := finite_of_le hle
  have := finite_of_le (show μ - ρ ≤ μ from Measure.sub_le)
  apply (Measure.add_left_inj ρ _ _).mp
  conv_lhs => rhs; rw [← hρ]
  rw [← evolve_add,Measure.sub_add_cancel_of_le hle,hμ]

theorem positive_difference [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hne : μ ≠ ν) (hμ : ρ ≤ μ) (hν : ρ ≤ ν) :
    0 < (μ-ρ) Set.univ := by
  have := finite_of_le hμ
  by_contra! hle
  have he := Measure.sub_add_cancel_of_le hμ
  rw [Measure.measure_univ_eq_zero.mp (le_zero_iff.mp hle),zero_add] at he
  exact hne (Measure.eq_of_le_of_isProbabilityMeasure (he ▸ hν))

theorem bound_truncation {μ : Measure (V d)} (h : 0 < μ Set.univ) (x : V d) :
    ∃ r : ℝ, 0 ≤ r ∧ 0 < μ {y | ‖y-x‖ ≤ r} := by
  by_contra! hn
  have he : (⋃ n : ℕ, {y | ‖y-x‖ ≤ (n:ℝ)}) = Set.univ :=
    Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr (exists_nat_ge ‖y-x‖)
  have ht : μ (⋃ n : ℕ, {y | ‖y-x‖ ≤ (n:ℝ)}) = 0 :=
    measure_iUnion_null_iff.mpr (fun n => le_zero_iff.mp (hn n (by positivity)))
  rw [he] at ht
  exact h.ne' ht

end Whittle
