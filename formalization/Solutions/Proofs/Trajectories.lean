/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Arm
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! # Initial law, one-step integration and uniqueness from finite histories -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Preorder
namespace Trajectory
variable {X : Type*} [MeasurableSpace X]

abbrev Block (X : Type*) (n : ℕ) := ↥(Iic n) → X
abbrev Step (X : Type*) [MeasurableSpace X] := (n : ℕ) → Kernel (Block X n) X

def last {n : ℕ} (x : Block X n) : X := x ⟨n,mem_Iic.mpr le_rfl⟩

abbrev first (n : ℕ) (x : ℕ → X) := frestrictLe (π := fun _ => X) n x

theorem first_measurable (n : ℕ) : Measurable (first (X := X) n) :=
  measurable_frestrictLe (X := fun _ => X) n

theorem unique {ρ σ : Measure (ℕ → X)} [IsFiniteMeasure ρ]
    (h : ∀ n, ρ.map (first n) = σ.map (first n)) : ρ = σ := by
  let P := fun I : Finset ℕ => ρ.map (I.restrict (π := fun _ => X))
  have hp : IsProjectiveMeasureFamily (α := fun _ => X) P := by
    intro I J hJ
    unfold P
    have hm : Measurable (Finset.restrict₂ (π := fun _ => X) hJ) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    rw [Measure.map_map hm I.measurable_restrict, restrict₂_comp_restrict]
  have hm : IsProjectiveLimit (α := fun _ => X) ρ P := fun _ => rfl
  exact hm.unique ((isProjectiveLimit_nat_iff hp σ).mpr (fun n => (h n).symm))

variable (μ : Measure X) [IsProbabilityMeasure μ] (κ : Step X) [∀ n, IsMarkovKernel (κ n)]

abbrev law : Measure (ℕ → X) := Kernel.trajMeasure (X := fun _ => X) μ κ

omit [IsProbabilityMeasure μ] in
theorem law_zero : (law μ κ).map (fun x => x 0) = μ := by
  let e := MeasurableEquiv.piUnique (fun _ : ↥(Iic (0:ℕ)) => X)
  have he : (fun x : ℕ → X => x 0) = e ∘ first 0 := by
    funext x
    change _ = x (default : ↥(Iic (0:ℕ))).val
    congr 1
  rw [he, ← Measure.map_map e.measurable (first_measurable 0)]
  unfold law Kernel.trajMeasure first
  rw [Measure.map_comp _ _ (measurable_frestrictLe _),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  exact e.map_map_symm

theorem law_step (n : ℕ) :
    (law μ κ).map (fun ω => (first n ω, ω (n+1))) =
      (law μ κ).map (first n) ⊗ₘ κ n :=
  (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => X) (κ := κ) (μ₀ := μ) (a := n)).symm

variable [Fintype X] [MeasurableSingletonClass X]

omit [IsProbabilityMeasure μ] in
theorem integral_zero (g : X → ℝ) :
    ∫ ω, g (ω 0) ∂law μ κ = ∫ x, g x ∂μ := by
  rw [← integral_map (φ := fun x : ℕ → X => x 0) (measurable_pi_apply 0).aemeasurable
    (f := g) (measurable_of_countable g).aestronglyMeasurable, law_zero]

theorem integral_step (n : ℕ) (g : Block X n × X → ℝ) :
    ∫ ω, g (first n ω, ω (n+1)) ∂law μ κ =
      ∫ ω, ∫ y, g (first n ω,y) ∂κ n (first n ω) ∂law μ κ := by
  have hm : Measurable (fun ω : ℕ → X => (first n ω, ω (n+1))) :=
    (first_measurable n).prodMk (measurable_pi_apply _)
  rw [← integral_map hm.aemeasurable (measurable_of_countable g).aestronglyMeasurable,
    law_step, Measure.integral_compProd (Integrable.of_finite)]
  exact integral_map (first_measurable n).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable

end Trajectory
end Whittle
