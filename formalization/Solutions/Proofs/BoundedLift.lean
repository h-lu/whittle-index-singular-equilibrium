/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ReachableSpace

/-! # Bounded lifts through finite-dimensional linear maps and sums of images -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

section Linear
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

theorem linear_bound [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖T x‖ ≤ K * ‖x‖ :=
  ⟨‖T.toContinuousLinearMap‖,norm_nonneg _,T.toContinuousLinearMap.le_opNorm⟩

theorem bounded_lift [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ T.range, ∃ x, T x = y ∧ ‖x‖ ≤ K * ‖y‖ := by
  obtain ⟨G,hG⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨K,hK,hb⟩ := linear_bound G
  refine ⟨K,hK,fun y hy => ⟨G ⟨y,hy⟩,?_,hb _⟩⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hG ⟨y,hy⟩)

theorem bounded_sum_lift [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F)
    (S : Submodule ℝ E) (U : Submodule ℝ F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ S.map T ⊔ U, ∃ x ∈ S, ∃ u ∈ U, T x + u = y ∧
      ‖x‖ ≤ K * ‖y‖ ∧ ‖u‖ ≤ K * ‖y‖ := by
  let L : (S × U) →ₗ[ℝ] F := (T.comp S.subtype).coprod U.subtype
  obtain ⟨K,hK,hb⟩ := bounded_lift L
  refine ⟨K,hK,?_⟩
  intro y hy
  have hr : y ∈ L.range := by
    obtain ⟨_,⟨v,hv,rfl⟩,u,hu,rfl⟩ := Submodule.mem_sup.mp hy
    exact ⟨(⟨v,hv⟩,⟨u,hu⟩),rfl⟩
  obtain ⟨⟨v,u⟩,he,hn⟩ := hb y hr
  rw [Prod.norm_def] at hn
  exact ⟨v,v.2,u,u.2,he,(max_le_iff.mp hn).1,(max_le_iff.mp hn).2⟩

end Linear
end Whittle
