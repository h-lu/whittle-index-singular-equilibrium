/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Hoffman
public import Solutions.Proofs.BoundedLift

/-! # Hoffman bounds on fibers in an arbitrary finite-dimensional target -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Metric
namespace EqualitySystem

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : V d →ₗ[ℝ] E)

def fiber (b : E) : Set (V d) := {u | (∀ i, 0 ≤ u i) ∧ L u = b}

omit [FiniteDimensional ℝ E] in
theorem to_polytope {k : ℕ} (T : E ≃ₗ[ℝ] V k) (b : E) :
    fiber L b = polytope (T.toLinearMap.comp L) (T b) := by
  ext u
  simp only [fiber,polytope,Set.mem_ofPred_eq,LinearMap.comp_apply,
    LinearEquiv.coe_coe,T.injective.eq_iff]

theorem structure_fiber (b : E) : IsClosed (fiber L b) ∧ Convex ℝ (fiber L b) := by
  let T : E ≃ₗ[ℝ] V (Module.finrank ℝ E) :=
    LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin.symm
  rw [to_polytope L T b]
  exact ⟨closed _ _,convex _ _⟩

theorem error : ∃ M : ℝ, 0 < M ∧ ∀ b, (fiber L b).Nonempty →
    ∀ w : V d, (∀ i, 0 ≤ w i) → infDist w (fiber L b) ≤ M * ‖L w-b‖ := by
  let T : E ≃ₗ[ℝ] V (Module.finrank ℝ E) :=
    LinearEquiv.ofFinrankEq _ _ finrank_euclideanSpace_fin.symm
  obtain ⟨K,hK,hk⟩ := linear_bound T.toLinearMap
  obtain ⟨A,hA,ha⟩ := Proofs.hoffman _ _ (T.toLinearMap.comp L)
  refine ⟨A*(K+1),by positivity,?_⟩
  intro b hb w hw
  rw [to_polytope L T b] at hb ⊢
  apply (ha _ hb w hw).trans
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,← map_sub,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hk _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))) hA.le

theorem stability : ∃ M : ℝ, 0 < M ∧ ∀ b c, (fiber L b).Nonempty → (fiber L c).Nonempty →
    hausdorffDist (fiber L b) (fiber L c) ≤ M * ‖b-c‖ := by
  obtain ⟨M,hM,h⟩ := error L
  refine ⟨M,hM,fun b c hb hc => hausdorffDist_le_of_infDist (by positivity) ?_ ?_⟩
  · intro w hw
    exact (h _ hc _ hw.1).trans_eq (by rw [hw.2])
  · intro w hw
    exact (h _ hb _ hw.1).trans_eq (by rw [hw.2,norm_sub_rev])

end EqualitySystem
end Whittle
