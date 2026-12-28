/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GlobalStep

/-! # One-step expansion on the original hard-quota count lattice -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support

theorem Proofs.oneStep : OneStepGoal := by
  intro d D C ν i H R hR
  obtain ⟨ε,M,s,he,hM,hs⟩ := H.small_step hR
  obtain ⟨A,hA,ha⟩ := H.global_step hR
  let K := max M (A/ε^2)
  have hK : 0 < K := hM.trans_le (le_max_left _ _)
  refine ⟨K,max s 4,hK,?_⟩
  intro b hw
  refine ⟨H.smooth_info _,fun m l hf => ?_⟩
  let Λ := size (C.X b m) (C.U b m l)
  have h₁ : 1 ≤ Λ := size_one _ _
  have h₂ := zero_lt_one.trans_le h₁
  have ht := b.t_pos
  by_cases hl : b.t*Λ ≤ ε
  · exact (hs b hw m l hf hl).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (pow_le_pow_right₀ h₁ (le_max_left _ _)) (by positivity) (by positivity))
  have hz : 1 ≤ (b.t*Λ)^2/ε^2 := (one_le_div (by positivity)).mpr
    (pow_le_pow_left₀ he.le (le_of_not_ge hl) _)
  refine (ha b hw m l hf).trans ((le_mul_of_one_le_right
    (show 0 ≤ A*Λ^2 by positivity) hz).trans ?_)
  rw [show A*Λ^2*((b.t*Λ)^2/ε^2) = A/ε^2*b.t^2*Λ^4 by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    (pow_le_pow_right₀ h₁ (le_max_right _ _)) (by positivity) (by positivity)

end Whittle
