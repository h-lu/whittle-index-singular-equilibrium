/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StepGrowth

/-! # Uniform polynomial control away from the local expansion regime -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Trial Concentration
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ} {i : Branch} (H : BranchData C D ν i)
include H

theorem correction_growth (hR : 0 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ x u,
      |C.correction D (C.bias D ν β i) x u| ≤ A*size x u^2 := by
  have hg : growth i ≤ 2 := by cases i <;> decide
  obtain ⟨A,hA,ha⟩ := ((H.objective_jets hR).raise hg).zero_value
  obtain ⟨B,hB,hb⟩ := ((H.second_jets hR).raise hg).zero_value
  obtain ⟨K,hK,hk⟩ := C.drift_growth D
  refine ⟨A+B*K^2,by positivity,fun β hβ x u => ?_⟩
  have hu := (ha β hβ (x,u)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (norm_pair_size x u) 2) hA)
  have hv := (hb β hβ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (hk x u) 2) hB)
  dsimp only [secondObjective] at hu
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith only [hu,hv]

theorem global_step (hR : 0 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ b : Budget, window C.q R b → ∀ m l, Feasible b m l →
      let x := C.X b m
      let u := C.U b m l
      let f := C.bias D ν (b.beta C.q) i
      |PN C D b m l f - C.smooth D f (C.drift D x u) - b.t*C.correction D f x u| ≤
        A*size x u^2 := by
  obtain ⟨M,hM,hm⟩ := H.correction_growth hR
  obtain ⟨K,hK,hk⟩ := C.drift_growth D
  obtain ⟨A,hA,ha⟩ := (H.bias_jets hR).zero_value
  obtain ⟨B,hB,hb⟩ := H.bias_profile.window hR
  have hP := meanBound_pos H.1.1.1
  refine ⟨B*(1+meanBound d)*K+A*K+M,by positivity,?_⟩
  intro b hw m l hf
  let x := C.X b m
  let u := C.U b m l
  let f := C.bias D ν (b.beta C.q) i
  have h₁ := size_one x u
  have h₂ := le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0)
  have hh (z) (hz : z ∈ tangent d) : |f z| ≤ B*(1+‖z‖) := by
    have hi := (hb (b.beta C.q) hw).bound z
    rw [pow_one,← H.bias_factor _ z hz] at hi
    exact hi
  have hu := (PN_growth H.2.1 H.1.1 hf hB hh hk).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hv := ha (b.beta C.q) hw (C.drift D x u)
  rw [pow_one,(H.smooth_info _ _ (C.drift_mem H.1.1 (H.2.1.X_mem hf.1) u)).2.1] at hv
  have hv' := hv.trans (mul_le_mul_of_nonneg_left
    ((hk x u).trans (mul_le_mul_of_nonneg_left h₂ hK.le)) hA)
  have hr : |b.t*C.correction D f x u| ≤ M*size x u^2 := by
    rw [abs_mul,abs_of_pos b.t_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) b.t_le_one).trans (hm _ hw _ _)
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add hu hv')) hr).trans_eq (by unfold x u; ring))

end Support.BranchData
end Whittle
