/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SplitAverage

/-! # Second-order discrepancy for every implementation table and invariant law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Timed Transfer
open Real (exp exp_pos)
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R a M : ℝ}
variable (H : BranchData C D ν .optimum)
include H

theorem rounded_rate (hR : 0 < R) (ha : 0 < a) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < K ∧
      ∀ b : Budget, window C.q R b → ∀ m l, Feasible b m l →
      ∀ σ, C.LinearSelects D ν (b.beta C.q) σ → NearRound C b m l (σ (C.X b m)) →
      |discrepancyN C D ν .optimum b m l| ≤ K*rate δ b.t*exp (a*size (C.X b m) (C.U b m l)^2) := by
  obtain ⟨A,c,_,hA,hc,he⟩ := Proofs.residual _ _ _ _ _ H R hR
  obtain ⟨P,hP,hp⟩ := H.rounded_gap hR
  obtain ⟨δ,K,hd,hd',hK,hg⟩ := splitting hA (add_pos hA hP) hc ha
  refine ⟨δ,K,hd,hd',hK,?_⟩
  intro b hw m l hf σ hσ hn
  let s := size (C.X b m) (C.U b m l)
  have ht := b.t_pos
  have hr := hg _ ht b.t_le_one s s 0 |discrepancyN C D ν .optimum b m l| le_rfl
    (le_add_of_nonneg_right le_rfl)
  rw [mul_zero,add_zero] at hr
  obtain ⟨hl,hh⟩ := (he b hw m l hf).2 rfl
  refine hr ?_ (fun r h => by rw [radiusError_eq]; exact (hh r h).2 σ hσ hn)
  have h₀ := H.residual_pos (H.2.1.X_mem hf.1) (H.2.1.U_mem hf)
  have h₁ := (hp b hw m l hf σ hσ hn).2
  have h₂ : P*b.t^2 ≤ P*b.t*s := by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (b.t_le_one.trans (size_one _ _)) (mul_pos hP ht).le
  rw [add_mul,add_mul]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hl),h₀,h₁,h₂]

theorem timed_rate (hR : 0 < R) (ha : 0 < a) (hM : 0 < M) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < K ∧
      ∀ b : Budget, window C.q R b → ∀ σ, C.LinearSelects D ν (b.beta C.q) σ →
      ∀ r h T, ValidTable C b σ r h T → ∀ ρ, TimedInvariant C D b r h T ρ →
      ρ.toMeasure.real {z | ¬near C b r z.1 z.2} ≤ M * exp (-a*b.N) →
      (∫ z, exp (a*(joint C b T z)^2) ∂ρ.toMeasure) ≤ M →
      |∫ z, discrepancyN C D ν .optimum b z.2 (T z.1 z.2) ∂ρ.toMeasure| ≤ K*rate δ b.t := by
  obtain ⟨δ,K,hd,hd',hK,hg⟩ := H.rounded_rate hR ha
  obtain ⟨B,hB,hb⟩ := H.discrepancy_cap hR
  refine ⟨δ,K*M+M*(1/(a/2))^2*B,hd,hd',by positivity,?_⟩
  intro b hw σ hσ r h T hT ρ hρ he hj
  let g := fun z => K*rate δ b.t*exp (a*(joint C b T z)^2)
  have ht := rate_pos δ b.t_pos
  have hi : (∫ z, g z ∂ρ.toMeasure) ≤ K*M*rate δ b.t := by
    unfold g
    rw [integral_const_mul,mul_right_comm K]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hK.le) ht.le
  rw [add_mul]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sq_le_rate b.t_pos b.t_le_one hd') (by positivity)))
  apply hρ.onSet.rare_average hM.le hB.le ha he (fun _ => by unfold g; positivity) hi
  · intro z hz
    obtain ⟨hk,hm⟩ := mem_carrier.mp hz
    exact hb _ hw _ _ (hT.feasible hk hm)
  intro z hz hn
  obtain ⟨hk,hm⟩ := mem_carrier.mp hz
  have hv : near C b r z.1 z.2 := of_not_not hn
  exact hg _ hw _ _ (hT.feasible hk hm) _ hσ ((hT _ hk _ hm).1 hv)

end Support.BranchData
end Whittle
