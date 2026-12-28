/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GapBounds

/-! # Discrepancy for arbitrary actions and for rounded linear selectors -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support

theorem Proofs.residual : ResidualGoal := by
  intro d D C ν i H R hR
  cases i with
  | priority =>
    obtain ⟨A,k,hA,ha⟩ := Proofs.oneStep _ _ _ _ _ H R hR
    obtain ⟨B,c,j,hB,hc,hb⟩ := Proofs.secondSampling _ _ _ _ _ H R hR
    refine ⟨A+B,c,max k j,by positivity,hc,?_⟩
    intro b hw m l hf
    refine ⟨?_,fun h => nomatch h⟩
    intro _ hu
    have ht := b.t_pos
    have he := discrepancy_errors C D ν .priority b m l
    have hg := H.priority_gaps (b.beta C.q) (H.2.1.X_mem hf.1)
    rw [← hu] at hg
    dsimp only at he
    rw [hg.1,hg.2,mul_zero,sub_zero,sub_zero] at he
    refine he.trans ((add_le_add ((ha b hw).2 m l hf)
      (mul_le_mul_of_nonneg_left ((hb b hw m l hf).1 rfl) ht.le)).trans ?_)
    have hs := size_one (C.X b m) (C.U b m l)
    rw [add_mul,add_mul,show b.t*(B*b.t*_) = B*b.t^2*size (C.X b m) (C.U b m l)^j
      from by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (le_max_left _ _))
      (by positivity)) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (le_max_right _ _))
      (by positivity))
  | optimum =>
    obtain ⟨A,hA,ha⟩ := H.global_residual hR
    obtain ⟨P,c,hP,hc,hp⟩ := Proofs.localExpansion _ _ _ _ H R hR
    obtain ⟨B,hB,hb⟩ := H.lower_gap hR
    obtain ⟨K,hK,hk⟩ := H.rounded_gap hR
    let M := A + (B+P) + (K+1+P)
    have hm : 0 < M := by unfold M; positivity
    refine ⟨M,c,1,hm,hc,?_⟩
    intro b hw m l hf β x u Δ
    refine ⟨(fun h => nomatch h),fun _ => ⟨(ha b hw m l hf).trans ?_,?_⟩⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by unfold M; linarith) b.t_pos.le) (size_pos _ _).le
    intro r hr
    dsimp only
    rw [← radiusError_eq]
    have ht := b.t_pos
    have he : |Δ - C.residual D ν β x u - b.t*secondGap C D ν β .optimum x u| ≤
        radiusError P c b.t r := by
      rw [radiusError_eq]
      exact hp b hw m l hf r hr
    have hl := hb β hw x (H.2.1.X_mem hf.1) u (H.2.1.U_mem hf) r hr b.t ht.le
    constructor
    · have he' := (radiusError_add hB.le hP.le ht.le c r).trans
        (radiusError_mono (by positivity) (show B+P ≤ M by unfold M; linarith) ht.le c r)
      linarith only [he',(abs_le.mp he).1,hl]
    intro σ hσ hn
    have hu := (hk b hw m l hf σ hσ hn).1
    have hz := polynomial_radius (k := 1) hK.le (size_one x u) hr b.t
    rw [pow_one,Nat.cast_one] at hz
    have hy := (add_le_add (hu.trans hz) he).trans ((radiusError_add (by positivity)
      hP.le ht.le c r).trans
      (radiusError_mono (by positivity) (show K+1+P ≤ M by unfold M; linarith) ht.le c r))
    refine le_trans ?_ hy
    refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
    ring

end Whittle
