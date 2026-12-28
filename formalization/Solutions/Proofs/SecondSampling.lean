/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HybridEstimate
public import Solutions.Proofs.SamplingConstants

/-! # Sampling the full second bias on the actual hard-quota count step -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Trial
open Real (exp exp_pos)

theorem Proofs.secondSampling : SecondSamplingGoal := by
  intro d D C ν i H R hR
  obtain ⟨c,A,K,P,hc,hA,hK,hP,he⟩ := H.hybrid_estimate hR
  cases i with
  | priority =>
    obtain ⟨L,hL,hl⟩ := H.second_priority hR
    refine ⟨P*(4*L*K^2+1),c,3,by positivity,hc,?_⟩
    intro b hb m l hf
    obtain ⟨hy,hy',_,hq⟩ := he b hb m l hf
    refine ⟨fun _ => ?_,fun h => nomatch h⟩
    let y := C.drift D (C.X b m) (C.U b m l)
    refine (hq (4*L*(1+‖y‖)^2) 0 (by positivity) le_rfl ?_).trans
      (polynomial_sampling hP hL b.t_pos (size_one _ _) _ hy' (norm_nonneg _))
    intro z hz w hw
    rw [zero_mul,add_zero]
    exact (hl _ hb).shift_poly hL hy hz hw
  | optimum =>
    obtain ⟨L,hL,hl⟩ := H.second_optimum hR
    have hg := tailConstant_nonneg hA c K
    obtain ⟨M,hM,hm⟩ := exponential_sampling hP hL hK hg
    refine ⟨M,c/2,3,hM,half_pos hc,?_⟩
    intro b hb m l hf
    obtain ⟨hy,hy',hw,hq⟩ := he b hb m l hf
    refine ⟨(fun h => nomatch h),?_⟩
    intro _ r hr
    have hs := size_one (C.X b m) (C.U b m l)
    have hp := hs.trans hr
    refine le_trans ?_ (hm (c/2) _ _ _ b.t_pos hs hr)
    refine hq _ _ (expQuad_pos hL _).le (by positivity) ?_
    have hd : ‖C.drift D (C.X b m) (C.U b m l)‖ ≤ K*r :=
      (le_trans (le_add_of_nonneg_left zero_le_one) hy').trans
        (mul_le_mul_of_nonneg_left hr hK.le)
    intro z hz w hw'
    exact (hl _ hb).shift_exp hL hc hA hw hp hK.le hd hy hz hw'

end Whittle
