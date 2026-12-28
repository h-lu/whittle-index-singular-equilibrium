/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GeometricOscillation

/-! # A geometric bound for the centered Poisson series -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {k : ℕ} {L P a R B K b ν β : ℝ}

theorem Gauge.mean_bound (hg : C.Gauge D k L P a)
    (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    {n : ℕ} (hK : 0 ≤ K)
    (ht : C.Around D k B K b (C.rewardIter D ν n β)) :
    |C.JW D ν β - b| ≤ K * (B + L * ∫ x, ‖x‖ ∂C.mu D β) := by
  have hI := h.stationary hS hu β
  have := hI.1
  have hi := h.mu_first hS hu β
  obtain ⟨_,hl⟩ := C.reward_lip D ν n
  have hj := hl.int hi β
  have hb : (∫ x, C.rewardIter D ν n β x - b ∂C.mu D β) = C.JW D ν β - b := by
    rw [integral_sub hj (integrable_const _),h.reward_mean hS hu,integral_const]
    simp
  rw [← hb,← Real.norm_eq_abs]
  have hv : Integrable (fun x => K*(B+L*‖x‖)) (C.mu D β) :=
    ((integrable_const B).add (hi.const_mul L)).const_mul K
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hj.sub (integrable_const _)).norm hv ?_).trans_eq ?_)
  · filter_upwards [hI.2.1] with x hx
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    exact (ht x hx).trans (mul_le_mul_of_nonneg_left (add_le_add_right (hg.upper x) _) hK)
  · rw [integral_const_mul,integral_add (integrable_const _) (hi.const_mul L),
      integral_const_mul,integral_const]
    simp

def Decays (C : Cut d) (D : Arm d) (ν R M r : ℝ) :=
  0 < M ∧ 0 < r ∧ r < 1 ∧ ∀ β : ℝ, |β| ≤ R → ∀ x ∈ tangent d,
    ∀ n, |C.wSeries D ν β x n| ≤ M * r^n * (1 + ‖x‖)

theorem Singular.series_decay (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (hr : C.Rank D) (hR : 0 < R) (ν : ℝ) : ∃ M r, C.Decays D ν R M r := by
  obtain ⟨k,L,P,a,hg⟩ := h.gauge hS hu
  obtain ⟨B,K,r,hB,hK,hp,hl,ht⟩ := hg.oscillation h hS.1 hr hR ν
  obtain ⟨c,J,hc,hJ,hM⟩ := h.stationary_square hS hu R
  let N := (1+1/c)*J
  have hL := zero_lt_one.trans_le hg.Lip
  have hB' := zero_lt_one.trans_le hB
  have hN : 0 < N := by unfold N; positivity
  let A := (B+B+L*N)+L
  have hA : 0 < A := by unfold A; positivity
  refine ⟨K*A,r,by positivity,hp,hl,?_⟩
  intro β hβ x hx n
  obtain ⟨b,hb⟩ := ht β hβ n
  have hv : (∫ y, ‖y‖ ∂C.mu D β) ≤ N := ((hM β hβ).2.first hc).2
  have he := hg.mean_bound h hS hu (by positivity) hb
  change |C.rewardIter D ν n β x - C.JW D ν β| ≤ _
  rw [← sub_sub_sub_cancel_right (C.rewardIter D ν n β x) (C.JW D ν β) b]
  refine (abs_sub _ _).trans ((add_le_add (hb x hx) he).trans ?_)
  rw [← mul_add,show K*A*r^n*(1+‖x‖) = K*r^n*(A*(1+‖x‖)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold A
  nlinarith [hg.upper x,mul_le_mul_of_nonneg_left hv hL.le,
    mul_nonneg (show 0 ≤ B+B+L*N by positivity) (norm_nonneg x)]

end Cut
end Whittle
