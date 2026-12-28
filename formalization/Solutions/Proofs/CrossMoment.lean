/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.QuantileBounds

/-! # A uniform estimate for the mixed quantile error -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Quantile
variable {n : ℕ} {p : unitInterval} {k : ℝ → ℕ} {s : ℝ}

/-- At a fixed quantile, the two normal cross terms have product equal to
the mixed discrete term. This avoids differentiating any inverse cdf. -/
theorem mixed_point {a b z : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hb : 0 ≤ a*b) (hz : |a*b - s^2| ≤ |z|) :
    a*b + s^2 - s*(a+b) ≤ z^2 / s^2 := by
  let t := Real.sqrt (a*b)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hq : t^2 = a*b := Real.sq_sqrt hb
  have hu : 2*t ≤ a+b := by
    have he := sq_nonneg (a-t)
    apply le_of_mul_le_mul_left _ ha
    linarith
  have hv : (t-s)^2 * s^2 ≤ (a*b-s^2)^2 := calc
    _ ≤ (t-s)^2 * (t+s)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs.le (le_add_of_nonneg_left ht) 2) (sq_nonneg _)
    _ = _ := by rw [← hq]; ring
  apply le_trans (b := (t-s)^2) (by nlinarith [mul_le_mul_of_nonneg_left hu hs.le])
  exact (le_div_iff₀ (by positivity)).mpr (hv.trans (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2))

namespace Ordered
variable (h : Ordered n p k)
include h

theorem xy :
    Integrable (fun x => X n p k x * Y n p k x) normal ∧
    Integrable (fun t => tail (X n p k) t * Velo n p k t) normal ∧
    (∫ x, X n p k x * Y n p k x ∂normal) =
      ∫ t, tail (X n p k) t * Velo n p k t ∂normal :=
  paired (h.x_mem.integrable (by norm_num)) h.x_mean h.v_int _

theorem gy :
    Integrable (fun x => x * Y n p k x) normal ∧
    Integrable (fun t => φ t * Velo n p k t) normal ∧
    (∫ x, x * Y n p k x ∂normal) = ∫ t, φ t * Velo n p k t ∂normal := by
  have he := paired (f := fun x => x) IsGaussian.integrable_id
    integral_id_gaussianReal h.v_int (n * (p : ℝ)+1/2)
  simpa only [tail,normal_tail,Y] using he

theorem xg :
    Integrable (fun x => X n p k x * x) normal ∧
    Integrable (fun t => tail (X n p k) t / φ t) normal ∧
    (∫ x, X n p k x * x ∂normal) = ∫ t, tail (X n p k) t / φ t ∂normal := by
  have hi : Integrable (fun x => X n p k x * x) normal :=
    h.x_mem.integrable_mul IsGaussian.memLp_two_id
  exact ⟨hi,tail_pair (h.x_mem.integrable (by norm_num)) h.x_mean hi⟩

theorem mixed (hs : 0 < s) (hq : s^2 = n*(p : ℝ)*(1-p)) :
    (∫ x, X n p k x * Y n p k x ∂normal) + s^2 -
      s*((∫ x, x * Y n p k x ∂normal) + ∫ x, X n p k x * x ∂normal) ≤ 1 := by
  obtain ⟨_,hi,ei⟩ := h.xy
  obtain ⟨_,hj,ej⟩ := h.gy
  obtain ⟨_,hl,el⟩ := h.xg
  have ha : Integrable (fun t => tail (X n p k) t * Velo n p k t + s^2) normal :=
    hi.add (integrable_const _)
  have hb : Integrable (fun t => φ t * Velo n p k t + tail (X n p k) t / φ t) normal :=
    hj.add hl
  have hc : Integrable (fun t => (X n p k t)^2) normal := h.int fun i => (offset n p i)^2
  rw [ei,ej,el,← integral_add hj hl,← integral_const_mul,
    show (∫ t, tail (X n p k) t * Velo n p k t ∂normal) + s^2 =
      (∫ t, tail (X n p k) t * Velo n p k t + s^2 ∂normal) by
        rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul],
    ← integral_sub ha (hb.const_mul _)]
  refine (integral_mono (ha.sub (hb.const_mul s)) (hc.div_const (s^2)) ?_).trans_eq ?_
  · intro t
    simp only [Pi.sub_apply]
    have he := h.tail_bounds t
    have hv : φ t * Velo n p k t * (tail (X n p k) t / φ t) =
        tail (X n p k) t * Velo n p k t := by field_simp [(φ_pos t).ne']
    rw [← hv] at he ⊢
    exact mixed_point hs (mul_pos (φ_pos t) (h.v_pos t)) he.1 (by rw [hq]; exact he.2)
  · rw [integral_div,h.x_sq,← hq,div_self (by positivity)]

end Ordered
end Quantile
end Whittle
