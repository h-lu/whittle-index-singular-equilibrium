/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Lattice
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Local midpoint error for a bounded-variation derivative representative -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Midpoint
open Set intervalIntegral

variable {f g : ℝ → ℝ} {a b c t : ℝ}

theorem linear_error (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ x, HasDerivAt f (g x) x) (hg : BoundedVariationOn g univ)
    (hc : c ∈ Icc a b) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖f x - f c - (x-c) * g c‖ ≤ (eVariationOn g (Icc a b)).toReal * (b-a) := by
  have he : (∫ z in c..x, g z) = f x - f c := by
    rw [← (hf c x).integral_deriv_eq_sub]
    exact integral_congr_ae (hd.mono fun _ h _ => h.deriv.symm)
  rw [← he, ← smul_eq_mul, ← intervalIntegral.integral_const, ← intervalIntegral.integral_sub
    (hg.intervalIntegrable (subset_univ _)) intervalIntegrable_const]
  have hs : uIoc c x ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hc hx)
  have hm : |x-c| ≤ b-a := abs_le.mpr ⟨by linarith [hx.1,hc.2],by linarith [hx.2,hc.1]⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hm ENNReal.toReal_nonneg)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro z hz
  rw [← dist_eq_norm_sub]
  exact (hg.mono (subset_univ _)).dist_le (hs hz) hc

theorem cell (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) (hi : Integrable f)
    (hd : ∀ᵐ x, HasDerivAt f (g x) x) (hg : BoundedVariationOn g univ)
    (ht : 0 < t) (c : ℝ) :
    ‖t * f c - ∫ x in Ioc (c-t/2) (c+t/2), f x‖ ≤
      t^2 * (eVariationOn g (Icc (c-t/2) (c+t/2))).toReal := by
  let a := c-t/2
  let b := c+t/2
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hc : c ∈ Icc a b := ⟨by dsimp [a]; linarith,by dsimp [b]; linarith⟩
  have he : b-a = t := by dsimp [a,b]; ring
  have hz : (∫ x in a..b, (x-c) * g c) = 0 := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
      intervalIntegrable_const,integral_id,intervalIntegral.integral_const,smul_eq_mul]
    dsimp [a,b]
    ring
  have hm : ‖∫ x in a..b, f x - f c - (x-c) * g c‖ ≤
      (eVariationOn g (Icc a b)).toReal * (b-a) * |b-a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => linear_error hf hd hg hc ?_
    rw [uIoc_of_le hab] at hx
    exact Ioc_subset_Icc_self hx
  have hq : IntervalIntegrable (fun x => (x-c) * g c) volume a b :=
    (show Continuous (fun x => (x-c) * g c) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable.sub intervalIntegrable_const) hq,
    intervalIntegral.integral_sub hi.intervalIntegrable intervalIntegrable_const,hz,sub_zero,intervalIntegral.integral_const,
    smul_eq_mul,he,abs_of_pos ht,integral_of_le hab,norm_sub_rev] at hm
  convert hm using 1
  ring

end Midpoint
end Whittle
