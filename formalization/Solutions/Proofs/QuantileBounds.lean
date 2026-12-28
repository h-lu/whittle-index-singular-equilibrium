/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OrderedBins
public import Solutions.Proofs.TailPair

/-! # Bounds inside each normal quantile bin -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Set
namespace Quantile
variable {n : ℕ} {p : unitInterval} {k : ℝ → ℕ}

def Y (n : ℕ) (p : unitInterval) (k : ℝ → ℕ) (t : ℝ) :=
  ramp (Velo n p k) t - (n * (p : ℝ) + 1/2)

namespace Ordered
variable (h : Ordered n p k)
include h

theorem close (x : ℝ) : |X n p k x - Y n p k x| ≤ 1/2 := by
  have hs : k ⁻¹' Iio (k x) ⊆ Iic x := fun _ hy => (h.mono.reflect_lt hy).le
  have ht : Iic x ⊆ k ⁻¹' Iio (k x+1) := fun _ hy => Nat.lt_succ_of_le (h.mono hy)
  have ha := setIntegral_mono_set h.v_int.integrableOn
    (ae_of_all _ fun t => (h.v_pos t).le) (Eventually.of_forall hs)
  have hb := setIntegral_mono_set h.v_int.integrableOn
    (ae_of_all _ fun t => (h.v_pos t).le) (Eventually.of_forall ht)
  rw [h.v_area ((h.le x).trans (Nat.le_succ _))] at ha
  rw [h.v_area (Nat.succ_le_succ (h.le x)),Nat.cast_succ] at hb
  unfold X offset Y ramp
  rw [abs_le]
  constructor <;> linarith

theorem tail_split (t : ℝ) :
    ∃ r ∈ Icc (0 : ℝ) 1, tail (X n p k) t * Velo n p k t =
      (p : ℝ)*(n-k t) + r * X n p k t := by
  let A := Ici t ∩ k ⁻¹' {k t}
  let B := k ⁻¹' Ioi (k t)
  have hm : MeasurableSet A :=
    measurableSet_Ici.inter (h.mono.measurable (measurableSet_singleton _))
  have hd : Disjoint B A := by
    exact disjoint_left.mpr fun x hx hx' =>
      (show k t < k x from hx).ne' (show k x = k t from hx'.2)
  have he : Ici t = B ∪ A := by
    ext x
    change t ≤ x ↔ k t < k x ∨ t ≤ x ∧ k x = k t
    exact ⟨fun hx => (h.mono hx).lt_or_eq.imp_right fun hh => ⟨hx,hh.symm⟩,
      fun hx => hx.elim (fun hh => (h.mono.reflect_lt hh).le) And.left⟩
  have ht : normal.real A ≤ weight n p (k t) := by
    unfold weight
    rw [← h.law,map_measureReal_apply h.mono.measurable (measurableSet_singleton _)]
    exact measureReal_mono inter_subset_right
  have hw := weight_pos n p h.pos h.lt (h.le t)
  have hi : Integrable (X n p k) normal := h.int (offset n p)
  refine ⟨normal.real A / weight n p (k t),⟨div_nonneg measureReal_nonneg hw.le,
    (div_le_one hw).mpr ht⟩,?_⟩
  have hc : (∫ x in A, X n p k x ∂normal) = normal.real A * X n p k t := by
    rw [setIntegral_congr_fun hm (g := fun _ => X n p k t) (by
      intro x hx
      exact congrArg (offset n p) (show k x = k t from hx.2)),setIntegral_const,smul_eq_mul]
  have hf : (∫ x in B, X n p k x ∂normal) = weight n p (k t) * ((p : ℝ)*(n-k t)) :=
    (h.test_set _ (offset n p)).trans (flux n p _ (h.le t))
  rw [tail,he,setIntegral_union hd hm hi.integrableOn hi.integrableOn,hc,hf,Velo]
  field_simp

theorem tail_bounds (t : ℝ) :
    0 ≤ tail (X n p k) t * Velo n p k t ∧
    |tail (X n p k) t * Velo n p k t - n * (p : ℝ) * (1-p)| ≤ |X n p k t| := by
  obtain ⟨r,⟨hr,hr'⟩,he⟩ := h.tail_split t
  have hp := h.pos
  have hq := h.lt
  rw [he]
  constructor
  · have ht : (k t : ℝ) ≤ n := by exact_mod_cast h.le t
    have ha := mul_nonneg hp.le (sub_nonneg.mpr ht)
    have hb := mul_nonneg (sub_nonneg.mpr hq.le) (Nat.cast_nonneg (α := ℝ) (k t))
    unfold X offset
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') ha,mul_nonneg hr hb]
  · rw [show (p : ℝ)*(n-k t) + r * X n p k t - n*(p : ℝ)*(1-p) =
      (r-(p : ℝ)) * X n p k t by unfold X offset; ring,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)

end Ordered
end Quantile
end Whittle
