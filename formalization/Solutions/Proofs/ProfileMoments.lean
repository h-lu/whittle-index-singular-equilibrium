/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SelectorLift

/-! # Integrating polynomial profiles against the invariant visible law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_pos exp_le_exp)
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν β c M : ℝ} {i : Branch}
    {μ : Measure (V d)} {f : ℝ → V d → ℝ}

theorem pow_sq_weight (hc : 0 < c) (k : ℕ) (x : V d) :
    (1+‖x‖)^k ≤ exp ((k:ℝ)^2/c) * sqWeight c x := by
  refine (poly_exp _ (norm_nonneg _) _).trans ?_
  rw [sqWeight,← Real.exp_add,exp_le_exp,← sub_le_iff_le_add,le_div_iff₀ hc]
  nlinarith [sq_nonneg ((k:ℝ)-c*‖x‖),mul_nonneg hc.le
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (norm_nonneg x))]

theorem Support.SquareTail.polynomial (ht : SquareTail μ c M) (hc : 0 < c) (k : ℕ) :
    Integrable (fun x => (1+‖x‖)^k) μ ∧ ∫ x, (1+‖x‖)^k ∂μ ≤ exp ((k:ℝ)^2/c) * M := by
  have hi := ht.1.const_mul (exp ((k:ℝ)^2/c))
  have hj := hi.mono_nonneg
    (show Continuous (fun x : V d => (1+‖x‖)^k) by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun _ => by positivity) (ae_of_all _ (pow_sq_weight hc k))
  refine ⟨hj,(integral_mono hj hi (pow_sq_weight hc k)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ht.2 (exp_pos _).le

namespace Cut.Profile
variable (F : C.Profile D k f)
include F

theorem projected_int (ht : SquareTail μ c M) (hc : 0 < c) (β : ℝ) :
    Integrable (fun x => f β (C.proj D x)) μ := by
  obtain ⟨A,_,ha⟩ := F.window (show 0 < |β|+1 by positivity)
  exact ((ht.polynomial hc k).1.const_mul A).mono' (F.cont_fixed β).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le
      ((ha β (le_add_of_nonneg_right zero_le_one)).bound x))

theorem stationary_int (H : BranchData C D ν i) (β : ℝ) :
    Integrable (f β) (projectedLaw C D ν β i) := by
  obtain ⟨_,_,hc,_,ht⟩ := H.tails (show 0 < |β|+1 by positivity)
  refine (F.projected_int (ht β (le_add_of_nonneg_right zero_le_one)) hc β).congr ?_
  exact (H.invariant β).2.1.mono fun _ hy => congrArg (f β) (proj_self hy)

omit F in
theorem projected_integral (H : BranchData C D ν i) (β : ℝ) :
    (∫ y, f β (C.proj D y) ∂projectedLaw C D ν β i) =
      ∫ y, f β y ∂projectedLaw C D ν β i :=
  integral_congr_ae ((H.invariant β).2.1.mono fun _ hy => congrArg (f β) (proj_self hy))

theorem stationary_cont (H : BranchData C D ν i) :
    Continuous (fun β => ∫ y, f β y ∂projectedLaw C D ν β i) := by
  simp_rw [← projected_integral (f := f) H]
  apply continuous_iff_seqContinuous.mpr
  intro b β hb
  obtain ⟨R,hR,_,hz⟩ := bound_sequence hb
  obtain ⟨c,M,hc,_,ht⟩ := H.tails hR
  obtain ⟨A,hA,ha⟩ := F.window hR
  let g := fun p : ℝ × V d => f p.1 (C.proj D p.2)
  have hg : Continuous g := F.cont
  let Q := fun n => (projectedLaw C D ν (b n) i).map (Prod.mk (b n))
  have hi (n) : Integrable (fun p => g p ^ 2) (Q n) ∧
      ∫ p, g p ^ 2 ∂Q n ≤ A^2 * (exp (((k*2:ℕ):ℝ)^2/c)*M) := by
    have hp : Continuous (Prod.mk (b n) : V d → ℝ × V d) := continuous_const.prodMk continuous_id
    have hg2 : Continuous (fun p => g p ^ 2) := hg.pow 2
    unfold Q
    rw [integrable_map_measure hg2.aestronglyMeasurable hp.aemeasurable,
      integral_map hp.aemeasurable hg2.aestronglyMeasurable]
    obtain ⟨hj,he⟩ := (ht _ (hz n)).polynomial hc (k*2)
    have hh (x) : g (b n,x) ^ 2 ≤ A^2 * (1+‖x‖)^(k*2) := by
      rw [pow_mul,← mul_pow,← sq_abs (g _)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((ha _ (hz n)).bound x) 2
    have hk := (hj.const_mul (A^2)).mono_nonneg (hg2.comp hp).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hh)
    refine ⟨hk,(integral_mono hk (hj.const_mul _) hh).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg _)
  have h := H.law_cont hb
  have hw : WeakL (fun n => projectedLaw C D ν (b n) i) (projectedLaw C D ν β i) :=
    ⟨h.1,h.2.1,h.2.2.1⟩
  have he := (hw.parameter hb).integral_of_square hg (fun n => (hi n).1) (fun n => (hi n).2)
  have hp (t : ℝ) : Measurable (Prod.mk t : V d → ℝ × V d) := measurable_const.prodMk measurable_id
  simp_rw [integral_map (hp _).aemeasurable hg.aestronglyMeasurable] at he
  exact he

end Cut.Profile
end Whittle
