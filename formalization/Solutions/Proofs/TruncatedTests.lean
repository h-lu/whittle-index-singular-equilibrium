/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.WeakOperations

/-! # Convergence of continuous tests with uniformly bounded second moments -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

def clipTest (B : ℝ) (y : ℝ) := max (-B) (min y B)

theorem clipTest_bound {B : ℝ} (hB : 0 ≤ B) (y : ℝ) : |clipTest B y| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem clipTest_error {B : ℝ} (hB : 0 < B) (y : ℝ) :
    |y - clipTest B y| ≤ y^2 / B := by
  rw [le_div_iff₀ hB,clipTest]
  rcases le_total y (-B) with h|h
  · rw [max_eq_left ((min_le_left _ _).trans h),abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hB.le]
  rcases le_total y B with h'|h'
  · rw [min_eq_left h',max_eq_right h,sub_self,abs_zero,zero_mul]
    exact sq_nonneg _
  · rw [min_eq_right h',max_eq_right (show -B ≤ B by linarith),abs_of_nonneg (sub_nonneg.mpr h')]
    nlinarith [mul_nonneg (sub_nonneg.mpr h') hB.le]

variable {μ : Measure E} {g : E → ℝ} {B M : ℝ}

theorem int_of_square [IsFiniteMeasure μ] (hg : Continuous g)
    (hi : Integrable (fun x => g x ^ 2) μ) : Integrable g μ := by
  apply ((integrable_const 1).add hi).mono' hg.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change ‖g x‖ ≤ 1 + g x ^ 2
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (g x+1)],by nlinarith [sq_nonneg (g x-1)]⟩

theorem clipped_integral [IsFiniteMeasure μ] (hg : Continuous g)
    (hi : Integrable (fun x => g x ^ 2) μ) (hm : ∫ x, g x ^ 2 ∂μ ≤ M) (hB : 0 < B) :
    dist (∫ x, g x ∂μ) (∫ x, clipTest B (g x) ∂μ) ≤ M/B := by
  have hc : Continuous (fun x => clipTest B (g x)) :=
    continuous_const.max (hg.min continuous_const)
  have hj := int_of_square hg hi
  have hk := bounded_int (μ := μ) hc fun _ => clipTest_bound hB.le _
  rw [dist_eq_norm,← integral_sub hj hk]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hj.sub hk).norm (hi.div_const B) ?_).trans ?_)
  · intro x
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    exact clipTest_error hB _
  · rw [integral_div]
    exact div_le_div_of_nonneg_right hm hB.le

theorem WeakL.integral_of_square {P : ℕ → Measure E} (h : WeakL P μ) (hg : Continuous g)
    (hi : ∀ n, Integrable (fun x => g x ^ 2) (P n))
    (hm : ∀ n, ∫ x, g x ^ 2 ∂P n ≤ M) :
    Tendsto (fun n => ∫ x, g x ∂P n) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have := h.1
  have hp := h.2.1
  have hM := (integral_nonneg (fun x => sq_nonneg (g x))).trans (hm 0)
  obtain ⟨hi',hm'⟩ := weak_lower h (hg.pow 2) (fun _ => sq_nonneg _) hM hi hm
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨T,hT⟩ := exists_gt (M/(ε/3))
  have ht : 0 < T := lt_of_le_of_lt (by positivity) hT
  have he : M/T < ε/3 := (div_lt_iff₀ ht).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hT)
  have hc : Continuous (fun x => clipTest T (g x)) :=
    continuous_const.max (hg.min continuous_const)
  have hw := h.2.2 _ hc ⟨T,fun _ => clipTest_bound ht.le _⟩
  filter_upwards [Metric.tendsto_nhds.mp hw (ε/3) (by positivity)] with n hn
  have ha := clipped_integral hg (hi n) (hm n) ht
  have hb := clipped_integral hg hi' hm' ht
  rw [dist_comm] at hb
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add (ha.trans_lt he) hn) (hb.trans_lt he)).trans_eq (by ring))

end Whittle
