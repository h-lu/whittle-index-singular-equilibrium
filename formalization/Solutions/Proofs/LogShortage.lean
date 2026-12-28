/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogForcing
public import Solutions.Proofs.StepDistance

/-! # Uniform root-N shortage under arbitrary hard-quota moves -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Real Draw Support Support.Logarithmic Concentration
namespace LogArm
variable {b : Budget}

theorem shortage_step (x : Pop 4 b) (a : Move b) (y : Pop 4 b) :
    shortage (comp y) = shortage (center arm x a) + b.t * noise (rows x a) univ y 0 := by
  rw [noise_id,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,xy_zero,xy_zero,
    mul_inv_cancel_left₀ b.t_pos.ne']
  ring

theorem short_likely (x : Pop 4 b) (a : Move b)
    (s : ℝ) (hs : |s| = 1) (ht : 0 ≤ s * shortage (center arm x a))
    (y : Pop 4 b) (hy : ‖noise (rows x a) univ y - vec ![s,0]‖ < 1/2) :
    b.t/2 ≤ |shortage (comp y)| := by
  let z := noise (rows x a) univ y
  have he := (abs_coord (z - vec ![s,0]) 0).trans hy.le
  change |z 0 - s| ≤ 1/2 at he
  have h : 1/2 ≤ s * z 0 := by
    rcases le_total 0 s with h|h
    · rw [abs_of_nonneg h] at hs
      rw [hs] at he ⊢
      linarith [(abs_le.mp he).1]
    rw [abs_of_nonpos h] at hs
    have h' : s = -1 := by linarith
    rw [h'] at he ⊢
    linarith [(abs_le.mp he).2]
  rw [← one_mul |shortage (comp y)|,← hs,← abs_mul]
  apply le_abs.mpr
  left
  rw [shortage_step]
  change _ ≤ s * (_ + _ * z 0)
  linarith [mul_le_mul_of_nonneg_left h b.t_pos.le]

theorem large_shortage :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → ∀ (x : Pop 4 b) (a : Move b),
      c*b.t ≤ ∑ y, arm.step x a y * |shortage (comp y)| := by
  obtain ⟨c,hc,n₀,H⟩ := noise_small (1/2) 1 (by norm_num) (by norm_num)
  refine ⟨c/2,by positivity,n₀,?_⟩
  intro b hn x a
  have hs : ∃ s : ℝ, |s| = 1 ∧ 0 ≤ s * shortage (center arm x a) := by
    rcases le_total 0 (shortage (center arm x a)) with ht|ht
    · exact ⟨1,by simp,by simpa⟩
    exact ⟨-1,by simp,by simpa⟩
  obtain ⟨s,hs,ht⟩ := hs
  have hz : ‖vec ![s,0]‖ ≤ 1 :=
    (norm_le_l1 _).trans (by simp [Fin.sum_univ_two,hs])
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact lower (Arm.step_nonneg stochastic x a) (div_nonneg b.t_pos.le (by norm_num))
    (fun _ => abs_nonneg _) (H b hn x a _ hz) (short_likely x a s hs ht)

theorem all_shortage :
    ∃ c : ℝ, 0 < c ∧ ∀ b : Budget, ∀ (x : Pop 4 b) (a : Move b),
      c*b.t ≤ ∑ y, arm.step x a y * |shortage (comp y)| := by
  obtain ⟨c,hc,n₀,H⟩ := large_shortage
  have hε := ε_pos
  have hq : 0 < 1 - cut.q := sub_pos.mpr q_lt
  refine ⟨min c (ε^n₀ * (1-cut.q)),by positivity,?_⟩
  intro b x a
  rcases le_total n₀ b.N with h|h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) b.t_pos.le).trans (H b h x a)
  let y : Pop 4 b := fun _ => 0
  have hy : |shortage (comp y)| = 1-cut.q := by
    simp [shortage,comp,proportions,counts,y,b.N_real.ne',abs_of_neg (sub_neg.mpr q_lt)]
  have hp : ε^n₀ ≤ arm.step x a y := by
    refine (pow_le_pow_of_le_one hε.le (by norm_num [ε]) h).trans ?_
    refine le_trans ?_ (prod_le_prod₀ (s := univ) (f := fun _ : Fin b.N => ε)
      (fun _ _ => hε.le) (fun i _ => row_min (act a i) (x i) (y i)))
    simp
  refine le_trans ?_ (single_le_sum (f := fun u => arm.step x a u * |shortage (comp u)|)
    (fun u _ => mul_nonneg (Arm.step_nonneg stochastic x a u) (abs_nonneg _)) (mem_univ y))
  rw [hy]
  exact (mul_le_of_le_one_right (by positivity) b.t_le_one).trans
    ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right hp hq.le))

end LogArm
end Whittle
