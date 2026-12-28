/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CumulantArrays

/-! # A uniform quadratic bound on the second-order derivative coefficients -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice.Terms
variable {d k n m : ℕ} {M : ℝ} (R : Roots d k) (C : Cut d) (D : Arm d)

theorem join_bound (a : Terms k n) (b : Terms k m) :
    ‖join a b‖ ≤ ‖a‖*‖b‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro w
  rw [join,norm_mul]
  exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)

theorem half_join (a : Terms k n) (b : Terms k m) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖(2:ℝ)⁻¹ • join a b‖ ≤ M^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),sq]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
    ((join_bound a b).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)))

theorem pack_bound (a : Terms k 2) (b c : Terms k 3) (e : Terms k 4)
    (hM : 1 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hc : ‖c‖ ≤ M) (he : ‖e‖ ≤ M)
    (j) (w) : |pack a b c e j w| ≤ 2*M^2 := by
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ w).trans ?_
  have ht : M ≤ M^2 := le_self_pow₀ hM (by decide)
  have hp : M^2 ≤ 2*M^2 := by linarith [sq_nonneg M]
  fin_cases j
  · exact (norm_zero (E := Terms k 0)).trans_le (by positivity)
  · exact (norm_zero (E := Terms k 1)).trans_le (by positivity)
  · exact (norm_zero (E := Terms k 2)).trans_le (by positivity)
  · exact hc.trans (ht.trans hp)
  · exact (norm_add_le e ((2:ℝ)⁻¹ • join a a)).trans
      ((add_le_add (he.trans ht) (half_join a a ha ha)).trans_eq (two_mul _).symm)
  · exact (join_bound a b).trans
      ((mul_le_mul ha hb (norm_nonneg _) (by linarith)).trans ((sq M).symm.trans_le hp))
  · exact (half_join b b hb hb).trans hp

def cost (C : Cut d) (D : Arm d) (A : V d → Terms k n) := ∑ i, ‖A (rowP C D i)‖

theorem mix_bound (A : V d → Terms k n) (x u : V d) :
    ‖mix C D A (x-u)‖ ≤ cost C D A * size x u := by
  unfold mix cost
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,PiLp.sub_apply,mul_comm]
  exact mul_le_mul_of_nonneg_left (sub_size x u i) (norm_nonneg _)

theorem second_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ x u j w, |second R C D (x-u) j w| ≤ M*size x u^2 := by
  let A := cost C D (two R)
  let B := ‖mix C D (three R) C.p‖
  let E := cost C D (three R)
  let F := ‖mix C D (four R) C.p‖
  have ha : 0 ≤ A := sum_nonneg fun _ _ => norm_nonneg _
  have hb : 0 ≤ B := norm_nonneg _
  have he : 0 ≤ E := sum_nonneg fun _ _ => norm_nonneg _
  have hf : 0 ≤ F := norm_nonneg _
  let L := 1+A+B+E+F
  have hl : 1 ≤ L := by unfold L; linarith
  refine ⟨2*L^2,by have : 0 < L := by linarith
                   positivity,?_⟩
  intro x u j w
  have hs := size_one x u
  have hm := size_pos x u
  have h₁ : L ≤ L*size x u := le_mul_of_one_le_right (by linarith) hs
  rw [mul_assoc,← mul_pow]
  apply pack_bound _ _ _ _ (hl.trans h₁)
  · exact (mix_bound C D _ x u).trans
      (mul_le_mul_of_nonneg_right (show A ≤ L by unfold L; linarith) hm.le)
  · exact (show B ≤ L by unfold L; linarith).trans h₁
  · exact (mix_bound C D _ x u).trans
      (mul_le_mul_of_nonneg_right (show E ≤ L by unfold L; linarith) hm.le)
  · exact (show F ≤ L by unfold L; linarith).trans h₁

end Support.Lattice.Terms
end Whittle
