/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Residual
public import Solutions.Proofs.OptimalTails

/-! # Uniform cost cap on exceptional finite actions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Support.BranchData
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ} {i : Branch}
variable (H : BranchData C D ν i)
include H

theorem J_bound (hR : 0 < R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ β, |β| ≤ R → |J C D ν β i| ≤ L := by
  have hc : Continuous (fun β => J C D ν β i) := by
    cases i with
    | priority => exact H.2.1.continuous_JW H.1 H.2.2.2.1 ν
    | optimum =>
      obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
      exact (T.opt_lip H.2.1 H.1 H.2.2.2).continuous
  have hs : (Set.Icc (-R) R).Nonempty := ⟨0,by simp [hR.le]⟩
  obtain ⟨v,_,hv⟩ := isCompact_Icc.exists_isMaxOn hs hc.abs.continuousOn
  exact ⟨_,abs_nonneg _,fun _ hβ => hv (abs_le.mp hβ)⟩

theorem combined_cap (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ b : Budget, window C.q R b → ∀ m, ValidCounts b m →
      |combined C D ν (b.beta C.q) b.t i (C.X b m)| ≤ M/b.t := by
  obtain ⟨A,hA,ha⟩ := H.bias_profile.window hR
  obtain ⟨B,hB,hb⟩ := H.second_growth hR
  refine ⟨A*3+B*3^2,by positivity,?_⟩
  intro b hw m hm
  let x := C.X b m
  have ht := b.t_pos
  have hx : b.t*(1+‖x‖) ≤ 3 := by
    rw [mul_add,mul_one,C.t_norm]
    linarith only [b.t_le_one,hm.simplex.dist H.2.1.1.simplex]
  have hf := (ha (b.beta C.q) hw).bound x
  rw [pow_one,← H.bias_factor _ x (H.2.1.X_mem hm)] at hf
  have hg : growth i ≤ 2 := by cases i <;> decide
  have he := (hb _ hw x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) hg) hB)
  rw [combined,le_div_iff₀ ht]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) ht.le).trans ?_
  rw [abs_mul,abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_right (add_le_add hf (mul_le_mul_of_nonneg_left he ht.le))
    ht.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hx hA,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2) hB]

theorem discrepancy_cap (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ b : Budget, window C.q R b → ∀ m l, Feasible b m l →
      |discrepancyN C D ν i b m l| ≤ M/b.t := by
  obtain ⟨B,hB,hb⟩ := H.combined_cap hR
  obtain ⟨P,hP,hp⟩ := H.J_bound hR
  obtain ⟨Q,hQ,hq⟩ := H.S_bound hR
  refine ⟨‖C.cost D ν‖+B+B+P+Q+1,by positivity,?_⟩
  intro b hw m l hf
  let g := combined C D ν (b.beta C.q) b.t i
  have hu : |dot (C.cost D ν) (C.U b m l)| ≤ ‖C.cost D ν‖/b.t := by
    refine (abs_dot _ _).trans ?_
    rw [le_div_iff₀ b.t_pos,mul_assoc,mul_comm ‖C.U _ _ _‖]
    exact mul_le_of_le_one_right (norm_nonneg _) (C.t_U hf)
  have hy : |PN C D b m l g| ≤ B/b.t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ y : Draws m l, D.drawWeight y * (B/b.t) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul,abs_of_nonneg (Arm.draw_nonneg H.1.1 y)]
        exact mul_le_mul_of_nonneg_left (hb _ hw _ (destinations_valid hf y))
          (Arm.draw_nonneg H.1.1 y)
      _ = _ := by rw [← Finset.sum_mul,Arm.draw_total H.1.1,one_mul]
  have hj := (hp _ hw).trans (le_div_self hP b.t_pos b.t_le_one)
  have hs : |b.t*S C D ν (b.beta C.q) i| ≤ Q/b.t := by
    rw [abs_mul,abs_of_pos b.t_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) b.t_le_one).trans
      ((hq _ hw).trans (le_div_self hQ b.t_pos b.t_le_one))
  have ht := (abs_add_le _ _).trans (add_le_add hu hy)
  have hw' := (abs_sub _ _).trans (add_le_add ht (hb _ hw m hf.1))
  refine ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add hw' hj)) hs)).trans ?_
  simp only [add_div]
  exact le_add_of_nonneg_right (div_nonneg zero_le_one b.t_pos.le)

end Support.BranchData
end Whittle
