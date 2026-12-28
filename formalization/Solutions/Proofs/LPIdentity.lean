/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OccupationLP
public import Solutions.Proofs.Prices

/-! # Stationary LP residuals and exact dual upper bounds -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Arm
variable {d : ℕ} {D : Arm d} {α β : ℝ} {z y : Occupation d}

theorem feasibleLP.flow (hz : D.feasibleLP α z) (h : V d) :
    ∑ i, ∑ a, z i a * dot (D.row i a) h = ∑ i, ∑ a, z i a * h i := by
  conv_rhs =>
    simp only [← sum_mul]
    rw [show (∑ i, (∑ a, z i a) * h i) =
        ∑ j, (∑ i, ∑ a, z i a * D.P a i j) * h j from
      sum_congr rfl fun j _ => congrArg (· * h j) (hz.2.1 j)]
    simp only [sum_mul]
    rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    simp only [dot,mul_sum,row_apply, mul_assoc]
    rw [sum_comm]

theorem feasibleLP.bit_sum (hz : D.feasibleLP α z) :
    ∑ i, ∑ a, z i a * bit a = α := by
  simpa [Fintype.sum_bool,bit] using hz.2.2.2

theorem feasibleLP.residual (hz : D.feasibleLP α z) (ν : ℝ) :
    ∑ i, ∑ a, z i a * D.slack ν i a = (D.gh ν).1 + ν * α - D.payoffLP z := by
  have ht : ∑ i, ∑ a, z i a * (D.gh ν).1 = (D.gh ν).1 := by
    rw [show (∑ i, ∑ a, z i a * (D.gh ν).1) = (∑ i, ∑ a, z i a) * (D.gh ν).1 by
      simp only [sum_mul],hz.2.2.1,one_mul]
  have hb : ∑ i, ∑ a, z i a * (ν * bit a) = ν * α := by
    rw [← hz.bit_sum]
    simp only [mul_sum,mul_left_comm]
  simp only [slack,charged,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,
    payoffLP,ht,hb,hz.flow]
  ring

theorem feasibleLP.upper (hz : D.feasibleLP α z) (hD : D.Stochastic) (hR : D.Recurrent)
    (ν : ℝ) : D.payoffLP z ≤ (D.gh ν).1 + ν * α := by
  rw [← sub_nonneg,← hz.residual ν]
  exact sum_nonneg fun i _ => sum_nonneg fun a _ =>
    mul_nonneg (hz.1 i a) (slack_nonneg hD hR ν _ _)

theorem feasibleLP.zero_slack (hz : D.feasibleLP α z) (hD : D.Stochastic) (hR : D.Recurrent)
    (ν : ℝ) : D.payoffLP z = (D.gh ν).1 + ν * α ↔
      ∀ i a, 0 < z i a → D.slack ν i a = 0 := by
  have hp (i a) := mul_nonneg (hz.1 i a) (slack_nonneg hD hR ν i a)
  rw [eq_comm,← sub_eq_zero,← hz.residual ν,
    sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun a _ => hp i a))]
  constructor
  · intro h i a ha
    have he := (sum_eq_zero_iff_of_nonneg (fun b _ => hp i b)).mp (h i (mem_univ i)) a
      (mem_univ a)
    exact (mul_eq_zero.mp he).resolve_left ha.ne'
  · intro h i _
    apply sum_eq_zero
    intro a _
    rcases (hz.1 i a).eq_or_lt with ha|ha
    · rw [← ha,zero_mul]
    · rw [h i a ha,mul_zero]

theorem dual_optimum (hD : D.Stochastic) (hR : D.Recurrent) (hz : D.feasibleLP α z)
    (ν : ℝ) (he : D.payoffLP z = (D.gh ν).1 + ν * α) :
    D.payoffLP z = D.relaxed α ∧ D.relaxed α = (D.gh ν).1 + ν * α := by
  have h : D.relaxed α = (D.gh ν).1 + ν * α := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨z,hz,he⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact feasibleLP.upper hy hD hR ν
  exact ⟨he.trans h.symm,h⟩

theorem feasibleLP.combo (hz : D.feasibleLP α z) (hy : D.feasibleLP β y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) :
    D.feasibleLP (s*α+t*β) (s • z + t • y) := by
  refine ⟨fun i a => add_nonneg (mul_nonneg hs (hz.1 i a)) (mul_nonneg ht (hy.1 i a)),
    fun i => ?_,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      sum_add_distrib, ← mul_sum]
    rw [hz.2.1 i,hy.2.1 i]
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
      hz.2.2.1,hy.2.2.1,mul_one,hst]
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
      hz.2.2.2,hy.2.2.2]

theorem payoff_combo (D : Arm d) (z y : Occupation d) (s t : ℝ) :
    D.payoffLP (s • z + t • y) = s * D.payoffLP z + t * D.payoffLP y := by
  simp only [payoffLP,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    sum_add_distrib, ← mul_sum]

end Arm
end Whittle
