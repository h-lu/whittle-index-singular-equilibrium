/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Hinge

/-! # Covariance of the categorical innovation as a discrete Lyapunov difference -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ}

theorem mat_hasSum {g : ℕ → Mat d} {S : Mat d}
    (h : ∀ i j, HasSum (fun n => g n i j) (S i j)) : HasSum g S := by
  exact Pi.hasSum.mpr (fun i => Pi.hasSum.mpr (h i))

theorem mat_entry (S : Mat d) (i j) : S i j = linear S (e j) i := by
  simp [linear_apply,e_apply,mul_ite]

theorem cat_cross (P : Mat d) (p : V d) (i j) :
    (P.transpose * catCov p * P) i j =
      (∑ k, p k * (P k i * P k j)) -
        linear P.transpose p i * linear P.transpose p j := by
  have h (k) : (P.transpose * catCov p) i k =
      p k * P k i - linear P.transpose p i * p k := by
    rw [Matrix.mul_apply,linear_transpose_apply]
    simp only [catCov,Matrix.transpose_apply,Matrix.of_apply,mul_sub,mul_ite,
      mul_zero,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,sum_mul]
    rw [mul_comm (P k i)]
    congr 1
    apply sum_congr rfl
    intro u _
    ring
  rw [Matrix.mul_apply]
  simp only [h,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
  rw [linear_transpose_apply,linear_transpose_apply]

namespace Cut
variable {D : Arm d} {C : Cut d}

theorem Singular.stationary_mass (h : C.Singular D) (i) :
    ∑ k, C.p k * D.P (C.high k) k i = C.p i := by rw [← A_apply,h.A]

theorem Singular.gramian_eq (h : C.Singular D) :
    C.cov D = catCov C.p -
      (D.transition C.high).transpose * catCov C.p * D.transition C.high := by
  ext i j
  have ha : linear (D.transition C.high).transpose C.p = C.p := h.A
  rw [Matrix.sub_apply,cat_cross,ha,cov,Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,catCov,Matrix.of_apply,Arm.row_apply,
    Arm.transition_apply,mul_sub,mul_ite,mul_zero,sum_sub_distrib]
  have ht : ∑ k, (if i = j then C.p k * D.P (C.high k) k i else 0) =
      if i = j then C.p i else 0 := by
    by_cases he : i = j <;> simp [he,h.stationary_mass]
  rw [ht]
  ring

theorem Singular.sigma_H (h : C.Singular D) :
    dot C.H (linear (catCov C.p) C.H) = C.q * (1-C.q) := by
  have he (i) : C.H i * (C.p i * (C.H i - dot C.p C.H)) =
      C.H i * C.p i * (1-C.q) := by
    rw [dot_comm C.p,h.H]
    cases hi : C.high i <;> simp [Cut.H,bit,hi]
  have ht : ∑ i, C.H i * C.p i = C.q := h.H
  rw [dot]
  simp_rw [cat_apply,he]
  rw [← sum_mul,ht]

end Cut
end Whittle
