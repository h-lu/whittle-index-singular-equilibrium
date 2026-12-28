/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GramianIdentity

/-! # Absolute summability and the first noisy observation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ}

theorem hasSum_drop {u : ℕ → ℝ} (h : Summable u) :
    HasSum (fun n => u n - u (n+1)) (u 0) := by
  have ht := h.hasSum.sub ((hasSum_nat_add_iff' 1).mpr h.hasSum)
  simpa only [sum_range_one,sub_sub_cancel] using ht

namespace Cut
variable {D : Arm d} {C : Cut d}

def propagated (C : Cut d) (D : Arm d) (S : Mat d) (n : ℕ) :=
  (D.transition C.high).transpose ^ n * S * D.transition C.high ^ n

theorem power_le (C : Cut d) (hD : D.Stochastic) (n : ℕ) (i j : State d) :
    |(D.transition C.high ^ n) i j| ≤ 1 := by
  let Q := Arm.single hD C.high
  have he : ∑ k, (Q.mat ^ n) i k = 1 := by simpa using Q.powers_const n 1 i
  change |(Q.mat ^ n) i j| ≤ 1
  rw [abs_of_nonneg (Q.powers_nonneg n i j)]
  exact (single_le_sum (fun k _ => Q.powers_nonneg n i k) (mem_univ j)).trans_eq he

theorem Singular.tail_series (h : C.Singular D) (hS : D.Standard) (i j : State d) :
    Summable (fun n : ℕ => C.propagated D (catCov C.p) n i j) := by
  let P := D.transition C.high
  let f := fun k n => (P.transpose ^ n * catCov C.p) i k * (P ^ n) k j
  suffices hh : ∀ k, Summable (f k) by
    exact summable_sum (s := univ) (fun k _ => hh k)
  intro k
  refine (C.norm_series hS (cat_mem h.1.simplex (e k))).of_norm_bounded ?_
  intro n
  have he : (P.transpose ^ n * catCov C.p) i k =
      (C.A D ^ n) (linear (catCov C.p) (e k)) i := by
    rw [mat_entry (P.transpose ^ n * catCov C.p) i k,linear_mul,linear_pow]
    rfl
  rw [Real.norm_eq_abs]
  unfold f
  rw [abs_mul,he]
  exact (mul_le_of_le_one_right (abs_nonneg _) (C.power_le hS.1 n k j)).trans (abs_coord _ _)

theorem Singular.telescoping (h : C.Singular D) (n : ℕ) :
    C.propagated D (C.cov D) n =
      C.propagated D (catCov C.p) n - C.propagated D (catCov C.p) (n+1) := by
  simp only [propagated,h.gramian_eq,mul_sub,sub_mul]
  rw [pow_succ,pow_succ' (D.transition C.high)]
  simp only [mul_assoc]

theorem Singular.gramian_sum (h : C.Singular D) (hS : D.Standard) :
    HasSum (C.propagated D (C.cov D)) (catCov C.p) := by
  apply mat_hasSum
  intro i j
  simp_rw [h.telescoping,Matrix.sub_apply]
  exact (show C.propagated D (catCov C.p) 0 i j = catCov C.p i j by
    simp [propagated]) ▸ hasSum_drop (h.tail_series hS i j)

theorem propagated_test (C : Cut d) (D : Arm d) (n : ℕ) (x : V d) :
    dot C.H (linear (C.propagated D (C.cov D) n) x) =
      dot C.H ((C.A D ^ n) (linear (C.cov D) (linear (D.transition C.high ^ n) x))) := by
  rw [propagated,linear_mul,linear_mul,linear_pow]
  rfl

theorem Singular.first_observation (h : C.Singular D) (hS : D.Standard) :
    ∃ n : ℕ, IsLeast {k : ℕ |
      ∃ z ∈ LinearMap.range (linear (C.cov D)), dot C.H ((C.A D ^ k) z) ≠ 0} n := by
  classical
  let P := fun k => ∃ z ∈ LinearMap.range (linear (C.cov D)), dot C.H ((C.A D ^ k) z) ≠ 0
  suffices hp : ∃ n : ℕ, P n from
    ⟨Nat.find hp,Nat.find_spec hp,fun _ he => Nat.find_min' hp he⟩
  by_contra! hn
  have ht (n) : dot C.H (linear (C.propagated D (C.cov D) n) C.H) = 0 := by
    rw [propagated_test]
    exact not_not.mp (fun he => hn n ⟨_,⟨_,rfl⟩,he⟩)
  have hc : Continuous (fun S : Mat d => dot C.H (linear S C.H)) := by
    simp only [dot,linear_apply]
    fun_prop
  have he := (hc.tendsto _).comp (h.gramian_sum hS).tendsto_sum_nat
  simp only [Function.comp_def,linear_sum,dot_sum,ht,sum_const_zero,h.sigma_H] at he
  exact (mul_pos h.1.1 (sub_pos.mpr h.1.2.1)).ne
    (tendsto_nhds_unique tendsto_const_nhds he)

end Cut
end Whittle
