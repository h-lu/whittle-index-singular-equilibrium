/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Projection

/-! # Quadratic forms of covariance matrices and strict positivity on the tangent space -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {S : Mat d} {x p : V d}

theorem mat_quad (S : Mat d) (x : V d) :
    dot x (linear S x) = star x.ofLp ⬝ᵥ (S.mulVec x.ofLp) := by
  simp only [star_trivial,dot,linear_apply,Matrix.mulVec,dotProduct]

theorem psd_quad (hs : S.PosSemidef) (x : V d) : 0 ≤ dot x (linear S x) := by
  rw [mat_quad]
  exact hs.dotProduct_mulVec_nonneg _

theorem psd_ker (hs : S.PosSemidef) : dot x (linear S x) = 0 ↔ linear S x = 0 := by
  rw [mat_quad,hs.dotProduct_mulVec_zero_iff]
  constructor
  · intro h
    ext i
    exact congrFun h i
  · intro h
    exact congrArg (fun v : V d => v.ofLp) h

theorem linear_transpose_dot (S : Mat d) (x y : V d) :
    dot (linear S.transpose x) y = dot x (linear S y) := by
  simp only [dot,linear_transpose_apply]
  simp only [linear_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem psd_symm (hs : S.PosSemidef) (x y : V d) :
    dot (linear S x) y = dot x (linear S y) := by
  have h : S.transpose = S := by simpa using hs.isHermitian.eq
  exact (congrArg (fun T => dot (linear T x) y) h.symm).trans (linear_transpose_dot _ _ _)

theorem linear_add (T S : Mat d) (v : V d) :
    linear (T+S) v = linear T v + linear S v := by
  ext i
  simp [linear_apply,add_mul,sum_add_distrib]

theorem linear_sub (T S : Mat d) (v : V d) :
    linear (T-S) v = linear T v - linear S v := by
  ext i
  simp [linear_apply,sub_mul,sum_sub_distrib]

theorem linear_mul (T S : Mat d) (v : V d) :
    linear (T*S) v = linear T (linear S v) := by
  ext i
  simp only [linear_apply,Matrix.mul_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem linear_pow (T : Mat d) (n : ℕ) : linear (T^n) = linear T ^ n := by
  induction n with
  | zero =>
    ext v i
    simp [linear_apply,Matrix.one_apply,ite_mul]
  | succ n ih =>
    ext v i
    rw [pow_succ,pow_succ,linear_mul,ih,mul_apply_eq_comp]

theorem linear_sum {I : Type*} (s : Finset I) (T : I → Mat d) (v : V d) :
    linear (∑ i ∈ s, T i) v = ∑ i ∈ s, linear (T i) v := by
  ext j
  simp only [linear_apply,Matrix.sum_apply,vsum_apply,sum_mul]
  rw [sum_comm]

theorem linear_smul (c : ℝ) (T : Mat d) (v : V d) :
    linear (c • T) v = c • linear T v := by
  ext j
  simp [linear_apply,Matrix.smul_apply,mul_sum,mul_assoc]

theorem cat_apply (p x : V d) (i) :
    linear (catCov p) x i = p i * (x i - dot p x) := by
  simp [linear_apply,catCov,dot,sub_mul,ite_mul,sum_sub_distrib,mul_sum,mul_sub,mul_assoc]

theorem cat_mem (hp : simplex p) (x : V d) : linear (catCov p) x ∈ tangent d := by
  have ht : ∑ i, p i = 1 := hp.2
  simp only [mem_tangent,mass,cat_apply,mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul]
  exact sub_self _

theorem cat_positive (hp : simplex p) (hh : ∀ i, 0 < p i) (hx : x ∈ tangent d) (hne : x ≠ 0) :
    0 < dot x (linear (catCov p) x) := by
  refine (psd_quad hp.cat_psd _).lt_of_ne (fun he => hne ?_)
  have hz := (psd_ker hp.cat_psd).mp he.symm
  have hi (i) : x i = dot p x := by
    have ht := cat_apply p x i
    rw [hz,PiLp.zero_apply] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left (hh i).ne')
  have ht := (mem_tangent _).mp hx
  simp only [mass,hi,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hd : (0:ℝ) < d := by exact_mod_cast hp.dimension
  ext i
  exact (hi i).trans ((mul_eq_zero.mp ht).resolve_left hd.ne')

end Whittle
