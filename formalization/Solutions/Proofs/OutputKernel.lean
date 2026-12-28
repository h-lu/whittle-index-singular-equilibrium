/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GaussianRange
public import Whittle.Support.Lattice

/-! # The covariance kernel of the threshold output graph -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice
variable {d : ℕ} {C : Cut d} {D : Arm d} {x : V d}

theorem linear_orth {S : Mat d} (hs : S.PosSemidef) :
    (LinearMap.range (linear S))ᗮ = LinearMap.ker (linear S) := by
  ext v
  rw [Submodule.mem_orthogonal,LinearMap.mem_ker]
  constructor
  · intro h
    apply (psd_ker hs).mp
    rw [dot_comm,dot_inner]
    exact h _ (LinearMap.mem_range_self _ v)
  rintro hv _ ⟨y,rfl⟩
  rw [← dot_inner,psd_symm hs,hv,dot_inner,inner_zero_right]

theorem cov_row_kernel (hS : D.Standard) (h : C.Singular D) (hx : linear (C.cov D) x = 0)
    (l j : State d) (hj : 0 < D.P (C.high l) l j) :
    x j = dot (D.row l (C.high l)) x := by
  have he := (psd_ker (h.cov_psd hS.1)).mpr hx
  rw [Cut.cov,linear_sum,dot_sum] at he
  simp only [linear_smul,dot_smul] at he
  have hl := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (h.1.simplex.1 i)
    (psd_quad (hS.1.2 i (C.high i)).cat_psd x))).mp he l (mem_univ _)
  have hz := (psd_ker (hS.1.2 _ _).cat_psd).mp
    ((mul_eq_zero.mp hl).resolve_left (h.1.pos hS.1 hS.2.1 l).ne')
  have hp : 0 < D.row l (C.high l) j := hj
  have ht := cat_apply (D.row l (C.high l)) x j
  rw [hz,PiLp.zero_apply] at ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left hp.ne')

theorem cov_kernel (hS : D.Standard) (h : C.Singular D) :
    linear (C.cov D) x = 0 ↔ ∀ i j, Relation.EqvGen (adjacent C D) i j → x i = x j := by
  constructor
  · intro hx i j he
    induction he with
    | rel i j hij =>
      obtain ⟨l,hi,hj⟩ := hij
      exact (cov_row_kernel hS h hx l i hi).trans (cov_row_kernel hS h hx l j hj).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  intro he
  rw [Cut.cov,linear_sum]
  apply sum_eq_zero
  intro l _
  rw [linear_smul]
  suffices hu : linear (catCov (D.row l (C.high l))) x = 0 by rw [hu,smul_zero]
  ext i
  rw [cat_apply,PiLp.zero_apply]
  let p := D.row l (C.high l)
  have hp : simplex p := hS.1.2 l _
  rcases (hp.1 i).eq_or_lt with hi|hi
  · exact mul_eq_zero_of_left hi.symm _
  suffices hv : dot p x = x i by rw [show dot (D.row l (C.high l)) x = _ from hv,sub_self,mul_zero]
  have ht : ∑ j, p j = 1 := hp.2
  refine (sum_congr (s₁ := univ) (f := fun j => p j * x j) (g := fun j => p j * x i)
    rfl fun j _ => ?_).trans (by rw [← sum_mul,ht,one_mul])
  rcases (hp.1 j).eq_or_lt with hj|hj
  · rw [← hj,zero_mul,zero_mul]
  rw [he j i (.rel _ _ ⟨l,hj,hi⟩)]

theorem row_support (hS : D.Standard) (h : C.Singular D) (l j : State d)
    (hj : 0 < D.P (C.high l) l j) :
    e j - D.row l (C.high l) ∈ LinearMap.range (linear (C.cov D)) := by
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range _),linear_orth (h.cov_psd hS.1),
    Submodule.mem_orthogonal']
  intro x hx
  rw [← dot_inner,dot_comm,dot_sub,dot_e,dot_comm x,cov_row_kernel hS h hx l j hj,sub_self]

end Support.Lattice
end Whittle
