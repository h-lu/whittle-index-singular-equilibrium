/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.AtomLaw
public import Solutions.Proofs.CutGeometry

/-! # Exact first and second moments of a centered categorical vector -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {p : V d}

theorem e_simplex (i : State d) : simplex (e i) := by
  refine ⟨?_,by simp [mass,e_apply]⟩
  intro j
  rw [e_apply]
  split <;> norm_num

theorem simplex.cat_mem (hp : simplex p) (i : State d) : e i - p ∈ tangent d :=
  (e_simplex i).tangent_sub hp

theorem simplex.cat_zero (hp : simplex p) (i : State d) : ∑ k, p k * (e k - p) i = 0 := by
  have ht : ∑ k, p k = 1 := hp.2
  simp [e_apply,mul_sub,sum_sub_distrib,← sum_mul,ht,mul_ite]

theorem simplex.cat_second (hp : simplex p) (i j : State d) :
    ∑ k, p k * ((e k - p) i * (e k - p) j) = catCov p i j := by
  have h (k) : p k * ((e k - p) i * (e k - p) j) =
      (if k = i then p k * (e k - p) j else 0) - p i * (p k * (e k - p) j) := by
    conv_lhs => rw [PiLp.sub_apply,e_apply]
    split <;> ring
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum,hp.cat_zero]
  simp [PiLp.sub_apply,e_apply,catCov,mul_sub,mul_ite]

theorem simplex.cat_psd (hp : simplex p) : (catCov p).PosSemidef := by
  have h : catCov p = ∑ k, p k •
      Matrix.vecMulVec (e k - p).ofLp (e k - p).ofLp := by
    ext i j
    rw [Matrix.sum_apply]
    exact (hp.cat_second i j).symm
  rw [h]
  apply Matrix.posSemidef_sum
  intro i _
  apply Matrix.PosSemidef.smul _ (hp.1 i)
  simpa using Matrix.posSemidef_vecMulVec_self_star (e i - p).ofLp

namespace Draw
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] {w : I → J → ℝ}

theorem Rows.center (hw : Rows w) (f : I → J → ℝ) (hf : ∀ i, ∑ j, w i j * f i j = 0) :
    ∑ y : I → J, joint w y * (∑ i, f i (y i)) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => (product_marginal w hw.total i (f i)).trans (hf i)

theorem Rows.center_pair (hw : Rows w) (f g : I → J → ℝ) (hf : ∀ i, ∑ j, w i j * f i j = 0) :
    ∑ y : I → J, joint w y * ((∑ i, f i (y i)) * ∑ i, g i (y i)) =
      ∑ i, ∑ j, w i j * (f i j * g i j) := by
  simp only [sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm,sum_eq_single_of_mem i hi]
  · exact product_marginal w hw.total i (fun j => f i j * g i j)
  · intro k _ hk
    exact cross (Ne.symm hk) _ _ (hf i)

end Draw
end Whittle
