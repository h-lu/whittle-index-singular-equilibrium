/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PositiveUpdate

/-! # Lifting every changed categorical direction on the observable subspace -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Finset Whittle.Fourier
namespace Trial
variable {d : ℕ} {C : Cut d} {D : Arm d}

def outer (x : V d) : Mat d := Matrix.vecMulVec x.ofLp x.ofLp

theorem outer_quad (x y : V d) : quad (outer x) y = (dot y x)^2 := by
  have he : linear (outer x) y = dot x y • x := by
    ext i
    simp only [linear_apply,outer,Matrix.vecMulVec_apply,PiLp.smul_apply,smul_eq_mul,
      dot,mul_assoc,← mul_sum]
    exact mul_comm _ _
  rw [quad,he,dot_smul,dot_comm x,sq]

theorem outer_psd (x : V d) : (outer x).PosSemidef := by
  simpa [outer] using Matrix.posSemidef_vecMulVec_self_star x.ofLp

theorem lift_row (h : C.Singular D) (hD : D.Stochastic) (hr : C.Rank D) {p : V d}
    (hp : simplex p) : ∃ T : Mat d, T.PosSemidef ∧
      ∀ x, quad T (root C D (C.proj D x)) = quad (catCov p) (C.proj D x) := by
  choose u hu using fun j => hr _ (C.proj_mem D (e j-p))
  let w := fun j => root C D (u j)
  have he (j) (x : V d) :
      dot (root C D (C.proj D x)) (w j) = dot (C.proj D x) (e j-p) := by
    unfold w root
    rw [psd_symm (sqrt_psd _),linear_sqrt_sq (h.cov_psd hD),C.proj_dot,hu j,C.proj_dot]
  refine ⟨∑ j, p j • outer (w j),
    Matrix.posSemidef_sum _ (fun j _ => (outer_psd _).smul (hp.1 _)),?_⟩
  intro x
  have ht : catCov p = ∑ j, p j • outer (e j-p) := by
    ext i k
    rw [Matrix.sum_apply]
    exact (hp.cat_second i k).symm
  rw [ht]
  simp only [quad,linear_sum,dot_sum]
  apply sum_congr rfl
  intro j _
  change quad _ _ = quad _ _
  rw [quad_smul,quad_smul,outer_quad,outer_quad,he]

theorem lift_bound (h : C.Singular D) (hD : D.Stochastic) (hr : C.Rank D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ b m l, ∃ T : Mat d, T.PosSemidef ∧
      (∀ z, ‖linear T z‖ ≤ K*b.t*size (C.X b m) (C.U b m l)*‖z‖) ∧
      ∀ x, quad (1+T) (root C D (C.proj D x)) =
        quad (enlarged C D b m l) (C.proj D x) := by
  choose L hl hv using fun i => lift_row h hD hr (hD.2 i (!C.high i))
  choose B hb ht using fun i => linear_bound (linear (L i))
  refine ⟨∑ i, B i,sum_nonneg fun i _ => hb i,?_⟩
  intro b m l
  let r := fun i => fraction b (m,l) i (!C.high i)
  have hn (i) : 0 ≤ r i := fraction_pos _ _ _ _ _
  refine ⟨∑ i, r i • L i,Matrix.posSemidef_sum _ (fun i _ => (hl i).smul (hn i)),?_,?_⟩
  · intro z
    rw [linear_sum,sum_mul,sum_mul,sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [linear_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn i)]
    exact (mul_le_mul (fraction_small C b m l i) (ht i z) (norm_nonneg _)
      ((hn i).trans (fraction_small C b m l i))).trans_eq (by ring)
  · intro x
    rw [quad,linear_add,dot_add,linear_one,enlarged,quad,linear_add,dot_add,sigma]
    congr 1
    · exact quad_root (h.cov_psd hD) _
    simp only [linear_sum,dot_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [linear_smul,dot_smul,rowCov,linear_smul,dot_smul]
    exact congrArg (r i * ·) (hv i x)

end Trial
end Whittle
