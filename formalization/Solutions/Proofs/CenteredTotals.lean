/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CategoryMoments

/-! # Weighted independent categorical sums with their matrix covariance -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Draw
variable {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

def table (p : I → V d) := fun i => (p i).ofLp
def centered (p : I → V d) (a : I → ℝ) (y : I → State d) :=
  ∑ i, a i • (e (y i) - p i)

def dispersion (p : I → V d) (a : I → ℝ) := ∑ i, (a i)^2 • catCov (p i)

variable {p : I → V d}

omit [Fintype I] [DecidableEq I] in
theorem table_rows (hp : ∀ i, simplex (p i)) : Rows (table p) :=
  ⟨fun i => (hp i).1,fun i => (hp i).2⟩

omit [DecidableEq I] in
theorem dispersion_psd (hp : ∀ i, simplex (p i)) (a : I → ℝ) :
    (dispersion p a).PosSemidef :=
  Matrix.posSemidef_sum _ (fun i _ => (hp i).cat_psd.smul (sq_nonneg (a i)))

omit [DecidableEq I] in
theorem centered_mem (hp : ∀ i, simplex (p i)) (a : I → ℝ) (y) :
    centered p a y ∈ tangent d :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ((hp i).cat_mem (y i)))

def coord (p : I → V d) (a : I → ℝ) (k : State d) (i : I) (j : State d) :=
  a i * (e j - p i) k

omit [DecidableEq I] in
theorem centered_coord (p : I → V d) (a : I → ℝ) (k : State d) (y) :
    centered p a y k = ∑ i, coord p a k i (y i) := by
  simp only [centered,vsum_apply,PiLp.smul_apply,smul_eq_mul,coord]

omit [Fintype I] [DecidableEq I] in
theorem coord_zero (hp : ∀ i, simplex (p i)) (a : I → ℝ) (k : State d) (i) :
    ∑ j, table p i j * coord p a k i j = 0 := by
  simp only [coord,table,mul_left_comm ((p i) _) (a i),← mul_sum,(hp i).cat_zero,mul_zero]

theorem weighted_cov (hp : ∀ i, simplex (p i)) (a : I → ℝ) :
    centeredCov (atoms (joint (table p)) (centered p a)) (dispersion p a) := by
  have ht := table_rows hp
  refine ⟨atoms.prob ht.pos ht.sum _,atoms.ae (centered_mem hp a) _,
    atoms.integrable _ _ _,?_,?_⟩
  · rw [atoms.integral ht.pos]
    ext k
    simp only [vsum_apply,PiLp.smul_apply,smul_eq_mul,centered_coord,PiLp.zero_apply]
    exact ht.center (coord p a k) (coord_zero hp a k)
  · intro k l
    rw [atoms.integral ht.pos]
    simp only [smul_eq_mul,centered_coord]
    rw [ht.center_pair (coord p a k) (coord p a l) (coord_zero hp a k),dispersion,
      Matrix.sum_apply]
    apply sum_congr rfl
    intro i _
    rw [Matrix.smul_apply,smul_eq_mul,← (hp i).cat_second,mul_sum]
    apply sum_congr rfl
    intro j _
    unfold coord table
    ring

end Draw
end Whittle
