/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OutputKernel

/-! # One representative in each output component and the nonroot basis -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice
variable {d k : ℕ} {C : Cut d} {D : Arm d} {R : Roots d k}

theorem choose_roots (C : Cut d) (D : Arm d) : ∃ k, ∃ R : Roots d k, R.Valid C D := by
  classical
  let s := Relation.EqvGen.setoid (adjacent C D)
  let r := fun i => (Quotient.mk s i).out
  have he (i) : Quotient.mk s (r i) = Quotient.mk s i := Quotient.out_eq _
  let U := {i : State d // r i ≠ i}
  let e := (Fintype.equivFin U).symm
  refine ⟨Fintype.card U,⟨r,fun j => (e j).val⟩,fun i => congrArg Quotient.out (he i),
    ?_,fun _ _ h => e.injective (Subtype.ext h),?_⟩
  · intro i j
    constructor
    · intro h
      have hh : Quotient.mk s i = Quotient.mk s j :=
        (he i).symm.trans ((congrArg (Quotient.mk s) h).trans (he j))
      exact Quotient.exact hh
    intro h
    exact congrArg Quotient.out (Quotient.sound (s := s) h)
  · ext i
    constructor
    · rintro ⟨j,rfl⟩
      exact (e j).property
    intro hi
    exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩

namespace Roots

def readMap (R : Roots d k) : V d →L[ℝ] V k :=
  LinearMap.toContinuousLinearMap
    { toFun := R.coordinates
      map_add' := fun _ _ => by ext; simp [coordinates]
      map_smul' := fun _ _ => by ext; simp [coordinates] }

def writeMap (R : Roots d k) : V k →L[ℝ] V d :=
  LinearMap.toContinuousLinearMap
    { toFun := R.lift
      map_add' := fun _ _ => by simp only [lift,PiLp.add_apply,add_smul,sum_add_distrib]
      map_smul' := fun _ _ => by simp only [lift,RingHom.id_apply,PiLp.smul_apply,smul_eq_mul,
        smul_sum,smul_smul] }

theorem read_apply (R : Roots d k) (x : V d) (j) : R.readMap x j = x (R.vertex j) := rfl

theorem write_apply (R : Roots d k) (z : V k) : R.writeMap z = R.lift z := rfl

theorem lift_e (R : Roots d k) (j) : R.lift (e j) = e (R.vertex j) - e (R.root (R.vertex j)) := by
  simp [lift,e_apply,ite_smul]

namespace Valid
variable (hR : R.Valid C D)
include hR

theorem nonroot (j) : R.root (R.vertex j) ≠ R.vertex j :=
  (show R.vertex j ∈ {i | R.root i ≠ i} by rw [← hR.2.2.2]; exact ⟨j,rfl⟩)

theorem root_ne (i j) : R.root i ≠ R.vertex j := by
  intro h
  exact hR.nonroot j (by rw [← h,hR.1])

theorem left (z : V k) : R.coordinates (R.lift z) = z := by
  ext j
  change (R.lift z) (R.vertex j) = z j
  simp only [lift,vsum_apply,PiLp.smul_apply,smul_eq_mul,PiLp.sub_apply,e_apply,hR.root_ne,
    ↓reduceIte,sub_zero,hR.2.2.1.eq_iff]
  simp

theorem lift_orth (x : V d) :
    x ∈ (LinearMap.range R.writeMap.toLinearMap)ᗮ ↔
      ∀ i j, Relation.EqvGen (adjacent C D) i j → x i = x j := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro hx
    have h (i) : x i = x (R.root i) := by
      by_cases hi : R.root i = i
      · rw [hi]
      obtain ⟨j,rfl⟩ := (show i ∈ Set.range R.vertex by rw [hR.2.2.2]; exact hi)
      have he := hx _ (LinearMap.mem_range_self R.writeMap.toLinearMap (e j))
      change inner ℝ x (R.lift (e j)) = 0 at he
      rw [← dot_inner,R.lift_e,dot_sub,dot_e,dot_e] at he
      exact sub_eq_zero.mp he
    intro i j hij
    exact (h i).trans (((hR.2.1 _ _).mpr hij) ▸ (h j).symm)
  rintro hx _ ⟨z,rfl⟩
  change inner ℝ x (R.lift z) = 0
  rw [← dot_inner,lift,dot_sum]
  apply sum_eq_zero
  intro j _
  rw [dot_smul,dot_sub,dot_e,dot_e,hx (R.vertex j) (R.root (R.vertex j))
    ((hR.2.1 _ _).mp (hR.1 _).symm),sub_self,mul_zero]

end Valid
end Roots
end Support.Lattice
end Whittle
