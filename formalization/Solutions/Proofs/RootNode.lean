/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RootSpace
public import Solutions.Proofs.TrialParts

/-! # Almost sure membership in the translated lattice before projection -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d k : ℕ} {C : Cut d} {D : Arm d} {m l : Counts d}

theorem atoms.ae_pos {I E : Type*} [Fintype I] [MeasurableSpace E] [MeasurableSingletonClass E]
    {P : E → Prop} {f : I → E} {w : I → ℝ} (h : ∀ i, 0 < w i → P (f i)) :
    ∀ᵐ x ∂atoms w f, P x := by
  rw [ae_iff,atoms,Measure.sum_apply_of_countable]
  apply tsum_eq_zero_iff.mpr
  intro i
  rw [smul_apply]
  by_cases hp : 0 < w i
  · rw [Measure.dirac_apply,Set.indicator_of_notMem
      (show f i ∉ {x | ¬P x} from not_not.mpr (h i hp)),smul_zero]
  rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hp),zero_smul]

theorem Arm.draw_factor (hD : D.Stochastic) {y : Draws m l} (hy : 0 < D.drawWeight y)
    (i : State d) (a : Bool) (r : Fin (groupSize m l i a)) : 0 < D.P a i (y i a r) := by
  refine lt_of_le_of_ne ((hD.2 i a).1 _) fun h => hy.ne ?_
  symm
  apply prod_eq_zero (mem_univ i)
  apply prod_eq_zero (mem_univ a)
  exact prod_eq_zero (mem_univ r) h.symm

theorem Trial.part_range (hS : D.Standard) (h : C.Singular D) (b : Budget) (m l : Counts d) :
    ∀ᵐ z ∂partLaw C D b m l false, z ∈ LinearMap.range (linear (C.cov D)) := by
  apply atoms.ae_pos (w := D.drawWeight) (f := fun y : Draws m l => part C D b false y)
  intro y hy
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
    Submodule.sum_mem _ fun r _ => Lattice.row_support hS h i _ (Arm.draw_factor hS.1 hy i _ r))

namespace Support.Lattice.Roots

def nodeCount (R : Roots d k) (C : Cut d) (y : Draws m l) (j : State k) : ℤ :=
  ∑ i, ∑ r, if y i (C.high i) r = R.vertex j then 1 else 0

theorem part_node (R : Roots d k) (C : Cut d) (D : Arm d) (b : Budget) (y : Draws m l) :
    R.coordinates (part C D b false y) ∈ R.nodes C D b m l := by
  refine ⟨R.nodeCount C y,?_⟩
  change _ = R.coordinates (b.t • ∑ i, ∑ r, (e (y i (C.high i) r) - D.row i (C.high i)))
  ext j
  simp only [nodeCount,shift,coordinates,vec_apply,
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,vsum_apply,PiLp.sub_apply,e_apply,
    Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem Valid.support {R : Roots d k} (hR : R.Valid C D) (hS : D.Standard)
    (h : C.Singular D) (b : Budget) (m l : Counts d) :
    ∀ᵐ z ∂partLaw C D b m l false,
      R.lift (R.coordinates z) = z ∧ R.coordinates z ∈ R.nodes C D b m l := by
  have hs : ∀ᵐ z ∂partLaw C D b m l false, R.coordinates z ∈ R.nodes C D b m l :=
    atoms.ae (P := fun z => R.coordinates z ∈ R.nodes C D b m l)
      (f := fun y : Draws m l => part C D b false y) (R.part_node C D b) _
  exact ((Trial.part_range hS h b m l).and hs).mono fun z hz =>
    ⟨(hR.in_range hS h _).mp hz.1,hz.2⟩

end Support.Lattice.Roots
end Whittle
