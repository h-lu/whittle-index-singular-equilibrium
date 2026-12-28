/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.IndependentSum
public import Solutions.Proofs.Categorical
public import Solutions.Proofs.ConditionalNoise

/-! # The exact count innovations as independent row sums -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Finset Draw Whittle.Fourier
namespace Trial
variable {d : ℕ} {D : Arm d} {C : Cut d} {m l : Counts d} {b : Budget}

def rescale (p : V d) (n : ℕ) (t : ℝ) :=
  (categoryLaw p n).map (fun z => t • z)

theorem scaled_prob {p : V d} (hp : simplex p) (n : ℕ) (t : ℝ) :
    IsProbabilityMeasure (rescale p n t) := by
  have := category_prob hp n
  exact ⟨by rw [rescale,Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩

theorem scaled_cf {p : V d} (hp : simplex p) (n : ℕ) (t : ℝ) (x : V d) :
    charFun (rescale p n t) x = single p (t • x) ^ n := by
  rw [rescale,cf_map (by fun_prop)]
  simp_rw [phase_smul]
  rw [← cf,category_cf hp]

def side (C : Cut d) (c : Bool) (i : State d) := if c then !C.high i else C.high i
def rowLaw (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) (c : Bool) (i : State d) :=
  rescale (D.row i (side C c i)) (groupSize m l i (side C c i)) b.t
def rowCov (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) (c : Bool) (i : State d) :=
  fraction b (m,l) i (side C c i) • catCov (D.row i (side C c i))
def sigma (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) (c : Bool) :=
  ∑ i, rowCov C D b m l c i

theorem row_psd (C : Cut d) (hD : D.Stochastic) (b : Budget) (m l : Counts d)
    (c : Bool) (i : State d) : (rowCov C D b m l c i).PosSemidef :=
  (hD.2 i _).cat_psd.smul (by unfold fraction; positivity)

theorem sigma_psd (C : Cut d) (hD : D.Stochastic) (b : Budget) (m l : Counts d)
    (c : Bool) : (sigma C D b m l c).PosSemidef :=
  Matrix.posSemidef_sum _ (fun i _ => row_psd _ hD _ _ _ _ i)

theorem sigma_eq (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) (c : Bool) :
    sigma C D b m l c = dispersion (row D : Slot m l → V d) (weight C b.t c) :=
  (part_covariance C D b m l c).symm

theorem part_sum (C : Cut d) (hD : D.Stochastic) (b : Budget) (m l : Counts d) (c : Bool) :
    partLaw C D b m l c = sumLaw (rowLaw C D b m l c) := by
  have hp := table_rows (simple (m := m) (l := l) hD)
  have : ∀ i, IsProbabilityMeasure (rowLaw C D b m l c i) :=
    fun i => scaled_prob (hD.2 i _) _ _
  rw [part_law]
  have hn := atoms.prob hp.pos hp.sum
    (centered (row D : Slot m l → V d) (weight C b.t c))
  change atoms (Draw.joint (table (row D : Slot m l → V d))) _ = _
  apply Measure.ext_of_charFun
  funext x
  rw [sum_cf]
  unfold centered
  rw [labeled hp (fun k j => weight C b.t c k • (e j - row D k)),Fintype.prod_sigma]
  apply prod_congr rfl
  intro i _
  rw [Fintype.prod_sigma,prod_eq_single (side C c i)]
  · rw [rowLaw,scaled_cf (hD.2 i _)]
    simp only [weight,side,↓reduceIte,phase_smul,table,row,prod_const,single]
    congr 1
    exact Finset.card_univ.trans (Fintype.card_fin _)
  · intro a _ ha
    apply prod_eq_one
    intro j _
    have ht : weight C b.t c (⟨i,a,j⟩ : Slot m l) = 0 := ite_eq_right ha
    simp only [ht,zero_smul,phase_zero,mul_one,← Complex.ofReal_sum,hp.total,Complex.ofReal_one]
  · simp

theorem parts_sum (h : C.Singular D) (hD : D.Stochastic) (hf : Feasible b m l) :
    xiLaw C D b m l = plusLaw (partLaw C D b m l false) (partLaw C D b m l true) := by
  rw [plusLaw,← independent C hD,xiLaw,drawLaw,drawLaw,Measure.map_sum (by fun_prop)]
  congr 1
  funext y
  rw [Measure.map_smul _ (by fun_prop),Measure.map_dirac]
  congr 2
  exact (xi_packed h hf y).trans (combine C D b y).symm

end Trial
end Whittle
