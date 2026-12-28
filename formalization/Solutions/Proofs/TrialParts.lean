/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Trial

/-! # Independence and exact covariance of the retained and changed trials -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Draw Support
namespace Trial
variable {d : ℕ} {m l : Counts d} {D : Arm d} {b : Budget}

theorem weights_add (C : Cut d) (t : ℝ) (k : Slot m l) :
    weight C t false k + weight C t true k = t := by
  cases h : C.high k.1 <;> cases h' : k.2.1 <;> simp [h,h',weight]

theorem weights_mul (C : Cut d) (t : ℝ) (k : Slot m l) :
    weight C t false k * weight C t true k = 0 := by
  cases h : C.high k.1 <;> cases h' : k.2.1 <;> simp [h,h',weight]

theorem combine (C : Cut d) (D : Arm d) (b : Budget) (y : Draws m l) :
    part C D b false y + part C D b true y =
      centered (row D) (fun _ => b.t) (pack m l y) := by
  simp only [part_packed,centered,← sum_add_distrib,← add_smul,weights_add]

theorem combine_cov (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) :
    dispersion (row D : Slot m l → V d) (fun _ => b.t) =
      dispersion (row D : Slot m l → V d) (weight C b.t false) +
      dispersion (row D : Slot m l → V d) (weight C b.t true) := by
  simp only [dispersion,← sum_add_distrib,← add_smul]
  apply sum_congr rfl
  intro k _
  apply congrArg (· • catCov (row D k))
  nlinarith [weights_mul C b.t k,congrArg (fun r : ℝ => r^2) (weights_add C b.t k)]

theorem independent (C : Cut d) (hD : D.Stochastic) (b : Budget) (m l : Counts d) :
    drawLaw D (fun y : Draws m l => (part C D b false y,part C D b true y)) =
      (partLaw C D b m l false).prod (partLaw C D b m l true) := by
  let s := univ.filter fun k : Slot m l => k.2.1 ≠ C.high k.1
  let f := fun c => centered (row D : Slot m l → V d) (weight C b.t c)
  have ht := table_rows (simple (m := m) (l := l) hD)
  rw [part_law,part_law]
  refine (law_eq D (g := fun z => (f false z,f true z))
    (fun y => by rw [part_packed,part_packed])).trans (ht.indep s _ _ ?_ ?_)
  · intro x y
    apply sum_congr rfl
    intro k _
    by_cases hk : k.2.1 = C.high k.1 <;> simp [weight,mix,s,hk]
  · intro x y
    apply sum_congr rfl
    intro k _
    by_cases hk : k.2.1 = C.high k.1 <;> simp [weight,mix,s,hk]

theorem fraction_switched (C : Cut d) (b : Budget) (m l : Counts d) (i) :
    fraction b (m,l) i (!C.high i) = b.t * C.U b m l i := by
  change C.changed b (m,l) i = _
  rw [C.changed_scaled,PiLp.smul_apply,smul_eq_mul]

theorem fraction_retained (C : Cut d) (h : Feasible b m l) (i) :
    fraction b (m,l) i (C.high i) = C.p i + b.t * (C.X b m i - C.U b m l i) := by
  have he := fraction_mass (z := (m,l)) h i
  have ht := C.restore b m
  change ∑ a, fraction b (m,l) i a = proportions b m i at he
  rw [← ht,Fintype.sum_bool,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at he
  have hh := fraction_switched C b m l i
  cases hi : C.high i <;> simp only [hi,Bool.not_true,Bool.not_false] at hh ⊢ <;> linarith

theorem retained_cov (C : Cut d) (D : Arm d) (h : Feasible b m l) :
    dispersion (row D : Slot m l → V d) (weight C b.t false) =
      C.cov D + b.t • ∑ i, (C.X b m i - C.U b m l i) • C.baseCov D i := by
  simp only [part_covariance,Bool.false_eq_true,↓reduceIte,fraction_retained C h,
    add_smul,Cut.cov,Cut.baseCov,smul_sum,smul_smul,sum_add_distrib]

theorem changed_cov (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) :
    dispersion (row D : Slot m l → V d) (weight C b.t true) =
      b.t • ∑ i, C.U b m l i • catCov (D.row i (!C.high i)) := by
  simp only [part_covariance,↓reduceIte,fraction_switched,smul_sum,smul_smul]

theorem actual_cov (C : Cut d) (D : Arm d) (h : Feasible b m l) :
    dispersion (row D : Slot m l → V d) (fun _ => b.t) = actualCov C D b m l := by
  rw [combine_cov C,retained_cov C D h,changed_cov,actualCov,Cut.dotCov]
  simp only [Cut.deltaCov,sub_smul,smul_sub,sum_sub_distrib,smul_add]
  abel

end Trial
end Whittle
