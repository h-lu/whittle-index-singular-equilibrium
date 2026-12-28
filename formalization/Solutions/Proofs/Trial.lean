/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CenteredTotals
public import Solutions.Proofs.ScaledCounts

/-! # Reindexing the grouped categorical experiment by individual trials -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Trial
variable {d : ℕ} {m l : Counts d} {D : Arm d}

abbrev Slot (m l : Counts d) := Σ i : State d, Σ a : Bool, Fin (groupSize m l i a)
abbrev Sample (m l : Counts d) := Slot m l → State d

def pack (m l : Counts d) : Draws m l ≃ Sample m l where
  toFun y k := y k.1 k.2.1 k.2.2
  invFun z i a r := z ⟨i,a,r⟩
  left_inv _ := rfl
  right_inv _ := rfl

def row (D : Arm d) (k : Slot m l) := D.row k.1 k.2.1

theorem simple (hD : D.Stochastic) (k : Slot m l) : simplex (row D k) := hD.2 _ _

def weight (C : Cut d) (t : ℝ) (c : Bool) (k : Slot m l) :=
  if k.2.1 = (if c then !C.high k.1 else C.high k.1) then t else 0

def law (D : Arm d) (y : Sample m l) := Draw.joint (Draw.table (row D)) y

theorem pack_weight (D : Arm d) (y : Draws m l) :
    D.drawWeight y = law D (pack m l y) := by
  simp only [law,Draw.joint,Fintype.prod_sigma,Draw.table,row,Arm.row_apply,Arm.drawWeight]
  rfl

theorem law_eq (D : Arm d) {E : Type} [MeasurableSpace E]
    {f : Draws m l → E} {g : Sample m l → E} (h : ∀ y, f y = g (pack m l y)) :
    drawLaw D f = atoms (law D) g := atoms.equiv _ (pack_weight D) h

theorem part_packed (C : Cut d) (D : Arm d) (b : Budget) (c : Bool) (y : Draws m l) :
    part C D b c y = Draw.centered (row D) (weight C b.t c) (pack m l y) := by
  rw [part,smul_sum,Draw.centered,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma]
  let a := if c then !C.high i else C.high i
  rw [sum_eq_single a]
  · simp only [smul_sum,weight,a,row,↓reduceIte]
    rfl
  · intro a' _ ha
    apply sum_eq_zero
    intro r _
    have hh : weight C b.t c (⟨i,a',r⟩ : Slot m l) = 0 := ite_eq_right ha
    rw [hh,zero_smul]
  · simp

theorem part_law (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) (c : Bool) :
    partLaw C D b m l c = atoms (law D) (Draw.centered (row D) (weight C b.t c) :
      Sample m l → V d) := law_eq D (part_packed C D b c)

theorem part_covariance (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) (c : Bool) :
    Draw.dispersion (row D : Slot m l → V d) (weight C b.t c) =
      ∑ i, let a := if c then !C.high i else C.high i
           fraction b (m,l) i a • catCov (D.row i a) := by
  rw [Draw.dispersion,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma]
  let a := if c then !C.high i else C.high i
  rw [sum_eq_single a]
  · simp only [weight,a,↓reduceIte,row,sum_const,card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,b.t_sq,fraction,div_eq_mul_inv]
  · intro a' _ ha
    apply sum_eq_zero
    intro r _
    have hh : weight C b.t c (⟨i,a',r⟩ : Slot m l) = 0 := ite_eq_right ha
    rw [hh,zero_pow (by decide : (2:ℕ) ≠ 0),zero_smul]
  · simp

end Trial
end Whittle
