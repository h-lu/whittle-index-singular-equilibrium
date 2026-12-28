/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FluidLip
public import Solutions.Proofs.Polyhedral

/-! # Two closed half-spaces for each marginal-state piece of the fluid map -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {m : V d} {q : ℝ} {j : State d}

def flag (s : Finset (State d)) : V d := vec fun i => if i ∈ s then 1 else 0

theorem flag_dot (s : Finset (State d)) (m : V d) : dot (flag s) m = ∑ i ∈ s, m i := by
  simp [flag,dot,ite_mul]

theorem dot_neg_left (x y : V d) : dot (-x) y = - dot x y := by simp [dot,sum_neg_distrib]

theorem Straddles.iff_bounds (q : ℝ) (m : V d) (j : State d) :
    Straddles q m j ↔ ∀ k : Fin 2, dot (if k = 0 then flag (Iio j) else -flag (Iic j)) m ≤
      if k = 0 then q else -q := by
  constructor
  · intro h k
    by_cases hk : k = 0
    · simpa only [hk,ite_true,flag_dot,before] using h.1
    · simp only [hk,ite_false,dot_neg_left,flag_dot,neg_le_neg_iff]
      exact h.2
  · intro h
    constructor
    · simpa [before,flag_dot] using h 0
    · simpa [through,dot_neg_left,flag_dot] using h 1

namespace Arm
theorem row_sum (D : Arm d) (f : Rule d) (m : V d) :
    linear (D.transition f).transpose m = ∑ i, m i • D.row i (f i) := by
  ext j
  simp only [linear_transpose_apply,transition_apply,vsum_apply,PiLp.smul_apply,smul_eq_mul,
    row_apply]

def activeShift (D : Arm d) (j : State d) := D.row j true - D.row j false
def below (j : State d) : Rule d := fun i => decide (i < j)

theorem fluid_piece (D : Arm d) (hm : simplex m) (h : Straddles q m j) :
    D.fluid q m = linear (D.transition (below j)).transpose m +
      (q - before m j) • D.activeShift j := by
  rw [D.row_sum]
  have he : (q - before m j) • D.activeShift j =
      ∑ i, if i = j then (q-before m j) • D.activeShift j else 0 := by simp
  rw [he,← sum_add_distrib,fluid]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy i j with hl|rfl|hr
  · simp [below,hl,hl.ne,h.left hm hl]
  · simp only [below,lt_self_iff_false,decide_false,ite_true,h.alloc,activeShift,smul_sub,
      sub_smul]
    abel
  · simp [below,hr.not_gt,hr.ne',h.right hm hr]

def branch (D : Arm d) (j : State d) : V d →ₗ[ℝ] V d :=
  linear (D.transition (below j)).transpose -
    ((innerSL ℝ (flag (Iio j))).toLinearMap.smulRight (D.activeShift j))

theorem branch_apply (D : Arm d) (m : V d) (j : State d) :
    D.branch j m =
    linear (D.transition (below j)).transpose m - before m j • D.activeShift j := by
  have he : ⟪flag (Iio j),m⟫ = before m j := (dot_inner _ _).symm.trans (flag_dot _ _)
  change _ - ⟪flag (Iio j),m⟫ • D.activeShift j = _
  rw [he]

theorem fluid_polyhedral (D : Arm d) (q : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    Polyhedral (D.fluid q) := by
  refine ⟨d,fun _ => 2, fun j k => if k = 0 then flag (Iio j) else -flag (Iic j),
    fun _ k => if k = 0 then q else -q,D.branch,fun j => q • D.activeShift j,?_,?_⟩
  · intro m hm
    obtain ⟨j,h⟩ := straddles_exists hm hq.1 hq.2
    exact ⟨j,(Straddles.iff_bounds _ _ _).mp h⟩
  · intro m hm j hj
    rw [D.fluid_piece hm ((Straddles.iff_bounds _ _ j).mpr hj),branch_apply,sub_smul]
    abel

end Arm
end Whittle
