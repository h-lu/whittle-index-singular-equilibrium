/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyCost
public import Solutions.Proofs.CutGeometry

/-! # One-step splitting and the exact recurrence of the high-state shortage -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Boundary
namespace Family
variable {lam χ : ℝ} {m : V 3}

def shortage (m : V 3) : ℝ := cut.q - m 0
def split (m : V 3) := m 1 = (1 - m 0)/4
abbrev fluid (lam χ : ℝ) := (arm lam χ).fluid cut.q

theorem allocation_one (m : V 3) :
    Arm.allocation cut.q m 1 = min (max (shortage m) 0) (m 1) := by
  have he : before m 1 = m 0 := by
    rw [before_adj (i := 0) _ rfl,through_eq,before_first _ rfl,zero_add]
  change min (m 1) (max (cut.q - before m 1) 0) = _
  rw [he,min_comm]
  rfl

theorem split_step (lam χ : ℝ) (hm : simplex m) : split (fluid lam χ m) := by
  have he := hm.2
  rw [mass,Fin.sum_univ_three] at he
  unfold split fluid
  rw [Arm.fluid_apply,Arm.fluid_apply]
  simp only [split_row,mul_sub,mul_one,Finset.sum_sub_distrib,← Finset.sum_mul]
  simp only [Fin.sum_univ_three,Fintype.sum_bool,priority_true,priority_false]
  linarith only [he]

theorem high_step (lam χ : ℝ) (m : V 3) :
    fluid lam χ m 0 = m 0 / 5 + m 1 / 10 + 23*m 2 / 30 +
      d0 lam * min (max (shortage m) 0) (m 1) := by
  rw [fluid,Arm.fluid_apply,← allocation_one]
  norm_num [Fin.sum_univ_three,Fintype.sum_bool,priority_true,priority_false,arm,row]
  ring

theorem shortage_step (lam χ : ℝ) (hm : simplex m) (hs : split m) :
    shortage (fluid lam χ m) = -a * shortage m - d0 lam * min (max (shortage m) 0) (m 1) := by
  have he := hm.2
  rw [mass,Fin.sum_univ_three] at he
  unfold split at hs
  unfold shortage
  rw [high_step]
  unfold shortage cut a
  dsimp only
  linarith only [he,hs]

theorem split_vector (hm : simplex m) (hs : split m) :
    m - cut.p = highDiff (shortage m) := by
  have he := hm.2
  rw [mass,Fin.sum_univ_three] at he
  unfold split at hs
  ext i
  fin_cases i <;> norm_num [highDiff,shortage,cut] <;> linarith only [he,hs]

theorem p_simplex : simplex cut.p := by
  constructor
  · intro i; fin_cases i <;> norm_num [cut]
  · norm_num [mass,cut,Fin.sum_univ_three]

namespace parameters
variable (h : parameters lam χ)
include h

theorem simplex_step (hm : simplex m) : simplex (fluid lam χ m) :=
  Arm.fluid_simplex h.stochastic _ hm

theorem singular : cut.Singular (arm lam χ) := by
  refine ⟨⟨by norm_num [cut],by norm_num [cut],p_simplex,?_⟩,rfl,?_⟩
  · apply sub_eq_zero.mp
    have hs : split cut.p := by norm_num [split,cut]
    change fluid lam χ cut.p - cut.p = 0
    rw [split_vector (h.simplex_step p_simplex) (split_step lam χ p_simplex),
      shortage_step _ _ p_simplex hs]
    ext i
    fin_cases i <;> norm_num [highDiff,shortage,cut]
  · change through cut.p cut.j = cut.q
    rw [through_eq,before_first _ rfl,zero_add]
    rfl

end parameters
end Family
end Whittle
