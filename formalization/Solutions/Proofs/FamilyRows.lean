/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Orders
public import Solutions.Proofs.Index

/-! # Positivity, passive mixing and the two unchanged rows in the boundary family -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Family
variable {lam χ u : ℝ} {i : State 3}

theorem a_pos : 0 < a := by norm_num [a]
theorem a_lt : a < 1 := by norm_num [a]

namespace parameters
variable (h : parameters lam χ)
include h

theorem lam_pos : 0 < lam := a_pos.trans h.1
theorem chi_pos : 0 < χ := h.2.2.1
theorem d_pos : 0 < d0 lam := sub_pos.mpr h.1

theorem d_lt : d0 lam < 9/10 := by
  unfold d0 a
  linarith [h.2.1]

theorem two_step_lt : a*lam < 1 := by
  unfold a
  linarith [h.2.1]

theorem entry (act : Bool) (i : State 3) : ∃ u : ℝ, 0 < u ∧ u < 1 ∧
    (arm lam χ).P act i = row u := by
  fin_cases i
  · exact ⟨1/5,by norm_num,by norm_num,rfl⟩
  · cases act
    · exact ⟨1/10,by norm_num,by norm_num,rfl⟩
    · exact ⟨1/10+d0 lam,by linarith [h.d_pos],by linarith [h.d_lt],rfl⟩
  · exact ⟨23/30,by norm_num,by norm_num,rfl⟩

theorem positive (act : Bool) (i k : State 3) : 0 < (arm lam χ).P act i k := by
  obtain ⟨u,hu,hu',he⟩ := h.entry act i
  rw [he]
  fin_cases k <;> norm_num [row] <;> linarith

theorem stochastic : (arm lam χ).Stochastic := by
  refine ⟨by decide,fun i b => ⟨fun j => (h.positive b i j).le,?_⟩⟩
  obtain ⟨u,_,_,he⟩ := h.entry b i
  simp only [mass,Fin.sum_univ_three,Arm.row_apply,he]
  norm_num [row]
  ring

theorem recurrent : (arm lam χ).Recurrent := by
  intro f
  refine ⟨1,one_pos,fun i j => ?_⟩
  rw [pow_one]
  exact h.positive _ _ _

end parameters

theorem split_row (lam χ : ℝ) (i : State 3) (b : Bool) :
    (arm lam χ).P b i 1 = 1/4 * (1-(arm lam χ).P b i 0) := by
  fin_cases i <;> norm_num [arm,row]
  ring

theorem unchanged (lam χ : ℝ) (hi : i ≠ 1) :
    (arm lam χ).row i true = (arm lam χ).row i false := by
  fin_cases i <;> first | rfl | contradiction

theorem active_diff (lam χ ν : ℝ) (v : V 3) (hi : i ≠ 1) :
    (arm lam χ).charged ν v i true = (arm lam χ).charged ν v i false +
      ((arm lam χ).r true i - ν) := by
  have h0 : (arm lam χ).r false i = 0 := rfl
  simp only [Arm.charged,unchanged _ _ hi,h0]
  norm_num [bit]
  ring

end Family
end Whittle
