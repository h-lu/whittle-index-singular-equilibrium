/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VarianceExponential
public import Solutions.Proofs.SecondCoefficients

/-! # Two observable coordinates in the four-state example -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance
variable {x : V 4}

theorem H_high : cut.H = e 0 := by
  ext i
  fin_cases i <;> norm_num [Cut.H,Cut.high,cut,bit,e_apply]

theorem high_A (x : V 4) : cut.A arm x 0 = dot eta x := by
  norm_num [Cut.A_apply,dot,Fin.sum_univ_four,p_high,Cut.high,cut]
  ring

theorem eta_A (hx : x ∈ tangent 4) : dot eta (cut.A arm x) = 0 := by
  rw [dot_comm,dot]
  simp only [Cut.A_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc,← Finset.mul_sum]
  have he (i) : (∑ j, arm.P (cut.high i) i j * eta j) = cut.q := eta_row _ _
  simp_rw [he]
  rw [← Finset.sum_mul,show ∑ i, x i = 0 from (mem_tangent _).mp hx,zero_mul]

theorem high_B (u : V 4) : cut.B arm u 0 = d1*(u 1+u 3) := by
  norm_num [Cut.B_apply,Fin.sum_univ_four,Cut.change,Arm.row_apply,p_high,Cut.high,cut]
  ring

theorem eta_B (u : V 4) : dot eta (cut.B arm u) = 0 := by
  have he (i) : dot eta (cut.change arm i) = 0 := by
    rw [Cut.change,dot_sub,dot_comm eta,dot_comm eta,eta_row,eta_row,sub_self]
  simp [Cut.B_apply,Fin.sum_univ_four,dot_add,dot_smul,he]

theorem drift_coord (hx : x ∈ tangent 4) (u : V 4) :
    coord (cut.drift arm x u) = (dot eta x + d1*(u 1+u 3),0) := by
  simp only [coord,Cut.drift,PiLp.add_apply,dot_add,high_A,high_B,eta_A hx,eta_B,add_zero]

theorem invisible (hx : x ∈ tangent 4) : x ∈ cut.invisible arm ↔ coord x = 0 := by
  constructor
  · intro h
    have hu := Cut.invisible_H h
    have hv := Cut.invisible_H (Cut.invisible_A stochastic h)
    rw [H_high,e_dot] at hu hv
    simp only [coord,hu,← high_A,hv,Prod.mk_zero_zero]
  intro h
  have h₁ : x 0 = 0 := congrArg Prod.fst h
  have h₂ : dot eta x = 0 := congrArg Prod.snd h
  refine (cut.mem_invisible arm _).mpr ⟨hx,?_⟩
  intro n
  rw [H_high,e_dot]
  match n with
  | 0 => simpa using h₁
  | 1 => simpa using (high_A x).trans h₂
  | n+2 =>
    rw [pow_succ',mul_apply_eq_comp,high_A,pow_succ',mul_apply_eq_comp]
    apply eta_A
    clear h h₁ h₂
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact cut.A_mem stochastic ih

theorem high_proj (hx : x ∈ tangent 4) : cut.proj arm x 0 = x 0 := by
  have ht := cut.H_proj arm hx
  rw [H_high,e_dot,e_dot] at ht
  exact ht.symm

theorem eta_proj (hx : x ∈ tangent 4) : dot eta (cut.proj arm x) = dot eta x := by
  have ht := cut.sub_proj arm hx
  have he := (invisible (Cut.invisible_mem ht)).mp ht
  have ha : dot eta (x-cut.proj arm x) = 0 := congrArg Prod.snd he
  rw [dot_sub] at ha
  exact (sub_eq_zero.mp ha).symm

theorem w_high (β : ℝ) (x : V 4) :
    cut.w β x = excess β (x 0) • e 0 + max (β-x 0) 0 • e 1 := by
  rw [Cut.w,H_high,e_dot]
  rfl

theorem f_coord (β : ℝ) (hx : x ∈ tangent 4) :
    coord (cut.f arm β x) = (dot eta x + move β (x 0),0) := by
  rw [Cut.f,drift_coord hx,w_high]
  norm_num [move,e_apply]

theorem coord_add (x y : V 4) : coord (x+y) = coord x + coord y := by
  simp only [coord,PiLp.add_apply,dot_add,Prod.mk_add_mk]

theorem coord_cont : Continuous coord := by
  unfold coord
  simp only [dot_inner]
  fun_prop

end Variance
end Whittle
