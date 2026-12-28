/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HighPotential

/-! # Bellman comparison on the entire action cone of the four-state example -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance
variable {ν β : ℝ} {x u : V 4}

theorem quota (β : ℝ) (x u : V 4) :
    u ∈ cut.actions β x ↔ (∀ i, 0 ≤ u i) ∧ -u 0 + u 1 + u 2 + u 3 = β-x 0 := by
  rw [Cut.actions,Set.mem_ofPred_eq,H_high,e_dot]
  norm_num [Cut.s,H_high,natReal,dot,Fin.sum_univ_four,e_apply]

theorem shortage_identity (β z : ℝ) :
    max (β-z) 0 = β-z+excess β z := by
  unfold excess
  cases le_total z β with
  | inl h => rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),add_zero]
  | inr h => rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring

theorem excess_le (hu : u ∈ cut.actions β x) : excess β (x 0) ≤ u 0 := by
  have he := ((quota _ _ _).mp hu).2
  exact max_le (by linarith only [he,hu.1 1,hu.1 2,hu.1 3]) (hu.1 0)

theorem move_error (hu : u ∈ cut.actions β x) :
    |smoothHigh β (dot eta x + d1*(u 1+u 3)) -
      smoothHigh β (move β (x 0) + dot eta x)| ≤
        (1/19 : ℝ)*(u 0-excess β (x 0)+u 2) := by
  have he : u 1 + u 3 - max (β - x 0) 0 = (u 0-excess β (x 0))-u 2 := by
    linarith only [((quota _ _ _).mp hu).2,shortage_identity β (x 0)]
  refine ((high_lip β).bound _ _).trans ?_
  rw [add_comm (move β _),add_sub_add_left_eq_sub,move,← mul_sub,he,abs_mul,
    abs_of_pos d_pos,← mul_assoc,show lip*d1 = 1/19 by norm_num [lip,d1]]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [abs_of_nonneg (sub_nonneg.mpr (excess_le hu)),abs_of_nonneg (hu.1 2)] using
    abs_sub (u 0-excess β (x 0)) (u 2)

theorem cost_decomp (hν : ν ∈ Set.Ioo (0:ℝ) 1) (hu : u ∈ cut.actions β x) :
    dot (cut.cost arm ν) u = u 0 + u 2 + ν*(β-x 0+d1*(u 1+u 3)) := by
  rw [costs hν.1.le hν.2,← ((quota _ _ _).mp hu).2]
  norm_num [dot,Fin.sum_univ_four,d1]
  ring

def comparison (ν β : ℝ) (x u : V 4) : ℝ :=
  dot (cut.cost arm ν) u + cut.smooth arm (potential ν β) (cut.drift arm x u) -
    (charge ν β + potential ν β x)

theorem comparison_eq (hν : ν ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ tangent 4)
    (hu : u ∈ cut.actions β x) :
    comparison ν β x u = u 0-excess β (x 0)+u 2 +
      (smoothHigh β (dot eta x + d1*(u 1+u 3)) -
       smoothHigh β (move β (x 0) + dot eta x)) := by
  have hh : dot eta (cut.drift arm x u) = 0 := congrArg Prod.snd (drift_coord hx u)
  have he : cut.drift arm x u 0 = dot eta x + d1*(u 1+u 3) :=
    congrArg Prod.fst (drift_coord hx u)
  rw [comparison,cost_decomp hν hu,smooth_potential hh,he,charge,potential,planar]
  ring

theorem comparison_min (hν : ν ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ tangent 4)
    (hu : u ∈ cut.actions β x) :
    0 ≤ comparison ν β x u ∧
      (comparison ν β x u = 0 ↔ u 0 = excess β (x 0) ∧ u 2 = 0) := by
  rw [comparison_eq hν hx hu]
  obtain ⟨hl,hr⟩ := abs_le.mp (move_error hu)
  have he := excess_le hu
  have hn := hu.1 2
  refine ⟨by linarith only [hl,he,hn],fun h => ⟨?_,?_⟩,?_⟩
  · linarith only [hl,he,hn,h]
  · linarith only [hl,he,hn,h]
  rintro ⟨ha,hb⟩
  linarith only [ha,hb,hl,hr]

theorem comparison_w (hν : ν ∈ Set.Ioo (0:ℝ) 1) (hx : x ∈ tangent 4) (β : ℝ) :
    comparison ν β x (cut.w β x) = 0 := by
  apply (comparison_min hν hx (singular.w_mem β x)).2.mpr
  norm_num [w_high,e_apply]

end Variance
end Whittle
