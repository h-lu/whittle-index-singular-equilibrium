/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SplitSmoothing

/-! # A Lipschitz potential on the visible coordinates and its exact Gaussian mean -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance

theorem potential_lip (ν β : ℝ) : ∃ K, ValueLip (potential ν β) K := by
  refine ⟨1 + lip*(d1+‖eta‖) + |ν| *(1+‖eta‖),?_,fun x y => ?_⟩
  · have := lip_pos
    have := d_pos
    positivity
  have hx : |x 0 - y 0| ≤ ‖x-y‖ := abs_coord (x-y) 0
  have hh : |dot eta x - dot eta y| ≤ ‖eta‖*‖x-y‖ := by rw [← dot_sub]; exact abs_dot _ _
  have he := ((excess_lip β).bound (x 0) (y 0)).trans (mul_le_mul_of_nonneg_left hx zero_le_one)
  have hm := ((move_lip β).bound (x 0) (y 0)).trans (mul_le_mul_of_nonneg_left hx d_pos.le)
  unfold potential planar
  rw [sub_sub_sub_comm,add_sub_add_comm,sub_sub_sub_cancel_right,← mul_sub,add_sub_add_comm]
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add he ((high_lip β).bound _ _)))
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add hx hh)) (abs_nonneg ν)))).trans ?_)
  rw [add_sub_add_comm]
  refine (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add hm hh)) lip_pos.le) _) _).trans_eq ?_
  ring

theorem potential_factors (ν β : ℝ) : cut.Factors arm (potential ν β) := by
  intro x hx
  rw [potential,potential,high_proj hx,eta_proj hx]

theorem smooth_potential {m : V 4} (hy : dot eta m = 0) (ν β : ℝ) :
    cut.smooth arm (potential ν β) m = smoothHigh β (m 0) - ν*m 0 := by
  let f := fun p : ℝ × ℝ => planar ν β (m 0+p.1) p.2
  have hc : Continuous f := (planar_cont ν β).comp
    ((continuous_const.add continuous_fst).prodMk continuous_snd)
  have he (z : V 4) : potential ν β (m+z) = f (coord z) := by
    simp only [potential,PiLp.add_apply,dot_add,hy,zero_add,f,coord]
  obtain ⟨K,hK⟩ := potential_lip ν β
  have hi := hK.shift cut arm m
  simp_rw [he] at hi
  have h : Integrable f (highNoise.prod rowNoise) := by
    rw [← coord_law]
    exact (integrable_map_measure hc.aestronglyMeasurable coord_cont.aemeasurable).mpr hi
  unfold Cut.smooth
  simp_rw [he]
  rw [← integral_map coord_cont.aemeasurable hc.aestronglyMeasurable,coord_law,integral_prod _ h]
  simp only [f,avg_planar]
  rw [integral_sub ((bias_lip β).shift _) (shift_price _ _),price_average]
  rfl

end Variance
end Whittle
