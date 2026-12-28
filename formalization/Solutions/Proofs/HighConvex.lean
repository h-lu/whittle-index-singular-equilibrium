/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HighMinima

/-! # Convexity of the scalar bias via the normalized Gaussian Bellman solution -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance

def sectionPoint (z y : ℝ) : V 4 := vec ![z,-4*z/5-4*y,0,-z/5+4*y]

theorem section_mem (z y : ℝ) : sectionPoint z y ∈ tangent 4 := by
  rw [mem_tangent]
  norm_num [mass,Fin.sum_univ_four,sectionPoint]
  ring

theorem section_high (z y : ℝ) : sectionPoint z y 0 = z := rfl

theorem section_eta (z y : ℝ) : dot eta (sectionPoint z y) = y := by
  norm_num [dot,eta,Fin.sum_univ_four,sectionPoint,pB,pC,cut]
  ring

theorem half_price : (1/2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num

theorem planar_convex (ν β : ℝ) (hν : ν ∈ Set.Ioo (0:ℝ) 1) (z r y : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    planar ν β (a*z+b*r) y ≤ a*planar ν β z y + b*planar ν β r y := by
  obtain ⟨T⟩ := singular.trackingData standard ν
  have G := T.optimal singular standard (strict ν hν) β
  have hh := G.normal.convex.2 (section_mem z y) (section_mem r y) ha hb hab
  have he := (identify_high hν β).2
  rw [he _ ((tangent 4).add_mem ((tangent 4).smul_mem a (section_mem z y))
    ((tangent 4).smul_mem b (section_mem r y))),he _ (section_mem z y),he _ (section_mem r y)] at hh
  simp only [potential,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,section_high,dot_add,
    dot_smul,section_eta,← add_mul,hab,one_mul] at hh
  linarith only [hh,congrArg (· * planar ν β ((0 : V 4) 0) (dot eta 0)) hab]

theorem scalar_convex (β : ℝ) : ConvexOn ℝ Set.univ (bias β) := by
  refine ⟨convex_univ,?_⟩
  intro z _ r _ a b ha hb hab
  have ht := integral_mono (planar_int (1/2) β (a*z+b*r))
    (((planar_int (1/2) β z).const_mul a).add ((planar_int (1/2) β r).const_mul b))
    (fun y => planar_convex _ _ half_price z r y ha hb hab)
  simp only [Pi.add_apply] at ht
  rw [integral_add ((planar_int (1/2) β z).const_mul a) ((planar_int (1/2) β r).const_mul b),
    integral_const_mul,integral_const_mul,avg_planar,avg_planar,avg_planar] at ht
  simp only [smul_eq_mul]
  linarith only [ht]

end Variance
end Whittle
