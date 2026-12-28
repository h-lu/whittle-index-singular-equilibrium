/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ProjectedTests
public import Solutions.Proofs.OptimalEquation

/-! # A uniform mixed difference estimate on the observable Gaussian quotient -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Gaussian
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {K M : ℝ} {g : V d → ℝ} {x y w : V d}

theorem Factors.smooth_proj (hf : C.Factors D g) (h : C.Singular D) (hD : D.Stochastic)
    (hx : x ∈ tangent d) :
    C.smooth D g x = ∫ z, g (C.proj D (x+z)) ∂C.noise D := by
  apply integral_congr_ae
  filter_upwards [(h.centered hD).2.1] with z hz
  exact hf _ ((tangent d).add_mem hx hz)

theorem Rank.bounded_smooth (hr : C.Rank D) (h : C.Singular D) (hD : D.Stochastic) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ M : ℝ, 0 ≤ M → ∀ g : V d → ℝ, C.Factors D g →
      Continuous g → (∀ x, |g x| ≤ M) → ∀ x ∈ tangent d, ∀ y ∈ tangent d,
      |C.smooth D g x - C.smooth D g y| ≤ L * ‖x-y‖ * M := by
  obtain ⟨K,hK,hk⟩ := hr.source_lift h hD
  let J := Real.sqrt (Real.exp (Fintype.card (State d)) * Fintype.card (State d))
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  refine ⟨(J+2)*K,by positivity,?_⟩
  intro M hM g hf hc hb x hx y hy
  obtain ⟨u,he,hn⟩ := hk (x-y)
  rw [mul_assoc (J+2)]
  by_cases hu : ‖u‖ ≤ 1
  · let T := sourceMap (C.cov D)
    let G := fun z => g (C.proj D z)
    let F := fun z => G (y + T z)
    have hg : Continuous G := hc.comp (C.proj D).continuous
    have hh : Continuous F := hg.comp (continuous_const.add T.continuous_of_finiteDimensional)
    have hf' : MemLp F 2 (γ (State d)) :=
      (memLp_const M).mono' hh.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact hb _)
    have hq : ∫ z, (F z)^2 ∂γ (State d) ≤ M^2 := by
      have hi := (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hf'
      have hl : (∫ z, (F z)^2 ∂γ (State d)) ≤ ∫ _z, M^2 ∂γ (State d) := by
        apply integral_mono hi (integrable_const _)
        intro z
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (F z))
          (show |F z| ≤ M from hb _) 2
      simpa using hl
    have ht (z) : G (x + T z) = F (u+z) := by
      unfold F G T
      simp only [map_add,he,map_sub,← add_assoc,add_sub_cancel]
    rw [hf.smooth_proj h hD hx,hf.smooth_proj h hD hy]
    change |(∫ z, G (x+z) ∂C.noise D) - ∫ z, G (y+z) ∂C.noise D| ≤ _
    rw [C.source_test D G hg x,C.source_test D G hg y]
    change |(∫ z, G (x+T z) ∂γ (State d)) - ∫ z, F z ∂γ (State d)| ≤ _
    simp_rw [ht]
    exact (translate_le u hu hf' hM hq).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith : J ≤ J+2) hn
        (norm_nonneg _) (by positivity)) hM)
  · have hm (z) : |C.smooth D g z| ≤ M := int_bound fun _ => hb _
    refine (abs_sub _ _).trans ((add_le_add (hm _) (hm _)).trans ?_)
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right ((show (2:ℝ) ≤ J+2 by linarith).trans
      (le_mul_of_one_le_right (by positivity) ((not_le.mp hu).le.trans hn))) hM

theorem Rank.mixed (hr : C.Rank D) (h : C.Singular D) (hD : D.Stochastic) (K : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ g : V d → ℝ, C.Factors D g → ValueLip g K →
      ∀ x ∈ tangent d, ∀ y ∈ tangent d, ∀ w ∈ tangent d,
      |(C.smooth D g x - C.smooth D g (x-w)) - (C.smooth D g y - C.smooth D g (y-w))|
        ≤ L * ‖x-y‖ * ‖w‖ := by
  obtain ⟨L,hL,hl⟩ := hr.bounded_smooth h hD
  refine ⟨L*|K|,by positivity,?_⟩
  intro g hf hg x hx y hy w hw
  let f := fun z => g z - g (z-w)
  have he (a) : C.smooth D g a - C.smooth D g (a-w) = C.smooth D f a := by
    rw [smooth,smooth,← integral_sub (hg.shift C D a) (hg.shift C D (a-w))]
    simp only [smooth,f,sub_add_eq_add_sub]
  have ht : C.Factors D f := by
    intro z hz
    exact congrArg₂ (· - ·) (hf _ hz) (hf.eq ((tangent d).sub_mem hz hw)
      ((tangent d).sub_mem (C.proj_tangent D z) hw) (by rw [map_sub,map_sub,proj_proj]))
  have hb (z) : |f z| ≤ K*‖w‖ := by
    simpa only [sub_sub_cancel] using hg.bound z (z-w)
  rw [he,he,abs_of_nonneg hg.pos,mul_right_comm L K,mul_assoc]
  exact hl _ (mul_nonneg hg.pos (norm_nonneg _)) f ht
    (hg.cont.sub (hg.cont.comp (continuous_id.sub continuous_const))) hb x hx y hy

end Cut
end Whittle
