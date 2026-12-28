/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Stability

/-! # Scaling feasible rays, including at a boundary point of the simplex -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Dynamics
variable {d : ℕ} {p x : V d} {t : ℝ}

def ray (p x : V d) (t : ℝ) := p + t • (x-p)

theorem ray_norm (p x : V d) (ht : 0 ≤ t) : ‖ray p x t - p‖ = t * ‖x-p‖ := by
  rw [ray,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht]

theorem ray_combo (p x : V d) (t : ℝ) : ray p x t = (1-t) • p + t • x := by
  rw [ray,smul_sub,sub_smul,one_smul]
  abel

theorem ray_comp (p x : V d) (t s : ℝ) : ray p (ray p x t) s = ray p x (s*t) := by
  simp only [ray,add_sub_cancel_left,smul_smul]

theorem ray_mass (hp : simplex p) (hx : simplex x) (t : ℝ) : mass (ray p x t) = 1 := by
  rw [ray_combo]
  simp only [mass,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,sum_add_distrib,
    ← mul_sum]
  rw [← mass,← mass,hp.2,hx.2]
  ring

theorem ray_simplex (hp : simplex p) (hx : simplex x) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    simplex (ray p x t) := by
  refine ⟨fun i => ?_,ray_mass hp hx t⟩
  rw [ray_combo]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hp.1 i)) (mul_nonneg ht.1 (hx.1 i))

theorem local_ray (hp : simplex p) : ∃ R : ℝ, 0 < R ∧
    ∀ x, simplex x → ∀ t : ℝ, 0 ≤ t → t * ‖x-p‖ < R → simplex (ray p x t) := by
  have hh : ∀ᶠ y in 𝓝 p, ∀ i, 0 < p i → 0 ≤ y i := by
    apply eventually_all.mpr
    intro i
    by_cases h : 0 < p i
    · exact ((coord_continuous i).continuousAt.eventually
        (lt_mem_nhds h)).mono (fun y hy _ => le_of_lt hy)
    · exact Eventually.of_forall fun _ hi => (h hi).elim
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨R,hR,fun x hx t ht hl => ⟨fun i => ?_,ray_mass hp hx t⟩⟩
  rcases (hp.1 i).eq_or_lt with hi|hi
  · simp only [ray,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,
      ← hi,zero_add, sub_zero]
    exact mul_nonneg ht (hx.1 i)
  · exact h (y := ray p x t) (by rwa [dist_eq_norm,ray_norm _ _ ht]) i hi

theorem ray_extend (hp : simplex p) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R → ∀ x, simplex x → ‖x-p‖ ≤ r →
      x = p ∨ ∃ y t, simplex y ∧ ‖y-p‖ = r ∧ t ∈ Set.Icc (0:ℝ) 1 ∧ x = ray p y t := by
  obtain ⟨R,hR,hray⟩ := local_ray hp
  refine ⟨R,hR,fun r hr hrr x hx hle => ?_⟩
  by_cases hxp : x = p
  · exact Or.inl hxp
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
  have he : r / ‖x-p‖ * ‖x-p‖ = r := div_mul_cancel₀ _ hn.ne'
  have ht : 0 ≤ r / ‖x-p‖ := by positivity
  refine Or.inr ⟨ray p x (r / ‖x-p‖),‖x-p‖ / r,hray x hx _ ht (he.trans_lt hrr),
    (ray_norm _ _ ht).trans he,⟨by positivity,(div_le_one hr).mpr hle⟩,?_⟩
  rw [ray_comp,div_mul_div_cancel₀ hr.ne',div_self hn.ne',ray,one_smul]
  abel

end Dynamics
end Whittle
