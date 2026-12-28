/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogSum
public import Solutions.Proofs.LogReward
public import Solutions.Proofs.Attraction

/-! # Small initial shortages, exact escape time, and failure of stability -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Logarithmic
namespace LogArm

def height (k : ℕ) := (8/9 : ℝ)^k / 72

theorem height_bounds (k : ℕ) : 0 ≤ height k ∧ height k ≤ 1/72 := by
  unfold height
  exact ⟨by positivity, div_le_div_of_nonneg_right
    (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)⟩

theorem height_step (k : ℕ) : height (k+1) = height k * (8/9) := by
  unfold height
  rw [pow_succ]; ring

theorem ray_def (k : ℕ) : ray k = cut.p + height k • vec ![-1,1/4,7/4,-1] := rfl

theorem ray_simplex (k : ℕ) : simplex (ray k) := by
  obtain ⟨hl,hu⟩ := height_bounds k
  constructor
  · intro i
    fin_cases i <;> norm_num [ray_def,cut,PiLp.smul_apply] <;> linarith
  · norm_num [mass,Fin.sum_univ_four,ray_def,cut,PiLp.smul_apply]
    ring

theorem ray_xy (k : ℕ) :
    discrepancy (ray k) = 0 ∧ shortage (ray k) = height k ∧
    xy (ray k) 1 = 2 * height k ∧ middle (ray k) = height k := by
  have he : shortage (ray k) = height k := by simp [ray_def,shortage,PiLp.smul_apply,cut]
  refine ⟨?_,he,?_,?_⟩
  · norm_num [discrepancy,ray_def,PiLp.smul_apply,cut]; ring
  · norm_num [xy,ray_def,PiLp.smul_apply,cut]; ring
  · obtain ⟨hl,hu⟩ := height_bounds k
    rw [middle,he,max_eq_left hl,min_eq_left]
    norm_num [ray_def,PiLp.smul_apply,cut]
    linarith

theorem ray_step (k : ℕ) : map (ray (k+1)) = ray k := by
  apply xy_injective (map_simplex (ray_simplex _)) (ray_simplex _)
  · rw [map_disc,(ray_xy _).1]
  · rw [xy_split (ray_simplex _) (ray_xy _).1]
    ext i
    fin_cases i
    · change predictor (ray (k+1)) 0 = xy (ray k) 0
      rw [predictor_zero,xy_zero,xy_zero,(ray_xy _).2.1,(ray_xy _).2.1,
        (ray_xy _).2.2.1,(ray_xy _).2.2.2,height_step]
      ring
    · change predictor (ray (k+1)) 1 = xy (ray k) 1
      rw [predictor_one,(ray_xy _).2.2.1,(ray_xy _).2.2.1,(ray_xy _).2.2.2,height_step]
      ring

theorem ray_escape (k : ℕ) : map^[k] (ray k) = ray 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,ray_step,ih]

theorem ray_shortage (k : ℕ) : shortage (map^[k] (ray k)) = 1/72 := by
  rw [ray_escape,(ray_xy _).2.1,height,pow_zero]

theorem ray_limit : Tendsto ray atTop (𝓝 cut.p) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 8/9)
    (by norm_num : (8:ℝ)/9 < 1)).div_const 72
  simpa only [zero_div,zero_smul,add_zero] using! (tendsto_const_nhds (x := cut.p)).add
    (ht.smul (tendsto_const_nhds (x := vec ![-1,1/4,7/4,-1])))

theorem unstable : ¬arm.Stable cut.q cut.p := by
  intro h
  obtain ⟨δ,hδ,hd⟩ := h (1/72) (by norm_num)
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp ray_limit δ hδ).exists
  rw [dist_eq_norm] at hk
  have hlt : ‖map^[k] (ray k)-cut.p‖ < 1/72 := hd _ (ray_simplex k) hk k
  rw [ray_escape] at hlt
  have hle := (abs_coord (ray 0 - cut.p) 0).trans_lt hlt
  norm_num [ray,PiLp.smul_apply] at hle

theorem not_uniform : ¬arm.Uniform cut.q cut.p :=
  fun hu => unstable (((Proofs.attraction _ _ stochastic _ _ fixed).2.2.2.1.mp hu).2)

end LogArm

open LogArm
theorem Proofs.orbit : OrbitGoal := by
  refine ⟨fun m hm => ⟨(priority_bound m hm).1,(priority_bound m hm).2,map_disc m,map_xy m hm⟩,
    fun k => ⟨ray_simplex k,ray_escape k,ray_shortage k⟩,ray_limit,1002,by norm_num,
    fun _ hm => orbit_sum hm⟩

end Whittle
