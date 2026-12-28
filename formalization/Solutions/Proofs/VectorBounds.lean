/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Allocation

/-! # Euclidean and cumulative coordinate bounds on the simplex -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
variable {d : ℕ} {m : V d}

theorem expansion_e (m : V d) : ∑ i, m i • e i = m := by
  ext j
  simp [vsum_apply,PiLp.smul_apply,e_apply,mul_ite]

theorem norm_le_l1 (m : V d) : ‖m‖ ≤ ∑ i, |m i| := by
  calc
    _ = ‖∑ i, m i • e i‖ := by rw [expansion_e]
    _ ≤ _ := (norm_sum_le _ _).trans_eq (by simp [norm_smul])

theorem simplex.norm_le (hm : simplex m) : ‖m‖ ≤ 1 := by
  apply (norm_le_l1 m).trans_eq
  simp only [abs_of_nonneg (hm.1 _)]
  exact hm.2

theorem simplex.coord_le (hm : simplex m) (i : State d) : m i ≤ 1 :=
  (le_abs_self _).trans ((abs_coord _ _).trans hm.norm_le)

theorem simplex.dist {p : V d} (hm : simplex m) (hp : simplex p) : ‖m - p‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by linarith [hm.norm_le,hp.norm_le])

theorem sum_diff_le (m p : V d) (s : Finset (State d)) :
    |(∑ k ∈ s, m k) - ∑ k ∈ s, p k| ≤ d * ‖m-p‖ := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((s.sum_le_card_nsmul _ ‖m-p‖
    (fun k _ => abs_coord (m-p) k)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.card_le_univ.trans_eq
    (Fintype.card_fin d))) (norm_nonneg _)

theorem before_diff (m p : V d) (i : State d) :
    |before m i - before p i| ≤ d * ‖m-p‖ := sum_diff_le _ _ _
theorem through_diff (m p : V d) (i : State d) :
    |through m i - through p i| ≤ d * ‖m-p‖ := sum_diff_le _ _ _

theorem min_dist (x y x' y' : ℝ) : |min x y - min x' y'| ≤ |x-x'| + |y-y'| := by
  have he (x y x' y' c : ℝ) (hx : x - x' ≤ c) (hy : y - y' ≤ c) :
      min x y - min x' y' ≤ c := by
    rw [sub_le_iff_le_add,add_min]
    exact le_min ((min_le_left _ _).trans (sub_le_iff_le_add.mp hx))
      ((min_le_right _ _).trans (sub_le_iff_le_add.mp hy))
  rw [abs_sub_le_iff]
  have ha := abs_nonneg (x-x')
  have hb := abs_nonneg (y-y')
  constructor <;> apply he <;>
    linarith [(abs_le.mp (le_refl |x-x'|)).1,(abs_le.mp (le_refl |x-x'|)).2,
      (abs_le.mp (le_refl |y-y'|)).1,(abs_le.mp (le_refl |y-y'|)).2]

theorem Arm.allocation_diff (α β : ℝ) (m p : V d) (i : State d) :
    |allocation α m i - allocation β p i| ≤ |α-β| + (d+1) * ‖m-p‖ := by
  refine (min_dist ..).trans ?_
  have hb := abs_max_sub_max_le_abs (α-before m i) (β-before p i) 0
  rw [show α-before m i-(β-before p i) = (α-β)-(before m i-before p i) by ring] at hb
  have hc : |m i - p i| ≤ ‖m-p‖ := abs_coord (m-p) i
  unfold before at *
  linarith [abs_sub (α-β) ((∑ k ∈ Iio i, m k) - ∑ k ∈ Iio i, p k),sum_diff_le m p (Iio i)]

theorem Support.priority_diff (α β : ℝ) (m p : V d) (i : State d) (a : Bool) :
    |priorityMass α m i a - priorityMass β p i a| ≤ (d+2) * (|α-β|+‖m-p‖) := by
  have hh := Arm.allocation_diff α β m p i
  have hc : |m i - p i| ≤ ‖m-p‖ := abs_coord (m-p) i
  have hp : 0 ≤ (d:ℝ) * |α-β| := by positivity
  cases a
  · change |m i - Arm.allocation α m i - (p i - Arm.allocation β p i)| ≤ _
    rw [show m i - Arm.allocation α m i - (p i - Arm.allocation β p i) =
      m i - p i - (Arm.allocation α m i - Arm.allocation β p i) by ring]
    linarith [abs_sub (m i-p i) (Arm.allocation α m i - Arm.allocation β p i),abs_nonneg (α-β)]
  · change |Arm.allocation α m i - Arm.allocation β p i| ≤ _
    linarith [abs_nonneg (α-β),norm_nonneg (m-p)]

end Whittle
