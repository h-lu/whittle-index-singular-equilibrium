/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SmoothInput

/-! # A lower bound for shifted averages of nonnegative tests -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos exp_le_exp)
variable {d : ℕ}

namespace Gaussian

def taper (z : V d) := exp (-‖z‖^2)

theorem taper_pos (z : V d) : 0 < taper z := exp_pos _

theorem taper_le (z : V d) : ‖taper z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (taper_pos z).le,taper,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (sq_nonneg _)

theorem taper_cont : Continuous (taper (d := d)) := by unfold taper; fun_prop

theorem taper_weight (u z : V d) : exp (-‖u‖^2) * taper z ≤ weight u z := by
  rw [weight,taper,← Real.exp_add,exp_le_exp]
  have hm := sq_nonneg ‖z+u‖
  rw [norm_add_sq_real] at hm
  linarith only [hm,sq_nonneg ‖z‖]

theorem weight_int (u : V d) : Integrable (weight u) (stdGaussian (V d)) := by
  have he := shift_integral u (continuous_const (y := (1:ℝ)))
  simp only [mul_one,integral_const,probReal_univ,one_smul] at he
  by_contra hn
  exact one_ne_zero (he.symm.trans (integral_undef hn))

theorem taper_int {f : V d → ℝ} (hf : Integrable f (stdGaussian (V d))) :
    Integrable (fun z => taper z * f z) (stdGaussian (V d)) :=
  hf.bdd_mul taper_cont.aestronglyMeasurable (ae_of_all _ taper_le)

theorem taper_compare {f : V d → ℝ} {K : ℝ} (hf : Continuous f)
    (hn : ∀ z, 0 ≤ f z) (hb : ∀ z, ‖f z‖ ≤ K) (u : V d) :
    exp (-‖u‖^2) * (∫ z, taper z * f z ∂stdGaussian (V d)) ≤
      ∫ z, f (u+z) ∂stdGaussian (V d) := by
  have hi := (integrable_const (μ := stdGaussian (V d)) K).mono'
    hf.aestronglyMeasurable (ae_of_all _ hb)
  have hj := (weight_int u).bdd_mul hf.aestronglyMeasurable (ae_of_all _ hb)
  rw [← shift_integral u hf,← integral_const_mul]
  simp_rw [mul_comm (f _) (weight u _)] at hj
  apply integral_mono ((taper_int hi).const_mul _) hj
  intro z
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (taper_weight u z) (hn z)

theorem taper_pos_iff {f : V d → ℝ} (hf : Integrable f (stdGaussian (V d)))
    (hn : ∀ z, 0 ≤ f z) :
    0 < (∫ z, taper z * f z ∂stdGaussian (V d)) ↔ 0 < ∫ z, f z ∂stdGaussian (V d) := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun z => mul_nonneg (taper_pos z).le (hn z)) (taper_int hf),
    integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hn) hf]
  have he : Function.support (fun z => taper z * f z) = Function.support f := by
    ext z
    simp only [Function.mem_support,ne_eq,mul_eq_zero,(taper_pos z).ne',false_or]
  rw [he]

end Gaussian

theorem ValueLip.mid_bound {g : V d → ℝ} {K : ℝ} (hl : ValueLip g K) (v x : V d) :
    ‖midGap g v x‖ ≤ 2*K*‖v‖ := by
  have ha := hl.bound (x+v) x
  have hb := hl.bound (x-v) x
  rw [add_sub_cancel_left] at ha
  rw [show x-v-x = -v by abel,norm_neg] at hb
  rw [Real.norm_eq_abs,midGap,abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

end Whittle
