/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OptimalResidual

/-! # An exponential and linear decomposition optimized pointwise -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos exp_le_exp)
namespace TailSplit

def cost (c t x y : ℝ) := exp (c*y^2) + (x-y)/t

def core (c t x : ℝ) : ℝ :=
  Classical.epsilon fun y => y ∈ Set.Icc 0 x ∧ IsMinOn (cost c t x) (Set.Icc 0 x) y

def rest (c t x : ℝ) := x-core c t x

def value (c t x : ℝ) := cost c t x (core c t x)

variable {x y z c t a r M : ℝ}

theorem optimal (c t : ℝ) (hx : 0 ≤ x) :
    core c t x ∈ Set.Icc 0 x ∧ IsMinOn (cost c t x) (Set.Icc 0 x) (core c t x) := by
  have hc : Continuous (cost c t x) := by unfold cost; fun_prop
  exact Classical.epsilon_spec (isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hx) hc.continuousOn)

theorem core_nn (c t : ℝ) (hx : 0 ≤ x) : 0 ≤ core c t x := (optimal c t hx).1.1

theorem rest_nn (c t : ℝ) (hx : 0 ≤ x) : 0 ≤ rest c t x :=
  sub_nonneg.mpr (optimal c t hx).1.2

theorem exp_le (c : ℝ) (ht : 0 < t) (hx : 0 ≤ x) :
    exp (c*(core c t x)^2) ≤ value c t x :=
  le_add_of_nonneg_right (div_nonneg (rest_nn c t hx) ht.le)

theorem rest_le (c x : ℝ) (ht : 0 < t) : rest c t x ≤ t*value c t x := by
  rw [value,cost,mul_add,mul_div_cancel₀ _ ht.ne']
  exact le_add_of_nonneg_left (mul_pos ht (exp_pos _)).le

theorem split_bound (hc : 0 < c) (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hb : x ≤ y+z) : value c t x ≤ exp (c*y^2)+z/t := by
  refine ((optimal c t hx).2 (show min x y ∈ Set.Icc 0 x from
    ⟨le_min hx hy,min_le_left _ _⟩)).trans ?_
  refine add_le_add (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_min hx hy) (min_le_right _ _) 2) hc.le)) ?_
  exact div_le_div_of_nonneg_right (sub_le_comm.mp (le_min (by linarith) (by linarith))) ht.le

theorem contract (hc : 0 < c) (ht : 0 < t) (hr : 0 ≤ r) (hr' : r < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (he : y ≤ r*x+(1-r)*z+a) :
    value c t y ≤ r*value c t x + (1-r)*exp (c*z^2) + a/t := by
  have hu := core_nn c t hx
  have hv := rest_nn c t hx
  have hd := sub_pos.mpr hr'
  have hm : 0 ≤ r*core c t x + (1-r)*z := by positivity
  have hh : y ≤ (r*core c t x+(1-r)*z)+(r*rest c t x+a) := by
    unfold rest
    linarith only [he]
  refine (split_bound hc ht hy hm (by positivity) hh).trans ?_
  refine (add_le_add (exp_square_mix hr hr'.le hc.le hm le_rfl) le_rfl).trans_eq ?_
  unfold value cost rest
  ring

theorem noise (hb : 0 < a) (hM : 0 < M) (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ t x y z e : ℝ, 0 < t → 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ e →
      y ≤ r*x + M*(1+z) + e →
      value c t y ≤ r*value c t x + (1-r)*exp a*exp (a*z^2) + e/t := by
  let B := M/(1-r)
  have hB := div_pos hM (sub_pos.mpr hr')
  let c := a/(2*B^2)
  have hc : 0 < c := by unfold c B; positivity
  have he : c*(2*B^2) = a := div_mul_cancel₀ _ (by unfold B; positivity)
  refine ⟨c,hc,?_⟩
  intro t x y z e ht hx hy hz hε h
  have hu : M*(1+z) = (1-r)*(B*(1+z)) := by
    rw [← mul_assoc,show (1-r)*B = M from mul_div_cancel₀ _ (sub_pos.mpr hr').ne']
  rw [hu] at h
  refine (contract hc ht hr hr' hx hy (by unfold B; positivity) hε h).trans ?_
  rw [mul_assoc (1-r),← Real.exp_add]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) (sub_nonneg.mpr hr'.le))) le_rfl
  calc
    _ ≤ c*B^2*(2*(1+z^2)) := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1-z)]) (by positivity)
    _ = _ := by rw [← he]; ring

end TailSplit
end Whittle
