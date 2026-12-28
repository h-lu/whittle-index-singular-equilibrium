/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.BallComparison

/-! # Integrating a Taylor remainder at the variance scale of the switched arms -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open scoped ContDiff
variable {d n k : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}
    {A R : ℝ} {f : V d → ℝ}

theorem diagonal_bound (hA : 0 ≤ A) (hf : ∀ w, ‖iteratedFDeriv ℝ n f w‖ ≤ A*(1+‖w‖)^k)
    (x z : V d) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    |diagonal n f (x+t • z) z| ≤ A*(1+‖x‖)^k*(‖z‖^n*(1+‖z‖)^k) := by
  rw [diagonal,← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hn : ‖t • z‖ ≤ ‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  have hh := (one_add_norm_le x (t • z)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) (by positivity))
  refine (mul_le_mul_of_nonneg_right ((hf _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hh _) hA)) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

theorem taylor_two (h : ContDiff ℝ ∞ f) (hA : 0 ≤ A)
    (hf : ∀ w, ‖iteratedFDeriv ℝ 2 f w‖ ≤ A*(1+‖w‖)^k) (x z : V d) :
    |f (x+z) - (f x + fderiv ℝ f x z)| ≤ A*(1+‖x‖)^k*(‖z‖^2*(1+‖z‖)^k) := by
  obtain ⟨t,ht,he⟩ := expand_two h x z
  rw [he,add_sub_cancel_left,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans (diagonal_bound hA hf x z ht)

namespace Trial

theorem part_int {k : Bool} {F : Type*} [NormedAddCommGroup F] (g : V d → F) :
    Integrable g (partLaw C D b m l k) := atoms.integrable _ _ _

theorem change_error {g p : V d → ℝ} (C : Cut d) (hD : D.Stochastic) (hf : Feasible b m l)
    (hA : 0 ≤ A) (h : ∀ z, |g z - p z| ≤ A*(‖z‖^(2*n)*(1+‖z‖)^k)) :
    |(∫ z, g z ∂partLaw C D b m l true) - ∫ z, p z ∂partLaw C D b m l true| ≤
      A*(momentConstant d n k * (b.t*size (C.X b m) (C.U b m l))^n) := by
  rw [← integral_sub (part_int _) (part_int _)]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (part_int _) (part_int _) h).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (changed_moment C hD hf _ _) hA

theorem change_affine (C : Cut d) (hD : D.Stochastic) (b : Budget) (m l : Counts d)
    (a : ℝ) (L : V d →L[ℝ] ℝ) :
    (∫ z, a + L z ∂partLaw C D b m l true) = a := by
  have h := part_centered C hD b m l true
  have := h.1
  have hi : Integrable (fun z => z) (partLaw C D b m l true) := atoms.integrable _ _ _
  rw [integral_add (integrable_const _) (part_int _),integral_const,probReal_univ,
    one_smul,L.integral_comp_comm hi,h.2.2.2.1,map_zero,add_zero]

theorem change_two (C : Cut d) (hD : D.Stochastic) (hf : Feasible b m l)
    (h : ContDiff ℝ ∞ f) (hA : 0 ≤ A)
    (hb : ∀ w, ‖iteratedFDeriv ℝ 2 f w‖ ≤ A*(1+‖w‖)^k) (x : V d) :
    |(∫ z, f (x+z) ∂partLaw C D b m l true) - f x| ≤
      A*(1+‖x‖)^k*(momentConstant d 1 k * (b.t*size (C.X b m) (C.U b m l))) := by
  have he := change_error (n := 1) C hD hf (by positivity) (taylor_two h hA hb x)
  rwa [change_affine C hD,pow_one] at he

end Trial
end Whittle
