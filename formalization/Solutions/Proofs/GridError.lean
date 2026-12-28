/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.GridSums

/-! # Reduction of the integration error to symmetric cell differences -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support.Lattice.Grid
variable {k : ℕ} {a : V k} {t F G : ℝ} {f g : V k → ℝ}

theorem sum_gap (hf : SumAt a t f F) (hi : Integrable f) (ht : 0 < t) :
    HasSum (fun n => ∫ w in cell 0 t, midGap f w (node a t n))
      ((∫ x, f x)+(∫ x, f x)-2*F) := by
  have he := ((tile_sum hi ht a).add (reflected_sum hi ht a)).sub (HasSum.mul_left 2 hf)
  have := cell_finite (0 : V k) t
  refine (show HasSum _ _ from he).congr_fun fun n => ?_
  dsimp only [tile,midGap]
  rw [integral_sub (f := fun w => f (node a t n+w)+f (node a t n-w))
    (((hi.comp_add_left _).add (hi.comp_sub_left _)).integrableOn)
    (integrable_const _),integral_add (hi.comp_add_left _).integrableOn
    (hi.comp_sub_left _).integrableOn,setIntegral_const,cell_real _ ht,smul_eq_mul]
  ring

theorem sum_error (hf : SumAt a t f F) (hi : Integrable f) (ht : 0 < t)
    (hg : SumAt a t g G) (he : ∀ z, ∀ w ∈ cell 0 t, |midGap f w z| ≤ g z) :
    |F - ∫ x, f x| ≤ G := by
  have hh := sum_gap hf hi ht
  have hl : ‖(∫ x, f x)+(∫ x, f x)-2*F‖ ≤ G := by
    rw [← hh.tsum_eq]
    refine (norm_tsum_le_tsum_norm hh.summable.norm).trans
      (hasSum_le ?_ hh.summable.norm.hasSum hg)
    intro n
    have hm : volume (cell (0 : V k) t) < ∞ := by rw [cell_vol]; finiteness
    refine (norm_setIntegral_le_of_norm_le_const hm (C := g (node a t n))
      (fun w hw => (Real.norm_eq_abs _).trans_le (he _ w hw))).trans_eq ?_
    rw [cell_real _ ht,mul_comm]
  rw [Real.norm_eq_abs,abs_le] at hl
  rw [abs_le]
  constructor <;> linarith

end Support.Lattice.Grid
end Whittle
