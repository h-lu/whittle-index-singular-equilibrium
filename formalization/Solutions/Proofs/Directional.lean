/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SmoothInput
public import Mathlib.Analysis.Calculus.Taylor

/-! # Taylor's theorem along affine lines, in Fréchet derivatives -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open scoped ContDiff
variable {d : ℕ} {f : V d → ℝ}

def diagonal (n : ℕ) (f : V d → ℝ) (x v : V d) : ℝ :=
  iteratedFDeriv ℝ n f x (fun _ => v)

theorem diagonal_smul (n : ℕ) (f : V d → ℝ) (x v : V d) (a : ℝ) :
    diagonal n f x (a • v) = a^n * diagonal n f x v := by
  unfold diagonal
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => a) (fun _ => v)]
  simp

theorem diagonal_two (f : V d → ℝ) (x v : V d) :
    diagonal 2 f x v = iteratedFDeriv ℝ 2 f x ![v,v] := by
  simp only [diagonal,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem diagonal_cont (hf : ContDiff ℝ ∞ f) (v : V d) :
    Continuous (fun x => diagonal 2 f x v) := by
  simp only [diagonal,iteratedFDeriv_two_apply]
  exact ((hf.fderiv_right (m := ∞) (by simp) |>.continuous_fderiv (by simp)).clm_apply
    continuous_const).clm_apply continuous_const

theorem line_diff (hf : ContDiff ℝ ∞ f) (x v : V d) :
    ContDiff ℝ ∞ (fun t : ℝ => f (x+t • v)) := hf.comp (by fun_prop : ContDiff ℝ ∞
      (fun t : ℝ => x+t • v))

theorem derivative_line (hf : ContDiff ℝ ∞ f) (x v : V d) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ => f (x+s • v)) t = diagonal n f (x+t • v) v := by
  let L := (1 : ℝ →L[ℝ] ℝ).smulRight v
  have hg : ContDiff ℝ ∞ (fun z => f (x+z)) := hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv n ((fun z => f (x+z)) ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right hg t (by simp),
    iteratedFDeriv_comp_add_left]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,L,diagonal]

theorem expansion_line (hf : ContDiff ℝ ∞ f) (x v : V d) (n : ℕ) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, f (x+v) =
      taylorWithinEval (fun s : ℝ => f (x+s • v)) n (Set.uIcc 0 1) 0 1 +
        diagonal (n+1) f (x+t • v) v / (n+1).factorial := by
  obtain ⟨t,ht,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) zero_ne_one
    ((line_diff hf x v).of_le (by simp)).contDiffOn
  rw [Set.uIoo_of_lt zero_lt_one] at ht
  rw [one_smul,derivative_line hf,sub_zero,one_pow,mul_one] at he
  exact ⟨t,ht,sub_eq_iff_eq_add'.mp he⟩

theorem taylor_line_step (hf : ContDiff ℝ ∞ f) (x v : V d) (n : ℕ) :
    taylorWithinEval (fun s : ℝ => f (x+s • v)) (n+1) (Set.uIcc 0 1) 0 1 =
      taylorWithinEval (fun s : ℝ => f (x+s • v)) n (Set.uIcc 0 1) 0 1 +
        diagonal (n+1) f x v / (n+1).factorial := by
  rw [taylorWithinEval_succ,iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc zero_ne_one)
       ((line_diff hf x v).of_le (by simp) |>.contDiffAt) Set.left_mem_uIcc,
       derivative_line hf,zero_smul,add_zero,sub_zero,one_pow,mul_one,smul_eq_mul,Nat.factorial_succ]
  simp [div_eq_inv_mul]

theorem expand_two (hf : ContDiff ℝ ∞ f) (x v : V d) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, f (x+v) = f x + fderiv ℝ f x v +
        diagonal 2 f (x+t • v) v / 2 := by
  obtain ⟨t,ht,he⟩ := expansion_line hf x v 1
  refine ⟨t,ht,?_⟩
  rw [taylor_line_step hf x v 0] at he
  simpa [taylor_within_zero_eval,diagonal,iteratedFDeriv_one_apply,Nat.factorial] using he

end Whittle
