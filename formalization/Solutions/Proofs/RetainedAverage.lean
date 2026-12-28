/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.AddChanges
public import Solutions.Proofs.SecondSampling

/-! # Averaging the retained expansion over the independent switched sum -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Lattice Concentration
namespace Trial
variable {d : ℕ} {C : Cut d} {D : Arm d} {y : V d} {b : Budget} {m l : Counts d}
    {A : ℝ}

theorem reverse_parts (h : C.Singular D) (hD : D.Stochastic) (hf : Feasible b m l)
    (g : V d → ℝ) (y : V d) :
    (∫ z, g (y+z) ∂xiLaw C D b m l) =
      ∫ v, ∫ z, g (y+v+z) ∂partLaw C D b m l false ∂partLaw C D b m l true := by
  have := (part_centered C hD b m l false).1
  have := (part_centered C hD b m l true).1
  have hi : Integrable (fun p => g (y+p.1+p.2))
      ((partLaw C D b m l false).prod (partLaw C D b m l true)) := by
    rw [← independent C hD]
    exact atoms.integrable _ _ _
  rw [separate h hD hf,integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae
    (ae_of_all _ fun _ => congrArg g (add_right_comm _ _ _)))

def switchMean (d : ℕ) := Real.exp ((1:ℝ)^2/rate d)*bound d

theorem switchMean_pos (hd : 0 < d) : 0 < switchMean d :=
  mul_pos (Real.exp_pos _) (bound_pos hd)

theorem switch_mean (C : Cut d) (hD : D.Stochastic) (hf : Feasible b m l) (y : V d) :
    (∫ z, 1+‖y+z‖ ∂partLaw C D b m l true) ≤ (1+‖y‖)*switchMean d := by
  have hh := ((part_tail C hD hf true).polynomial (rate_pos hD.1) 1).2
  simp only [pow_one,Nat.cast_one] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [← integral_const_mul]
  exact integral_mono (part_int _) (part_int _) (one_add_norm_le y)

theorem average_retained (h : C.Singular D) (hD : D.Stochastic) (hf : Feasible b m l)
    (hy : y ∈ tangent d) (f g p : V d → ℝ) (ha : 0 ≤ A)
    (he : ∀ a ∈ tangent d, |(∫ z, f (a+z) ∂partLaw C D b m l false) - g a - b.t*p a| ≤
      A*(1+‖a‖)) :
    |(∫ z, f (y+z) ∂xiLaw C D b m l) - (∫ v, g (y+v) ∂partLaw C D b m l true) -
      b.t*(∫ v, p (y+v) ∂partLaw C D b m l true)| ≤ A*((1+‖y‖)*switchMean d) := by
  rw [reverse_parts h hD hf,← integral_const_mul,← integral_sub (part_int _) (part_int _),
    ← integral_sub (part_int _) (part_int _)]
  refine abs_integral_le_integral_abs.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (switch_mean C hD hf y) ha))
  rw [← integral_const_mul]
  exact integral_mono_ae (part_int _) (part_int _)
    ((part_centered C hD b m l true).2.1.mono fun _ hv =>
      he _ ((tangent d).add_mem hy hv))

end Trial
end Whittle
