/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TensorMoments

/-! # The signed cubic term and the fourth-order Taylor remainder -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Lattice
open scoped ContDiff
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}
    {A B : ℝ} {f : V d → ℝ}

def cubicPolynomial (f : V d → ℝ) (x z : V d) :=
  f x + fderiv ℝ f x z + diagonal 2 f x z / 2 + diagonal 3 f x z / 6

theorem expand_four (hf : ContDiff ℝ ∞ f) (x v : V d) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, f (x+v) = cubicPolynomial f x v +
        diagonal 4 f (x+t • v) v / 24 := by
  obtain ⟨t,ht,he⟩ := expansion_line hf x v 3
  refine ⟨t,ht,?_⟩
  rw [taylor_line_step hf x v 2,taylor_line_step hf x v 1,taylor_line_step hf x v 0] at he
  rw [show diagonal (0+1) f x v = fderiv ℝ f x v by
    change diagonal 1 f x v = _
    rw [diagonal,iteratedFDeriv_one_apply]] at he
  norm_num [taylor_within_zero_eval,cubicPolynomial,Nat.factorial] at he ⊢
  exact he

theorem taylor_four (h : ContDiff ℝ ∞ f) (hA : 0 ≤ A)
    (hf : ∀ w, ‖iteratedFDeriv ℝ 4 f w‖ ≤ A*(1+‖w‖)^1) (x z : V d) :
    |f (x+z) - cubicPolynomial f x z| ≤ A*(1+‖x‖)^1*(‖z‖^(2*2)*(1+‖z‖)^1) := by
  obtain ⟨t,ht,he⟩ := expand_four h x z
  rw [he,add_sub_cancel_left,abs_div,abs_of_pos (show (0:ℝ)<24 by norm_num)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans (diagonal_bound hA hf x z ht)

namespace Trial

theorem change_polynomial (C : Cut d) (hD : D.Stochastic) (b : Budget) (m l : Counts d)
    (f : V d → ℝ) (x : V d) :
    (∫ z, cubicPolynomial f x z ∂partLaw C D b m l true) =
      f x + b.t*contract2 (plus C D (C.U b m l)) f x / 2 +
      (∫ z, diagonal 3 f x z ∂partLaw C D b m l true) / 6 := by
  unfold cubicPolynomial
  rw [integral_add (part_int _) (part_int _),integral_add (part_int _) (part_int _),
    integral_div,integral_div,change_affine C hD,change_cov_term C hD]

theorem change_four (C : Cut d) (hD : D.Stochastic) (hf : Feasible b m l)
    (h : ContDiff ℝ ∞ f) (hA : 0 ≤ A)
    (h4 : ∀ w, ‖iteratedFDeriv ℝ 4 f w‖ ≤ A*(1+‖w‖)^1)
    (x : V d) :
    let s := size (C.X b m) (C.U b m l)
    |(∫ z, f (x+z) ∂partLaw C D b m l true) - f x -
      b.t*contract2 (plus C D (C.U b m l)) f x / 2| ≤
      A*(1+‖x‖)*(momentConstant d 2 1 * (b.t*s)^2) +
      (d:ℝ)^3*(d*b.t^2*s * ‖iteratedFDeriv ℝ 3 f x‖) := by
  have he := change_error (n := 2) C hD hf (by positivity) (taylor_four h hA h4 x)
  rw [change_polynomial C hD,pow_one] at he
  rw [sub_sub]
  refine (abs_sub_le _ _ _).trans (add_le_add he ?_)
  rw [add_sub_cancel_left,abs_div,abs_of_pos (show (0:ℝ) < 6 by norm_num)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans (change_skew C hD b m l f x)

end Trial
end Whittle
