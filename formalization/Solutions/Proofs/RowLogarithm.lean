/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RowCumulants

/-! # The retained multiplicities give the covariance, skew and fourth cumulant terms -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Whittle.Fourier
namespace Support.Lattice
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}

def mixRow (C : Cut d) (D : Arm d) (g : V d → V d → ℂ) (x v : V d) :=
  ∑ i, (x i:ℂ) * g (rowP C D i) v

def firstLog (C : Cut d) (D : Arm d) (w v : V d) :=
  mixRow C D cum2 w v + mixRow C D cum3 C.p v

def secondLog (C : Cut d) (D : Arm d) (w v : V d) :=
  mixRow C D cum3 w v + mixRow C D cum4 C.p v

def secondFactor (C : Cut d) (D : Arm d) (w v : V d) :=
  secondLog C D w v + firstLog C D w v ^ 2 / 2

def logSum (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) (v : V d) :=
  ∑ i, (copies C m l i : ℂ)*Complex.log (single (rowP C D i) (b.t • v))

def normalLog (C : Cut d) (D : Arm d) (v : V d) : ℂ := -(quad (C.cov D) v : ℂ)/2

theorem normal_log_sum (C : Cut d) (hD : D.Stochastic) (v : V d) :
    normalLog C D v = mixRow C D cum2 C.p v := by
  rw [normalLog,quad,Cut.cov,linear_sum,dot_sum,mixRow]
  simp only [linear_smul,dot_smul,Complex.ofReal_sum,Complex.ofReal_mul,← sum_neg_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  rw [rowP,cum2_eq (hD.2 i (C.high i)),quad]
  ring

theorem exp_sum_log (C : Cut d) (hD : D.Stochastic) (b : Budget) (m l : Counts d)
    (v : V d) (hv : 2*‖b.t • v‖ ≤ 1/2) :
    Complex.exp (logSum C D b m l v) = charFun (partLaw C D b m l false) v := by
  rw [retained_product C hD,logSum,Complex.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [rowP,Complex.exp_nat_mul,Complex.exp_log (single_log (hD.2 i (C.high i)) _ hv).1]

def logTerms (p u : V d) := cum2 p u + cum3 p u + cum4 p u

theorem collect_terms (C : Cut d) (hD : D.Stochastic) (hf : Feasible b m l) (v : V d) :
    let w := C.X b m - C.U b m l
    (∑ i, (copies C m l i:ℂ)*logTerms (rowP C D i) (b.t • v)) =
      normalLog C D v + b.t*firstLog C D w v + (b.t:ℂ)^2*secondLog C D w v +
      (b.t:ℂ)^3*mixRow C D cum4 w v := by
  simp only [normal_log_sum C hD,firstLog,secondLog,mixRow,mul_add,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi : (copies C m l i:ℂ)*(b.t:ℂ)^2 =
      (C.p i:ℂ) + b.t*((C.X b m - C.U b m l) i:ℂ) := by
    rw [PiLp.sub_apply]
    exact_mod_cast copy_fraction C hf i
  rw [logTerms,cum2_smul,cum3_smul,cum4_smul]
  linear_combination (cum2 (rowP C D i) v + b.t*cum3 (rowP C D i) v +
    (b.t:ℂ)^2*cum4 (rowP C D i) v) * hi

theorem retained_weight (C : Cut d) (hf : Feasible b m l) :
    ∑ i, (copies C m l i:ℝ)*b.t^2 ≤ 1 := by
  simp only [b.t_sq,← div_eq_mul_inv]
  rw [← fraction_total (z := (m,l)) hf]
  exact sum_le_sum fun i _ => single_le_sum (f := fraction b (m,l) i)
    (fun j _ => Trial.fraction_pos b m l i j) (mem_univ (C.high i))

theorem log_error (C : Cut d) (hD : D.Stochastic) (hf : Feasible b m l)
    (v : V d) (hv : 2*‖b.t • v‖ ≤ 1/2) :
    let w := C.X b m - C.U b m l
    ‖logSum C D b m l v - (normalLog C D v + b.t*firstLog C D w v +
      (b.t:ℂ)^2*secondLog C D w v + (b.t:ℂ)^3*mixRow C D cum4 w v)‖ ≤
      3*b.t^3*(2*‖v‖)^5 := by
  dsimp only
  rw [← collect_terms C hD hf,logSum,← sum_sub_distrib]
  have ht := b.t_pos
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity) (retained_weight C hf))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub,norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (single_log (hD.2 i (C.high i)) _ hv).2
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  ring

end Support.Lattice
end Whittle
