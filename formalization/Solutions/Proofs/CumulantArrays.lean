/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.DerivativeArrays

/-! # Real homogeneous coefficient arrays through the fourth cumulant -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Whittle.Fourier
namespace Support.Lattice.Terms
variable {d k n : ℕ} (R : Roots d k) (C : Cut d) (D : Arm d)

def moment (n : ℕ) (p : V d) : Terms k n :=
  ∑ i, p i • tensor n (R.coordinates (e i-p))

def two (p : V d) := (2:ℝ)⁻¹ • moment R 2 p

def three (p : V d) := (6:ℝ)⁻¹ • moment R 3 p

def four (p : V d) := (24:ℝ)⁻¹ • moment R 4 p -
  (2:ℝ)⁻¹ • join (two R p) (two R p)

def mix (C : Cut d) (D : Arm d) (A : V d → Terms k n) (x : V d) : Terms k n :=
  ∑ i, x i • A (rowP C D i)

theorem eval_moment (n : ℕ) (p : V d) (s : V k) : eval (moment R n p) s = raw n p (R.freq s) := by
  simp only [moment,eval_sum,eval_smul,eval_tensor,raw]

theorem eval_two (p : V d) (s) : eval (two R p) s = cum2 p (R.freq s) := by
  simp only [two,eval_smul,eval_moment,cum2,div_eq_inv_mul,Complex.ofReal_inv,Complex.ofReal_ofNat]

theorem eval_three (p : V d) (s) : eval (three R p) s = cum3 p (R.freq s) := by
  simp only [three,eval_smul,eval_moment,cum3,div_eq_inv_mul,Complex.ofReal_inv,Complex.ofReal_ofNat]

theorem eval_four (p : V d) (s) : eval (four R p) s = cum4 p (R.freq s) := by
  simp only [four,eval_sub,eval_smul,eval_moment,eval_join,eval_two,cum4,div_eq_inv_mul,
    Complex.ofReal_inv,Complex.ofReal_ofNat,pow_two]

theorem eval_mix (A : V d → Terms k n) (g : V d → V d → ℂ)
    (ha : ∀ p s, eval (A p) s = g p (R.freq s)) (x : V d) (s : V k) :
    eval (mix C D A x) s = mixRow C D g x (R.freq s) := by
  simp only [mix,eval_sum,eval_smul,ha,mixRow]

def pack (a : Terms k 2) (b c : Terms k 3) (e : Terms k 4) : Coefficients k :=
  Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons c (Fin.cons (e + (2:ℝ)⁻¹ • join (n := 2) (m := 2) a a)
    (Fin.cons (join (n := 2) (m := 3) a b) (Fin.cons ((2:ℝ)⁻¹ • join (n := 3) (m := 3) b b) (fun i => Fin.elim0 i)))))))

def total (a : Coefficients k) (s : V k) := ∑ j, eval (a j) s

theorem eval_pack (a : Terms k 2) (b c : Terms k 3) (e : Terms k 4) (s : V k) :
    total (pack a b c e) s = eval c s + eval e s + (eval a s + eval b s)^2/2 := by
  simp only [total,Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,pack,Fin.cons_zero,
    Fin.cons_succ,eval_zero,eval_add,eval_join,eval_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  ring

def second (w : V d) :=
  pack (mix C D (two R) w) (mix C D (three R) C.p)
    (mix C D (three R) w) (mix C D (four R) C.p)

theorem eval_second (w : V d) (s : V k) :
    total (second R C D w) s = secondFactor C D w (R.freq s) := by
  rw [second,eval_pack,eval_mix R C D _ _ (eval_two R),eval_mix R C D _ _ (eval_three R),
    eval_mix R C D _ _ (eval_three R),eval_mix R C D _ _ (eval_four R)]
  rfl

end Support.Lattice.Terms
end Whittle
