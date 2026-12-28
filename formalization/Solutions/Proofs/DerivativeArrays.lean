/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FirstDensity

/-! # Concatenating homogeneous derivative symbols in root coordinates -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Whittle.Fourier
namespace Support.Lattice
variable {d k n m : ℕ} {C : Cut d} {D : Arm d} {R : Roots d k} {φ : V k → ℝ}

abbrev Terms (k n : ℕ) := (Fin n → State k) → ℝ

namespace Terms

def eval (a : Terms k n) (s : V k) :=
  ∑ w, (a w:ℂ) * derivSymbol (fun j => e (w j)) s

def join (a : Terms k n) (b : Terms k m) : Terms k (n+m) :=
  fun w => a (fun j => w (Fin.castAdd m j)) * b (fun j => w (Fin.natAdd n j))

theorem eval_zero (s : V k) : eval (0 : Terms k n) s = 0 := by simp [eval]

theorem eval_add (a b : Terms k n) (s) : eval (a+b) s = eval a s + eval b s := by
  simp [eval,add_mul,sum_add_distrib]

theorem eval_sub (a b : Terms k n) (s) : eval (a-b) s = eval a s - eval b s := by
  simp [eval,sub_mul,sum_sub_distrib]

theorem eval_smul (r : ℝ) (a : Terms k n) (s) :
    eval (r • a) s = (r:ℂ)*eval a s := by
  simp [eval,mul_sum,mul_assoc]

theorem eval_sum {ι : Type*} [Fintype ι] (a : ι → Terms k n) (s) :
    eval (∑ i, a i) s = ∑ i, eval (a i) s := by
  simp only [eval,Finset.sum_apply,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]

theorem eval_join (a : Terms k n) (b : Terms k m) (s : V k) :
    eval (join a b) s = eval a s * eval b s := by
  unfold eval
  rw [← Equiv.sum_comp (Fin.appendEquiv n m),Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  change (join a b (Fin.append v w):ℂ) *
    derivSymbol (fun i => e (Fin.append v w i)) s = _
  unfold derivSymbol
  rw [Fin.prod_univ_add]
  simp only [join,Fin.append_left,Fin.append_right,Complex.ofReal_mul]
  ring

def tensor (n : ℕ) (z : V k) : Terms k n := fun w => ∏ i, -z (w i)

theorem eval_tensor (R : Roots d k) (n : ℕ) (x : V d) (s : V k) :
    eval (tensor n (R.coordinates x)) s = argI (R.freq s) x ^ n := by
  have he : argI (R.freq s) x =
      ∑ i, ((-R.coordinates x i:ℝ):ℂ) * (-argI ((2*Real.pi) • s) (e i)) := by
    rw [argI,R.freq_dot]
    simp only [argI,dot_e,PiLp.smul_apply,smul_eq_mul]
    simp only [dot,Complex.ofReal_sum,
      Complex.ofReal_neg,neg_mul_neg,Complex.ofReal_mul,sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hh (q : ℂ) : q^n = ∏ _i : Fin n, q := by simp
  rw [he,hh]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => State k)]
  simp only [prod_mul_distrib,eval,tensor,derivSymbol,Complex.ofReal_prod]

theorem rep (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D) (hφ : R.density C D φ)
    (a : Terms k n) : Rep (R.normalCF C D) (eval a)
      (fun z => ∑ w, a w * iteratedFDeriv ℝ n φ z (fun j => e (w j))) :=
  Rep.sum fun w => (hR.deriv_rep hS h hφ (fun j => e (w j))).mul (a w)

end Terms
end Support.Lattice
end Whittle
