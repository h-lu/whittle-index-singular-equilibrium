/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SplitGenerating

/-! # The exact two-cell conditional probability at a fixed labeled move -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Polynomial
namespace Arm
variable {d : ℕ} {b : Budget} {D : Arm d} {i j : State d} {p : ℝ}

theorem coeff_binomial (p : ℝ) (n l : ℕ) :
    ((C p * X + C (1-p))^n).coeff l =
      (n.choose l : ℝ) * p^l * (1-p)^(n-l) := by
  rw [add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply,mul_pow,← C_pow, ← C_eq_natCast,coeff_mul_C,coeff_C_mul_X_pow]
  rw [sum_eq_single l]
  · simp only [ite_true]; ring
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hl
    simp only [mem_range, Nat.not_lt] at hl
    simp [Nat.choose_eq_zero_of_lt (show n < l by omega)]

theorem split_step (hD : D.Stochastic) (hne : i ≠ j)
    (hp : ∀ a k, D.P a k j = p * (1-D.P a k i)) (x : Pop d b) (a : Move b) (k l : ℕ) :
    ∑ y, (if counts y i = k ∧ counts y j = l then D.step x a y else 0) =
      (∑ y, if counts y i = k then D.step x a y else 0) *
        ((↑((b.N-k).choose l) : ℝ) * p^l * (1-p)^(b.N-k-l)) := by
  let T := C p * X + C (1-p)
  let F := (C : ℝ[X] →+* ℝ[X][X]).comp C
  have he : ∑ y, C (C (D.step x a y) * X ^ counts y j) * X ^ counts y i =
      ∑ y, C (C (D.step x a y) * T ^ (b.N - counts y i)) * X ^ counts y i := by
    have h := split_gen F hD hne hp x a X (C X)
    simp only [T,F,map_add,map_mul,map_pow,map_sub,map_one,RingHom.comp_apply] at h ⊢
    exact h
  have hc := congrArg (fun r : ℝ[X][X] => lcoeff ℝ l (lcoeff ℝ[X] k r)) he
  simp only [map_sum,lcoeff_apply,coeff_C_mul_X_pow] at hc
  rw [sum_mul]
  refine Eq.trans ?_ (hc.trans ?_)
  · apply sum_congr rfl
    intro y _
    by_cases hy : counts y i = k
    · simp [hy,eq_comm]
    · simp [hy,Ne.symm hy]
  · apply sum_congr rfl
    intro y _
    by_cases hy : counts y i = k
    · simp only [hy,ite_true,coeff_C_mul, T, coeff_binomial]
    · simp [hy,Ne.symm hy]

end Arm
end Whittle
