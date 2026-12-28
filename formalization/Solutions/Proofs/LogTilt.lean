/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogNoise

/-! # Mean shifts of the categorical rows at bounded quadratic cost -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Draw Support Support.Logarithmic
namespace LogArm

variable {b : Budget}

def ε : ℝ := 1/3000

theorem ε_pos : 0 < ε := by norm_num [ε]

theorem row_min (a : Bool) (i j : State 4) : ε ≤ arm.P a i j := by
  fin_cases i <;> fin_cases j <;> cases a <;> norm_num [ε,arm,passive,split]

def shift (z : V 2) : State 4 → ℝ := ![-z 0,z 1,0,z 0-z 1]
def tilt (p : Table b) (z : V 2) : Table b := fun i j => p i j + shift z j

theorem shift_bound (z : V 2) (j : State 4) : |shift z j| ≤ 2 * ‖z‖ := by
  have h₀ := abs_coord z 0
  have h₁ := abs_coord z 1
  have h := abs_sub (z 0) (z 1)
  fin_cases j <;> simp [shift] <;> linarith [norm_nonneg z]

theorem tilt_ok {p : Table b} (hp : Rows p) (hl : ∀ i j, ε ≤ p i j)
    {z : V 2} (hz : 2 * ‖z‖ ≤ ε) : Rows (tilt p z) := by
  constructor
  · intro i j
    have h := (abs_le.mp (shift_bound z j)).1
    unfold tilt
    linarith [hl i j]
  · intro i
    simp only [tilt,sum_add_distrib,hp.total]
    norm_num [shift,Fin.sum_univ_four]

theorem noise_shift (p : Table b) (s : Finset (Fin b.N)) (z : V 2) (y : Pop 4 b) :
    noise (tilt p z) s y = noise p s y - (b.t * s.card) • z := by
  have h (i) : avg (tilt p z i) = avg (p i) + z := by
    ext k
    fin_cases k <;> simp [avg,tilt,shift] <;> ring
  simp only [noise,h,← sub_sub,sum_sub_distrib,sum_const,smul_sub,mul_smul,Nat.cast_smul_eq_nsmul]

theorem tilt_cost {p : Table b} (hp : Rows p) (hl : ∀ i j, ε ≤ p i j)
    {z : V 2} {D : ℝ} (hz : 2 * ‖z‖ ≤ ε) (hd : ‖z‖ ≤ D / √b.N) :
    ∑ y, (joint (tilt p z) y)^2 / joint p y ≤
      Real.exp (Fintype.card (State 4) * ((2*D)^2 / ε)) := by
  refine cost hp (tilt_ok hp hl hz) ε_pos hl ?_
  intro i j
  simp only [tilt,add_sub_cancel_left]
  have hh := (shift_bound z j).trans (mul_le_mul_of_nonneg_left hd (show 0 ≤ (2:ℝ) by norm_num))
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq ?_
  rw [← mul_div_assoc,div_pow,Real.sq_sqrt b.N_real.le]

def shiftTo (s : Finset (Fin b.N)) (z : V 2) := (b.t * s.card : ℝ)⁻¹ • z

theorem shiftTo_bound {s : Finset (Fin b.N)} {δ R : ℝ} (hδ : 0 < δ)
    (hs : δ * b.N / 2 ≤ s.card) {z : V 2} (hz : ‖z‖ ≤ R) :
    ‖shiftTo s z‖ ≤ (2 * R / δ) / √b.N := by
  have hn := b.N_real
  have ht := b.sqrt_pos
  have hc : (0:ℝ) < s.card := lt_of_lt_of_le (by positivity) hs
  rw [shiftTo,norm_smul,Real.norm_eq_abs,abs_of_pos (by exact inv_pos.mpr (mul_pos b.t_pos hc)),
    ← div_eq_inv_mul,Budget.t,div_le_div_iff₀ (by positivity) ht]
  field_simp
  rw [Real.sq_sqrt hn.le]
  nlinarith [mul_le_mul_of_nonneg_left hs ((norm_nonneg z).trans hz),
    mul_le_mul_of_nonneg_right hz (mul_nonneg hδ.le hn.le)]

end LogArm
end Whittle
