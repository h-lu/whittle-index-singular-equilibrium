/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.NodeMass

/-! # Absorbing the order-three remainder by a polynomial envelope without logarithmic loss -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support.Lattice

theorem mass_interpolation {k : ℕ} {m g h t q E P A B M : ℝ}
    (ht : 0 < t) (hu : t ≤ 1) (hq : 1 ≤ q) (hE : 1 ≤ E) (hm : 0 ≤ m)
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hp : m*q^(k+3) ≤ P) (ha : |g| * q^(k+3) ≤ A) (hb : |h| * q^(k+3) ≤ B*E)
    (he : |m/t^k - g - t^2*h| ≤ M*t^3*E) :
    |m/t^k - g| * q ≤ (P+A+B+M)*t^2*E := by
  have hq' := zero_lt_one.trans_le hq
  have hE' := zero_lt_one.trans_le hE
  by_cases hx : t*q ≤ 1
  · have hh := (mul_le_mul_of_nonneg_left (le_self_pow₀ hq (by omega : k+3 ≠ 0))
      (abs_nonneg h)).trans hb
    have hi := (abs_sub_le (m/t^k-g) (t^2*h) 0)
    rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (sq_nonneg t)] at hi
    have h₁ := mul_le_mul_of_nonneg_right (hi.trans (add_le_add he le_rfl)) hq'.le
    have h₂ := mul_le_mul_of_nonneg_left hx (show 0 ≤ M*t^2*E by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hh (sq_nonneg t)
    linarith only [h₁,h₂,h₃,show 0 ≤ (P+A)*t^2*E by positivity]
  have hh : |m/t^k-g| ≤ (m+|g|)/t^k := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ m/t^k),add_div]
    exact add_le_add le_rfl (le_div_self (abs_nonneg _) (by positivity)
      (pow_le_one₀ ht.le hu))
  refine (mul_le_mul_of_nonneg_right hh hq'.le).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hx' := one_le_pow₀ (le_of_not_ge hx : 1 ≤ t*q) (n := k+2)
  refine le_trans (le_mul_of_one_le_right (by positivity) hx') ?_
  calc
    _ = ((m+|g|)*q^(k+3)) * (t^2*t^k) := by rw [mul_pow,pow_succ q,pow_add t]; ring
    _ ≤ (P+A)*(t^2*t^k) := by
      rw [add_mul m]
      exact mul_le_mul_of_nonneg_right (add_le_add hp ha) (by positivity)
    _ ≤ (P+A+B+M)*(t^2*t^k)*E := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hE)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end Support.Lattice
end Whittle
