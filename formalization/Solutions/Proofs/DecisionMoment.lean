/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.DecisionBalance

/-! # Uniform square exponential moment on the unnormalized decision flow -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Timed
open Real (exp exp_pos exp_le_exp)
namespace Epoch
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {σ : Selector d}
    {r s M c : ℝ} {h : ℕ} {ρ : TimedLaw d} {T : Table d} {π : Policy d b} {L : V d → ℝ}

theorem absorb (hs : 0 < s) (ht : s < 1) (hc : 0 < c) (x y : ℝ) (hy : 0 ≤ y) :
    exp (c*(1-s)^2*y^2) ≤ exp (c*(1-s)^2*x^2)*s + radial c (y-s*x)*(1-s) := by
  let e := c*(1-s)^2
  let z := max (y-s*x) 0 / (1-s)
  have hp := sub_pos.mpr ht
  have he : (1-s)*z = max (y-s*x) 0 := mul_div_cancel₀ _ hp.ne'
  have hl : y ≤ s*x+(1-s)*z := by rw [he]; linarith [le_max_left (y-s*x) 0]
  have ha : e*z^2 = c*(max (y-s*x) 0)^2 := by rw [← he,mul_pow]; unfold e; ring
  have hv : y^2 ≤ s*x^2 + (1-s)*z^2 := by
    nlinarith only [pow_le_pow_left₀ hy hl 2,
      mul_nonneg (mul_pos hs hp).le (sq_nonneg (x-z))]
  have hw : e*y^2 ≤ s*(e*x^2)+(1-s)*(e*z^2) := by
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ e by unfold e; positivity)]
  have hb := convexOn_exp.2 (Set.mem_univ (e*x^2)) (Set.mem_univ (e*z^2))
    hs.le hp.le (add_sub_cancel s 1)
  simp only [smul_eq_mul] at hb
  have hu := (exp_le_exp.mpr hw).trans hb
  rw [ha,mul_comm s,mul_comm (1-s)] at hu
  exact hu

def weight (C : Cut d) (b : Budget) (L : V d → ℝ) (a : ℝ) (m : Counts d) :=
  exp (a*(L (C.X b m))^2)

def length (C : Cut d) (b : Budget) (r : ℝ) (h : ℕ) (x : Pop d b) :=
  if ‖C.X b (counts x)‖ ≤ r/b.t then 1 else h

theorem transport (hD : D.Stochastic) (hs : 0 < s) (ht : s < 1) (hc : 0 < c)
    (hl : ∀ m, ValidCounts b m → 0 ≤ L (C.X b m))
    (he : ∀ x, nextError C D b π L s c x (length C b r h x) ≤ M)
    (x : Pop d b) :
    D.run π (fun _ y => weight C b L (c*(1-s)^2) (counts y)) (length C b r h x) [] x ≤
      weight C b L (c*(1-s)^2) (counts x)*s + M*(1-s) := by
  let W := weight C b L (c*(1-s)^2)
  let f := fun (_ : Past d b) (y : Pop d b) => radial c (L (C.X b (counts y))-s*L (C.X b (counts x)))
  have hv (u : Past d b) (y : Pop d b) :
      W (counts y) ≤ W (counts x)*s + f u y*(1-s) :=
    absorb hs ht hc _ _ (hl _ (counts_valid y))
  refine (Arm.run_mono hD π hv _ [] x).trans ?_
  rw [D.run_add,Arm.run_const hD,D.run_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (he x) (sub_nonneg.mpr ht.le)) _

theorem moment (hD : D.Stochastic) (hs : 0 < s) (ht : s < 1) (hc : 0 < c) (hM : 0 < M)
    (hl : ∀ m, ValidCounts b m → 0 ≤ L (C.X b m))
    (he : ∀ x, nextError C D b π L s c x (length C b r h x) ≤ M)
    (hh : 0 < h) (hp : Timed.Uses C b r h T π) (H : TimedInvariant C D b r h T ρ) :
    (∫ z, decision (weight C b L (c*(1-s)^2)) z ∂ρ.toMeasure) ≤ M := by
  let W := weight C b L (c*(1-s)^2)
  let g := fun m => W m*s+M*(1-s)
  have hb := H.decisions hh hp W g (transport hD hs ht hc hl he)
  have hf (z : Obs d) : decision g z ≤ decision W z*s+M*(1-s) := by
    by_cases hz : z.1 = 0
    · simp [decision,hz,g]
    · simp [decision,hz,mul_nonneg hM.le (sub_nonneg.mpr ht.le)]
  have ha := hb.trans (integral_mono (H.onSet.integrable _) (H.onSet.integrable _)
    (show decision g ≤ (fun z => decision W z*s+M*(1-s)) from hf))
  rw [integral_add (H.onSet.integrable _) (integrable_const _),integral_mul_const,
    integral_const,probReal_univ,one_smul] at ha
  change (∫ z, decision W z ∂ρ.toMeasure) ≤ M
  apply le_of_mul_le_mul_right _ (sub_pos.mpr ht)
  linarith only [ha]

end Epoch
end Whittle
