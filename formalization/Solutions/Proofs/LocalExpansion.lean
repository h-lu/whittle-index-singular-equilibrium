/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ResidualIdentity

/-! # Two-term discrepancy on bounded action and state balls -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
open Real (exp exp_pos)
variable {A B c t r s : ℝ}

def radiusError (A c t r : ℝ) := expQuad A r * t^2 + A*t*exp (-c*r^2)

theorem radiusError_eq (A c t r : ℝ) :
    radiusError A c t r = A*(t^2 * exp (A*r^2) + t*exp (-c*r^2)) := by
  unfold radiusError expQuad
  ring

theorem radiusError_add (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : 0 ≤ t) (c r : ℝ) :
    expQuad A r*t^2 + radiusError B c t r ≤ radiusError (A+B) c t r := by
  unfold radiusError expQuad
  rw [← add_assoc,← add_mul,add_mul A B (exp _),add_mul A B t,add_mul (A*t) (B*t)]
  apply add_le_add
  · gcongr
    · exact le_add_of_nonneg_right hB
    · exact le_add_of_nonneg_left hA
  exact le_add_of_nonneg_left (by positivity)

theorem radiusError_mono (hA : 0 ≤ A) (h : A ≤ B) (ht : 0 ≤ t) (c r : ℝ) :
    radiusError A c t r ≤ radiusError B c t r := by
  unfold radiusError
  exact add_le_add (mul_le_mul_of_nonneg_right (expQuad_mono hA h r) (sq_nonneg _))
    (by gcongr)

theorem polynomial_radius {k : ℕ} (hA : 0 ≤ A) (hs : 1 ≤ s) (hr : s ≤ r) (t : ℝ) :
    A*t^2*s^k ≤ expQuad (A+k) r * t^2 := by
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine le_trans ?_ (expQuad_combine hA (le_add_of_nonneg_right (Nat.cast_nonneg k))
    (le_add_of_nonneg_left hA) r)
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by linarith)
    (show s ≤ 1+r by linarith) k).trans (poly_gauss (hs.trans hr) k)) hA

theorem Proofs.localExpansion : LocalExpansionGoal := by
  intro d D C ν H R hR
  obtain ⟨A,k,hA,ha⟩ := Proofs.oneStep _ _ _ _ _ H R hR
  obtain ⟨B,c,j,hB,hc,hb⟩ := Proofs.secondSampling _ _ _ _ _ H R hR
  refine ⟨A+k+B,c,by positivity,hc,?_⟩
  intro b hw m l hf
  dsimp only
  intro r hr
  have ht := b.t_pos
  rw [← radiusError_eq]
  refine (discrepancy_errors C D ν .optimum b m l).trans ?_
  refine le_trans ?_ (radiusError_add (by positivity : 0 ≤ A+(k:ℝ)) hB.le ht.le c r)
  refine add_le_add (((ha b hw).2 m l hf).trans (polynomial_radius hA.le
    (size_one _ _) hr b.t)) ?_
  refine (mul_le_mul_of_nonneg_left ((hb b hw m l hf).2 rfl _ hr) ht.le).trans_eq ?_
  unfold radiusError expQuad
  ring

end Whittle
