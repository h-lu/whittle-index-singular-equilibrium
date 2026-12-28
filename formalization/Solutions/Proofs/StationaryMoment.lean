/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Block
public import Solutions.Proofs.StationaryRun

/-! # Absorbing half the old deviation in a stationary block -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Concentration
open Real (exp exp_pos exp_le_exp)
variable {d : ℕ} {D : Arm d} {b : Budget} {π : CountLaw d} {p : V d} {q c C : ℝ}

namespace Concentration

theorem absorb (hc : 0 < c) (b : Budget) (x y s : ℝ) :
    2 * mg (c/4) b (y-2*s) ≤ mg (c/4) b (x-2*s) + mg c b (y-x/2-s) := by
  let u := max (x-2*s) 0
  let v := max (y-x/2-s) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hv : 0 ≤ v := le_max_right _ _
  have h : max (y - 2*s) 0 ≤ u/2 + v := max_le
    (by linarith [(show x-2*s ≤ u from le_max_left ..),(show y-x/2-s ≤ v from le_max_left ..)])
    (by positivity)
  have hs : (max (y-2*s) 0)^2 ≤ (1/2)*u^2 + (1/2)*(2*v)^2 := by
    linarith [pow_le_pow_left₀ (le_max_right _ _) h 2,sq_nonneg (u-2*v)]
  let a := c/4*b.N
  have ha : 0 < a := by unfold a; have := b.N_real; positivity
  have he : a * (max (y-2*s) 0)^2 ≤ (1/2)*(a*u^2) + (1/2)*(c*b.N*v^2) := by
    exact (mul_le_mul_of_nonneg_left hs ha.le).trans_eq (by unfold a; ring)
  have hh := convexOn_exp.2 (Set.mem_univ (a*u^2)) (Set.mem_univ (c*b.N*v^2))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hh
  have hb := (exp_le_exp.mpr he).trans hh
  change 2 * exp (a * (max (y-2*s) 0)^2) ≤ exp (a*u^2) + exp (c*b.N*v^2)
  linarith

def tailTest (b : Budget) (p : V d) (q c C : ℝ) (m : Counts d) :=
  mg c b (‖proportions b m-p‖ - C*|b.alpha-q|)

def ShiftBound (D : Arm d) (q : ℝ) (p : V d) (c C : ℝ) : Prop :=
  0 < c ∧ 0 < C ∧ ∀ (b : Budget) (π : CountLaw d), D.StationaryW b π →
    ∫ m, tailTest b p q c C m ∂π.toMeasure ≤ C

theorem shift_bound (hD : D.Stochastic) (hh : D.Halving q p) :
    ∃ c C, ShiftBound D q p c C := by
  obtain ⟨n,c,C,_,hc,hC,h⟩ := block hD hh
  refine ⟨c/4,2*C,by positivity,by positivity,fun b π H => ?_⟩
  let f := tailTest b p q (c/4) (2*C)
  have hv (x : Pop d b) :
      D.run wip (fun _ y => f (counts y) * 2) n [] x ≤ f (counts x) + C := by
    let g := fun (_ : Past d b) (y : Pop d b) => mg c b
      (‖state y-p‖ - ‖state x-p‖/2 - C*|b.alpha-q|)
    have he (u : Past d b) (y : Pop d b) : f (counts y) * 2 ≤ f (counts x) + g u y := by
      unfold f tailTest
      rw [mul_comm _ (2:ℝ),mul_assoc 2]
      exact absorb hc b ‖state x-p‖ ‖state y-p‖ _
    refine (Arm.run_mono hD wip he n [] x).trans ?_
    rw [D.run_add,Arm.run_const hD]
    exact add_le_add_right (h _ _) _
  have ha := H.compare n (f := fun m => f m * 2) (g := fun m => f m + C) hv
  rw [integral_mul_const,integral_add (H.onSet.integrable f) (integrable_const _),
    integral_const] at ha
  simp only [probReal_univ,one_smul] at ha
  change ∫ m, f m ∂π.toMeasure ≤ 2 * C
  linarith

end Concentration
end Whittle
