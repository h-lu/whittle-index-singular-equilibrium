/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CountLimits
public import Whittle.Support.Single

/-! # Conditional first moments and the induced one-arm occupation (§2) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {b : Budget} {D : Arm d}

theorem product_marginal {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (p : I → J → ℝ) (hp : ∀ i, ∑ j, p i j = 1) (i : I) (f : J → ℝ) :
    ∑ y : I → J, (∏ k, p k (y k)) * f (y i) = ∑ j, p i j * f j := by
  let w := fun k j => p k j * if k = i then f j else 1
  have hw (y : I → J) : (∏ k, w k (y k)) = (∏ k, p k (y k)) * f (y i) := by
    simp only [w, prod_mul_distrib, Fintype.prod_ite_eq' i (fun k => f (y k))]
  simp_rw [← hw, ← Fintype.prod_sum w]
  rw [prod_eq_single i]
  · simp [w]
  · intro k _ hk
    simp [w,hk,hp]
  · simp

namespace Arm

theorem step_marginal (hD : D.Stochastic) (x : Pop d b) (a : Move b)
    (j : Fin b.N) (f : State d → ℝ) :
    ∑ y, D.step x a y * f (y j) = ∑ i, D.P (act a j) (x j) i * f i :=
  product_marginal (fun k i => D.P (act a k) (x k) i) (fun _ => hD.total _ _) j f

theorem step_count_mean (hD : D.Stochastic) (x : Pop d b) (a : Move b) (k : State d) :
    ∑ y, D.step x a y * (counts y k : ℝ) =
    ∑ i, ∑ u, (groupSize (counts x) (activeCounts x a) i u : ℝ) * D.P u i k := by
  simp_rw [counts, ← sum_boole (R := ℝ), mul_sum]
  rw [sum_comm]
  have he (j : Fin b.N) :
      ∑ y, D.step x a y * (if y j = k then 1 else 0) = D.P (act a j) (x j) k := by
    rw [step_marginal hD x a j (fun i => if i = k then 1 else 0)]
    simp [mul_ite]
  simp_rw [he]
  simpa only [counts, nsmul_eq_mul] using Grouped.group_sum x a (fun i u => D.P u i k)

end Arm

namespace Support

def fraction (b : Budget) (z : Pair d) : Occupation d :=
  fun i a => (groupSize z.1 z.2 i a : ℝ) / b.N

theorem fraction_mass {z : Pair d} (h : Feasible b z.1 z.2) (i : State d) :
    ∑ a, fraction b z i a = proportions b z.1 i := by
  rw [Fintype.sum_bool]
  simp only [fraction, groupSize, Bool.false_eq_true, ↓reduceIte, Nat.cast_sub (h.2.1 _),
    proportions, vec, WithLp.ofLp_toLp]
  ring

theorem fraction_total {z : Pair d} (h : Feasible b z.1 z.2) :
    ∑ i, ∑ a, fraction b z i a = 1 := by
  simp_rw [fraction_mass h]
  exact h.1.simplex.2

theorem fraction_active {z : Pair d} (h : Feasible b z.1 z.2) :
    ∑ i, fraction b z i true = b.alpha := by
  simp only [fraction, groupSize, ↓reduceIte, ← sum_div, ← Nat.cast_sum, h.2.2, Budget.alpha]

theorem fraction_payoff (D : Arm d) (b : Budget) (z : Pair d) :
    D.payoffLP (fraction b z) = countReward D b z.1 z.2 := by
  simp only [fraction, Arm.payoffLP, countReward, sum_div, div_mul_eq_mul_div]

theorem fraction_successor (hD : D.Stochastic) {z : Pair d} (h : Feasible b z.1 z.2)
    (k : State d) :
    countNext D b (fun m => proportions b m k) z =
    ∑ i, ∑ a, fraction b z i a * D.P a i k := by
  rcases z with ⟨m,l⟩
  obtain ⟨x,a,rfl,rfl⟩ := Feasible.joint_lift (m := m) (l := l) h
  refine (countNext_eq D (fun m => proportions b m k) x a).trans ?_
  simp only [fraction, proportions, vec, WithLp.ofLp_toLp, mul_div_assoc',
    div_mul_eq_mul_div, ← sum_div]
  rw [Arm.step_count_mean hD]

def induced (b : Budget) (w : Pair d → ℝ) : Occupation d :=
  fun i a => ∑ z ∈ pairSet d b, w z * fraction b z i a

theorem induced_pair (b : Budget) (w : Pair d → ℝ) (r : Occupation d) :
    ∑ i, ∑ a, induced b w i a * r i a =
      ∑ z ∈ pairSet d b, w z * ∑ i, ∑ a, fraction b z i a * r i a := by
  simp only [induced, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm (s := pairSet d b)]
  exact sum_congr rfl fun i _ => sum_comm

theorem induced_payoff (D : Arm d) (b : Budget) (w : Pair d → ℝ) :
    D.payoffLP (induced b w) =
      ∑ z ∈ pairSet d b, w z * countReward D b z.1 z.2 := by
  unfold Arm.payoffLP
  rw [induced_pair b w (fun i a => D.r a i)]
  exact sum_congr rfl fun z _ => congrArg (w z * ·) (fraction_payoff D b z)

theorem induced_feasible (hD : D.Stochastic) {ρ : PMF (Pair d)}
    (h : D.StationaryOccupation b ρ) : D.feasibleLP b.alpha (induced b (fun z => (ρ z).toReal)) := by
  refine ⟨fun i a => sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg
    (div_nonneg (Nat.cast_nonneg _) b.N_real.le), fun k => ?_, ?_, ?_⟩
  · rw [induced_pair b _ (fun i a => D.P a i k)]
    simp only [induced]
    rw [sum_comm]
    refine Eq.trans ?_ ((h.test (fun m => proportions b m k)).trans ?_)
    · apply sum_congr rfl
      intro z hz
      rw [← mul_sum, fraction_mass (mem_pairSet.mp hz)]
    · exact sum_congr rfl fun z hz =>
        congrArg ((ρ z).toReal * ·) (fraction_successor hD (mem_pairSet.mp hz) k)
  · have he := induced_pair b (fun z => (ρ z).toReal) (fun _ _ => 1)
    simp only [mul_one] at he
    rw [he, ← h.onSet.total]
    exact sum_congr rfl fun z hz => by rw [fraction_total (mem_pairSet.mp hz), mul_one]
  · unfold induced
    rw [sum_comm]
    calc
      _ = ∑ z ∈ pairSet d b, (ρ z).toReal * b.alpha := by
        exact sum_congr rfl fun z hz => by rw [← mul_sum, fraction_active (mem_pairSet.mp hz)]
      _ = _ := by rw [← sum_mul, h.onSet.total, one_mul]

end Support
end Whittle
