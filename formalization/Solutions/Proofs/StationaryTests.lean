/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CountAverages

/-! # State marginals and balance as identities of conditional expectations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {b : Budget} {D : Arm d}
variable {ρ : PMF (Pair d)}

theorem pair_marginal {X Y : Type*} [DecidableEq X] {p : PMF (X × Y)}
    {s : Finset (X × Y)} (hp : OnSet p s) (x : X) :
    ∑' y, (p (x,y)).toReal =
      ∑ z ∈ s, (p z).toReal * (if z.1 = x then 1 else 0) := by
  classical
  have he (y : Y) : (p (x,y)).toReal =
      ∑ z ∈ s, if z.2 = y then (p z).toReal * (if z.1 = x then 1 else 0) else 0 := by
    rw [sum_eq_single (x,y)]
    · simp
    · rintro ⟨x',y'⟩ _ hn
      by_cases h : y' = y
      · subst y'
        simp [show x' ≠ x from fun hx => hn (by rw [hx])]
      · simp [h]
    · intro hn
      simp [hp.zero hn]
  conv_lhs => arg 1; ext y; rw [he]
  exact (hasSum_sum (f := fun z : X × Y => fun y =>
      if z.2 = y then (p z).toReal * (if z.1 = x then 1 else 0) else 0)
      (fun z _ => hasSum_ite_eq' _ _)).tsum_eq

theorem countNext_indicator {z : Pair d} (hz : z ∈ pairSet d b) (D : Arm d) (m : Counts d) :
    countNext D b (fun k => if k = m then 1 else 0) z = D.countStep z.1 z.2 m := by
  by_cases hm : m ∈ countSet d b
  · simp [countNext, mul_ite, hm]
  · simp [countNext, mul_ite, hm, D.count_invalid (mem_pairSet.mp hz) (mt mem_countSet.mpr hm)]

theorem stationary_iff :
    D.StationaryOccupation b ρ ↔ OnSet ρ (pairSet d b) ∧
      ∀ m : Counts d,
        (∑ z ∈ pairSet d b, (ρ z).toReal *
          ((if z.1 = m then 1 else 0) - countNext D b (fun k => if k = m then 1 else 0) z)) = 0 := by
  have he (h : OnSet ρ (pairSet d b)) (m : Counts d) :
      (∑ z ∈ pairSet d b, (ρ z).toReal *
        ((if z.1 = m then 1 else 0) - countNext D b (fun k => if k = m then 1 else 0) z)) =
      (∑' l, (ρ (m,l)).toReal) - ∑' z, (ρ z).toReal * D.countStep z.1 z.2 m := by
    rw [pair_marginal h, h.tsum (fun z => D.countStep z.1 z.2 m), ← sum_sub_distrib]
    exact sum_congr rfl fun z hz => by rw [countNext_indicator hz, mul_sub]
  exact ⟨fun h => ⟨h.onSet, fun m => (he h.onSet m).trans (sub_eq_zero.mpr (h.2 m))⟩,
    fun h => ⟨fun _ hz => mem_pairSet.mp (h.1 hz),
      fun m => sub_eq_zero.mp ((he h.1 m).symm.trans (h.2 m))⟩⟩

namespace Arm
theorem StationaryOccupation.test (h : D.StationaryOccupation b ρ) (f : Counts d → ℝ) :
    ∑ z ∈ pairSet d b, (ρ z).toReal * f z.1 =
      ∑ z ∈ pairSet d b, (ρ z).toReal * countNext D b f z := by
  have he (m : Counts d) :
      (∑ z ∈ pairSet d b, (ρ z).toReal * (if z.1 = m then 1 else 0)) =
      ∑ z ∈ pairSet d b, (ρ z).toReal * D.countStep z.1 z.2 m :=
    (pair_marginal h.onSet m).symm.trans ((h.2 m).trans (h.onSet.tsum _))
  calc
    _ = ∑ m ∈ countSet d b, (∑ z ∈ pairSet d b,
        (ρ z).toReal * (if z.1 = m then 1 else 0)) * f m := by
      simp only [sum_mul]
      rw [sum_comm (s := countSet d b)]
      refine sum_congr rfl fun z hz => ?_
      have hm := mem_countSet.mpr (mem_pairSet.mp hz).1
      simp [mul_ite, ite_mul, hm]
    _ = _ := by
      simp_rw [he, countNext]
      simp only [sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]

theorem Invariant.test {rank : State d → ℕ} {p : CountLaw d} (h : D.Invariant b rank p)
    (f : Counts d → ℝ) :
    ∑ m ∈ countSet d b, (p m).toReal * f m =
      ∑ m ∈ countSet d b, (p m).toReal * countNext D b f (m, byRank b rank m) := by
  have he (k : Counts d) : (p k).toReal =
      ∑ m ∈ countSet d b, (p m).toReal * D.countStep m (byRank b rank m) k :=
    (h.2 k).trans (h.onSet.tsum _)
  conv_lhs => arg 2; ext k; rw [he]
  simp only [countNext, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

end Arm
end Whittle
