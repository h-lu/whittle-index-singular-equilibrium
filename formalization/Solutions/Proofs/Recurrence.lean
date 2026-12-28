/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Powers
public import Solutions.Proofs.Population
public import Whittle.Support.Single
public import Mathlib.NumberTheory.FrobeniusNumber

/-! # Return times, their gcd and a common strictly positive power (§2.1) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace FinChain
variable {X : Type*} [Fintype X] [DecidableEq X] (Q : FinChain X)

/-- The additive monoid of return times includes the empty path. -/
def returns (i : X) : AddSubmonoid ℕ where
  carrier := {n | 0 < (Q.mat^n) i i}
  zero_mem' := by simp
  add_mem' := fun ha hb => Q.append ha hb

theorem positive_iff : Q.Positive ↔
    (∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (Q.mat^n) i j) ∧
    ∀ i, ∀ l : ℕ, (∀ n : ℕ, 0 < n → 0 < (Q.mat^n) i i → l ∣ n) → l = 1 := by
  constructor
  · rintro ⟨n,hn,hp⟩
    refine ⟨fun i j => ⟨n,hn,hp i j⟩,fun i l hl => ?_⟩
    exact Nat.dvd_one.mp ((Nat.dvd_add_right (hl n hn (hp i i))).mp
      (hl (n+1) (by omega) (Q.positive_succ hp i i)))
  rintro ⟨hij,hl⟩
  have he : ∀ᶠ n : ℕ in atTop, ∀ i j, 0 < (Q.mat^n) i j := by
    apply eventually_all.mpr
    intro i
    let R := Q.returns i
    have hg : Nat.setGcd (R : Set ℕ) = 1 :=
      hl i _ fun _ _ hp => Nat.setGcd_dvd_of_mem (show _ ∈ R from hp)
    obtain ⟨N,hN⟩ := Nat.exists_mem_closure_of_ge (R : Set ℕ)
    apply eventually_all.mpr
    intro j
    obtain ⟨m,_,hm⟩ := hij i j
    filter_upwards [eventually_ge_atTop (N + m)] with n hn
    have hr : n-m ∈ R := AddSubmonoid.closure_le.mpr
      (Set.Subset.refl (R : Set ℕ)) (hN _ (by omega) (by rw [hg]; simp))
    simpa only [Nat.sub_add_cancel (show m ≤ n by omega)] using
      Q.append (n := n-m) (i := i) (j := i) hr hm
  exact ((eventually_gt_atTop 0).and he).exists

end FinChain
namespace Arm
variable {d : ℕ} {D : Arm d}

def single (hD : D.Stochastic) (f : Rule d) : FinChain (State d) where
  P i j := D.P (f i) i j
  nonneg _ _ := hD.nonneg _ _ _
  total _ := hD.total _ _

theorem Recurrent.positive (hR : D.Recurrent) (hD : D.Stochastic) (f : Rule d) :
    (single hD f).Positive := hR f

end Arm

theorem Proofs.recurrence : Support.RecurrenceGoal := by
  intro d D hD
  exact forall_congr' fun f => (Arm.single hD f).positive_iff

end Whittle
