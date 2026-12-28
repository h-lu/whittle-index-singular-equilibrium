/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TimedBalance

/-! # Transporting invariant mass from one decision to the next without a recurrence assumption -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {σ : Selector d}
    {r : ℝ} {h : ℕ} {ρ : TimedLaw d} {T : Table d} {π : Policy d b}

namespace Timed

def decision (f : Counts d → ℝ) (z : Obs d) := if z.1 = 0 then f z.2 else 0

def remaining (D : Arm d) (b : Budget) (T : Table d) (f : Counts d → ℝ) :
    ℕ → Counts d → ℝ
  | 0, m => f m
  | k+1, m => countNext D b (remaining D b T f k) (m,T (k+1) m)

def future (D : Arm d) (b : Budget) (T : Table d) (f : Counts d → ℝ) (z : Obs d) :=
  remaining D b T f z.1 z.2

theorem future_eq (C : Cut d) (D : Arm d) (b : Budget) (r : ℝ) (h : ℕ)
    (T : Table d) (f : Counts d → ℝ) {z : Obs d} (hz : z.1 ≠ 0) :
    advance C D b r h T (future D b T f) z = future D b T f z := by
  rcases z with ⟨k,m⟩
  cases k with
  | zero => exact (hz rfl).elim
  | succ k => simp only [advance,after,Nat.succ_pos,↓reduceIte,Nat.add_sub_cancel,future,remaining]

def Uses (C : Cut d) (b : Budget) (r : ℝ) (h : ℕ) (T : Table d) (π : Policy d b) :=
  ∀ hist x, ∀ a ∈ (π hist x).support, activeCounts x a = T (C.timer r h hist) (counts x)

theorem Uses.remaining_run (H : Uses C b r h T π) (D : Arm d) (f : Counts d → ℝ)
    (k : ℕ) (hist : Past d b) (x : Pop d b) (hk : C.timer r h hist = k) :
    D.run π (fun _ y => f (counts y)) k hist x = remaining D b T f k (counts x) := by
  induction k generalizing hist x with
  | zero => rfl
  | succ k ih =>
    rw [Arm.run,remaining]
    refine (pmf_congr (π hist x) (g := fun _ =>
      countNext D b (remaining D b T f k) (counts x,T (k+1) (counts x))) ?_).trans
        (pmf_const _ _)
    intro a ha
    rw [← hk,← H hist x a ha,← executed,countNext_eq]
    exact sum_congr rfl fun y _ => congrArg (_ * ·)
      (ih _ y (by simp [Cut.timer,hk]))

theorem Uses.decision_run (H : Uses C b r h T π) (D : Arm d) (hh : 0 < h)
    (f : Counts d → ℝ) (x : Pop d b) :
    D.run π (fun _ y => f (counts y)) (if ‖C.X b (counts x)‖ ≤ r/b.t then 1 else h) [] x =
      advance C D b r h T (future D b T f) (0,counts x) := by
  let k := after C b r h 0 (counts x)
  have he : (if ‖C.X b (counts x)‖ ≤ r/b.t then 1 else h) = k+1 := by
    unfold k after
    split_ifs <;> first | omega | linarith
  rw [he,Arm.run]
  refine (pmf_congr (π [] x) (g := fun _ =>
    countNext D b (remaining D b T f k) (counts x,T 0 (counts x))) ?_).trans (pmf_const _ _)
  intro a ha
  have ht : activeCounts x a = T 0 (counts x) := H [] x a ha
  rw [← ht,← executed,countNext_eq]
  exact sum_congr rfl fun y _ => congrArg (_ * ·)
    (H.remaining_run D f k _ y rfl)

end Timed

open Timed in
theorem Support.TimedInvariant.decisions (H : TimedInvariant C D b r h T ρ)
    (hh : 0 < h) (hp : Timed.Uses C b r h T π) (f g : Counts d → ℝ)
    (he : ∀ x : Pop d b, D.run π (fun _ y => f (counts y))
      (if ‖C.X b (counts x)‖ ≤ r/b.t then 1 else h) [] x ≤ g (counts x)) :
    (∫ z, decision f z ∂ρ.toMeasure) ≤ ∫ z, decision g z ∂ρ.toMeasure := by
  let F := future D b T f
  let A := advance C D b r h T F
  have hb : (∫ z, decision f z - decision g z ∂ρ.toMeasure) ≤ ∫ z, F z - A z ∂ρ.toMeasure := by
    apply integral_mono_ae (H.onSet.integrable _) (H.onSet.integrable _)
    filter_upwards [H.onSet.ae] with z hz
    change decision f z - decision g z ≤ F z - A z
    by_cases hk : z.1 = 0
    · obtain ⟨x,hx⟩ := (mem_carrier.mp hz).2.lift
      have hu := he x
      rw [hp.decision_run D hh,hx] at hu
      have hz' : z = (0,z.2) := Prod.ext hk rfl
      rw [hz']
      exact sub_le_sub_left hu _
    · simp only [decision,ite_eq_right hk,sub_self,A,F,future_eq C D b r h T f hk,le_refl]
  rw [integral_sub (H.onSet.integrable _) (H.onSet.integrable _),
    integral_sub (H.onSet.integrable _) (H.onSet.integrable _),H.test F,sub_self] at hb
  exact sub_nonpos.mp hb

end Whittle
