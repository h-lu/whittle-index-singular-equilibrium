/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogHit

/-! # From finite-horizon hit values to stationary probabilities -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support Support.Logarithmic

theorem Arm.StationaryW.sum_iterate {d : ℕ} {D : Arm d} {b : Budget} {π : CountLaw d}
    (H : D.StationaryW b π) (f : Counts d → ℝ) (n : ℕ) (t : ℕ → ℕ) :
    ∫ m, ∑ k ∈ range n, (D.nextW b)^[t k] f m ∂π.toMeasure =
      n * ∫ m, f m ∂π.toMeasure := by
  rw [integral_finsetSum _ (fun _ _ => H.onSet.integrable _)]
  simp [H.iterate]

namespace LogArm
variable {b : Budget} {π : CountLaw 4}

def advance (x : Pop 4 b) (f : Pop 4 b → ℝ) :=
  ∑ y, arm.step x (topK Fin.val x) y * f y

theorem advance_mono (x : Pop 4 b) {f g : Pop 4 b → ℝ} (h : ∀ y, f y ≤ g y) :
    advance x f ≤ advance x g := sum_le_sum fun y _ =>
  mul_le_mul_of_nonneg_left (h y) (Arm.step_nonneg stochastic ..)

theorem advance_test (x : Pop 4 b) (f : Counts 4 → ℝ) :
    advance x (fun y => f (counts y)) = arm.nextW b f (counts x) := by
  have h := arm.run_test f 1 [] x
  rw [Arm.run,wip,priority,pmf_pure] at h
  exact h

theorem advance_succ (x : Pop 4 b) (P : Pop 4 b → Prop) (m : ℕ) :
    advance x (chance P (m+1)) ≤
      advance x (fun y => indR (P y) + advance y (chance P m)) := by
  have he : advance x (chance P (m+1)) =
      advance x (fun y => advance y (fun z => stop (P y) (chance P m z))) :=
    (step_reveal x _ _).symm
  rw [he]
  apply advance_mono
  intro y
  by_cases hy : P y
  · simp only [stop_yes hy,indR_yes hy,advance,Arm.step_const stochastic]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
      mul_nonneg (Arm.step_nonneg stochastic ..) (chance_bounds _ _ _).1)
  simp [hy]

theorem union_bound (x : Pop 4 b) (P : Counts 4 → Prop) (m : ℕ) :
    advance x (chance (fun y => P (counts y)) m) ≤
      ∑ k ∈ range (m+1), (arm.nextW b)^[k+1] (fun q => indR (P q)) (counts x) := by
  let f := fun q => indR (P q)
  induction m generalizing x with
  | zero =>
    rw [sum_range_one]
    exact (step_reveal x _ (fun y => f (counts y))).symm.trans_le (advance_test x f).le
  | succ m ih =>
    refine (advance_succ _ _ _).trans ((advance_mono x (fun y =>
      add_le_add_right (ih y) (f (counts y)))).trans_eq ?_)
    rw [sum_range_succ']
    simp only [advance,mul_add,mul_sum,sum_add_distrib]
    rw [sum_comm,add_comm]
    refine congrArg₂ (· + ·) ?_ (advance_test x f)
    apply sum_congr rfl
    intro k _
    rw [Function.iterate_succ_apply' (arm.nextW b) (k+1)]
    exact advance_test x ((arm.nextW b)^[k+1] f)

theorem invariant_union (H : arm.StationaryW b π) (P : Counts 4 → Prop)
    (m : ℕ) {c : ℝ} (hc : ∀ x, c ≤ chance (b := b) (fun y => P (counts y)) m x) :
    c ≤ ((m+1 : ℕ) : ℝ) * ∫ q, indR (P q) ∂π.toMeasure := by
  rw [← H.sum_iterate (fun q => indR (P q)) _ (fun k => k+1)]
  have hi : ∫ _ : Counts 4, c ∂π.toMeasure = c := by simp
  refine hi.symm.trans_le (integral_mono_ae (integrable_const _) (H.onSet.integrable _) ?_)
  filter_upwards [H.onSet.ae] with q hq
  obtain ⟨x,rfl⟩ := (mem_countSet.mp hq).lift
  exact ((Arm.step_const stochastic x (topK Fin.val x) c).symm.trans_le
    (advance_mono x hc)).trans (union_bound x P m)

end LogArm
end Whittle
