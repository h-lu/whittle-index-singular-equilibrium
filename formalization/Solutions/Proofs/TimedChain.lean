/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TimedPolicy

/-! # Labeled finite Markov chain with forced return steps and arbitrary initial laws -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Timed
variable {d : ℕ} {D : Arm d} {b : Budget} {h : ℕ} {T : Table d}

def chain (C : Cut d) (hD : D.Stochastic) (r : ℝ) (A : Action d b h) :
    FinChain (State d b h) where
  P z w := if next C r z = w.1 then D.step z.2 (A z) w.2 else 0
  nonneg z w := ite_nonneg (Arm.step_nonneg hD _ _ _) le_rfl
  total z := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [Arm.step_total hD]

theorem apply (C : Cut d) (hD : D.Stochastic) (r : ℝ) (A : Action d b h)
    (g : State d b h → ℝ) (z) :
    (chain C hD r A).T g z = ∑ y, D.step z.2 (A z) y * g (next C r z,y) := by
  rw [FinChain.apply,Fintype.sum_prod_type,sum_comm]
  simp [chain,ite_mul]

theorem power (C : Cut d) (hD : D.Stochastic) (r : ℝ) (hh : 0 < h) (A : Action d b h)
    (g : State d b h → ℝ) (n : ℕ) (hist : Past d b) (x : Pop d b) :
    D.run (policy C r hh A) (fun hist x => g (index C r hh hist x)) n hist x =
      ((chain C hD r A).T^n) g (index C r hh hist x) := by
  induction n generalizing hist x with
  | zero => rfl
  | succ n ih =>
    rw [Arm.run,pow_succ',mul_apply_eq_comp,apply]
    simp_rw [ih,index_cons,policy,pmf_pure]
    rfl

def initial (hh : 0 < h) (ι : Initial d b) (z : State d b h) : ℝ :=
  if z.1 = ⟨0,hh⟩ then (ι z.2).toReal else 0

theorem initial_sum (hh : 0 < h) (ι : Initial d b) (g : State d b h → ℝ) :
    ∑ z, initial hh ι z * g z = ∑ x, (ι x).toReal * g (⟨0,hh⟩,x) := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp [initial,ite_mul]

theorem initial_total (hh : 0 < h) (ι : Initial d b) : ∑ z, initial hh ι z = 1 := by
  simpa only [mul_one,pmf_total] using initial_sum hh ι (fun _ => 1)

def reward (D : Arm d) (A : Action d b h) (z : State d b h) := D.reward z.2 (A z)

theorem cesaro (C : Cut d) (hD : D.Stochastic) (r : ℝ) (hh : 0 < h) (A : Action d b h)
    (ι : Initial d b) :
    D.cesaro (policy C r hh A) ι = (chain C hD r A).mix (initial hh ι) (reward D A) := by
  have hr : (fun hist x => ∑ u, (policy C r hh A hist x u).toReal * D.reward x u) =
      fun hist x => reward D A (index C r hh hist x) := by
    funext hist x
    exact pmf_pure _ _
  ext n
  simp only [Arm.cesaro,Arm.meanReward,hr,Arm.expect,power C hD r hh,FinChain.mix,
    initial_sum,FinChain.avg]
  rw [sum_comm]
  simp only [sum_div,mul_sum,mul_div_assoc]
  rfl

theorem occupation (C : Cut d) (hD : D.Stochastic) (r : ℝ) (hh : 0 < h)
    (A : Action d b h) (ι : Initial d b) :
    ∃ p, (chain C hD r A).Balanced p ∧
      Tendsto (D.cesaro (policy C r hh A) ι) atTop (𝓝 (∑ z, p z * reward D A z)) := by
  obtain ⟨p,hp,hl⟩ := (chain C hD r A).occupation (initial hh ι)
    (fun z => ite_nonneg ENNReal.toReal_nonneg le_rfl) (initial_total hh ι)
  rw [cesaro C hD]
  exact ⟨p,hp,hl _⟩

end Timed
end Whittle
