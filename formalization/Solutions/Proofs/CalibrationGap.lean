/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PrintedSteps
public import Solutions.Proofs.RayLimit
public import Solutions.Proofs.ExponentialLoss

/-! # Strict ray improvement at both cuts and exponential decay at the regular quota -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset

theorem Cut.Singular.DW_split {d : ℕ} {D : Arm d} {C : Cut d} {x : V d}
    (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p) (ν : ℝ)
    (hx : x ∈ tangent d) (n : ℕ) :
    C.DW D ν x = (∑ i ∈ range n, C.wCost D ν 0 ((C.f D 0)^[i] x)) +
      C.DW D ν ((C.f D 0)^[n] x) := by
  unfold Cut.DW
  rw [← (h.ray_sum hS hu ν hx).sum_add_tsum_nat_add n]
  simp only [Cut.deterministicCosts,Function.iterate_add_apply]

theorem Cut.Singular.w_windows {d : ℕ} {D : Arm d} {C : Cut d} {ν : ℝ}
    (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p) (hs : C.Strict D ν) :
    OnWindows C.q Budget.t D.lossW :=
  (h.first_order hS hu hs.mem).onWindows (h.lead_cont hS hu ν)
    (h.lead_positive hS hu hs.mem (hs.1.1.trans hs.1.2))

namespace Printed

theorem improvement (t : Bool) : (cut t).Improving (arm t) (middle t) start move := by
  have h := singular t
  have hs := strict t
  have hm := (cut t).drift_mem (stochastic t) start_mem move
  have hp := (priority_lower t).trans_le ((h.ray_sum (standard t) (uniform t)
    (middle t) start_mem).sum_le_tsum (range 3) fun i _ => hs.cost_nonneg
    (h.w_mem 0 _))
  refine ⟨start_mem,move_allowed t,lt_trans ?_ hp⟩
  rw [h.DW_split (standard t) (uniform t) _ hm 2]
  linarith only [split_upper t,split_tail t]

theorem rank (t : Bool) : (cut t).Rank (arm t) :=
  (singular t).rank_positive (standard t) (fun a i j => (rational t a i j).1)

theorem exponential :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ b : Budget, b.alpha = 2/5 → ∀ ι,
      let err := M * Real.exp (-c * b.N)
      |(arm false).lossW b ι| ≤ err ∧ |(arm false).lossOpt b ι| ≤ err ∧
      |(arm false).gain b ι| ≤ err := by
  have hf := regular.1
  have hD := stochastic false
  obtain ⟨_,_,hh⟩ := Concentration.shift_bound hD ((attraction false hf).halving hD hf)
  obtain ⟨c,M,hc,hM,he⟩ := Arm.exponential_bound (standard false) hf hh
  refine ⟨c,M,hc,hM,?_⟩
  intro b hb ι err
  have hl := he b ι hb (Or.inl regular.2)
  obtain ⟨ha,hb,hg⟩ := Arm.gap_bounds hD b ι
  rw [abs_le,abs_le,abs_le]
  unfold err
  constructor
  · exact ⟨by linarith,hl⟩
  · exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

end Printed
end Whittle
