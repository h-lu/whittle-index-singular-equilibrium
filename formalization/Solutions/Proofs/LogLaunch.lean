/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LogGrowth
public import Solutions.Proofs.LogEntry

/-! # One favorable innovation suffices for growth -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real Support Support.Logarithmic
namespace LogArm
variable {b : Budget} {r : ℝ} {x y : Pop 4 b}

def launch (v : V 2) :=
  infinityNorm v ≤ 2*threshold ∨ (0 ≤ v 0 ∧ -threshold ≤ jordan v)

def push : V 2 := vec ![1000000,0]

theorem push_bound {w : V 2} (hw : w ∈ Metric.ball push 1) :
    100000 ≤ w 0 ∧ 100000 ≤ jordan w := by
  rw [Metric.mem_ball,dist_eq_norm] at hw
  have h₀ := abs_le.mp ((abs_coord (w - push) 0).trans hw.le)
  have h₁ := abs_le.mp ((abs_coord (w - push) 1).trans hw.le)
  simp [push] at h₀ h₁
  rw [jordan]
  constructor <;> linarith

theorem launch_grows (hl : launch (scaled x)) (hh : ¬hit r x)
    (he : error x y ∈ Metric.ball push 1) : threshold ≤ score true (scaled y) := by
  obtain ⟨h₀,h₁⟩ := push_bound he
  have ha : -threshold * 2 ≤ jordan (scaled x) := by
    rcases hl with hl|hl
    · linarith [(abs_le.mp ((inf_jordan _).trans hl)).1]
    · linarith [hl.2,threshold_pos]
  change threshold ≤ min (scaled y 0) (jordan (scaled y))
  rcases le_or_gt 0 (scaled x 0) with hx|hx
  · obtain ⟨hX,hW⟩ := jordan_step hh hx y
    rw [hX,hW]
    rw [threshold] at *
    apply le_min <;> linarith
  · have hu := hl.resolve_right fun h => hx.not_ge h.1
    have hp : infinityNorm (passiveMap (scaled x)) ≤ 2 * threshold :=
      (passive_contract _).trans (by linarith [threshold_pos])
    have h₂ := (abs_le.mp ((inf_bounds _).1.trans hp)).1
    have h₃ := (abs_le.mp ((inf_jordan _).trans hp)).1
    rw [passive_noise hx]
    have hj (u w) : jordan (u+w) = jordan u + jordan w := by simp [jordan]; ring
    rw [hj,PiLp.add_apply]
    simp only [threshold] at *
    apply le_min <;> linarith

theorem hit_from_growth (hb : lattice b) (r : ℝ)
    (hs : threshold ≤ score true (scaled x)) :
    1/2 ≤ chance (hit r) (horizon b) x := by
  have h := growth_chance hb true r hs
  have : finish (b := b) r true = hit r := by funext z; simp [finish]
  rwa [this] at h

theorem launch_chance :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → lattice b →
      ∀ (r : ℝ) (x : Pop 4 b), launch (scaled x) →
        c ≤ chance (hit r) (horizon b + 1) x := by
  obtain ⟨c,hc,n₀,H⟩ := group_small push 1 one_pos
  refine ⟨min (1/2*c) 1,by positivity,min_le_right _ _,n₀,?_⟩
  intro b hn hb r x hl
  refine (min_le_left _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (H b hn hb (group ∘ x)) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  change 1/2 * turn x (fun z y => indR (error z y ∈ Metric.ball push 1)) ≤ _
  rw [chance,← turn_smul]
  apply turn_mono
  intro z hz y
  by_cases hh : hit r z
  · rw [stop_yes hh]
    exact (mul_le_of_le_one_right (by norm_num) (indR_le _)).trans (by norm_num)
  rw [stop_no hh]
  by_cases he : error z y ∈ Metric.ball push 1
  · rw [indR_yes he,mul_one]
    exact hit_from_growth hb r (launch_grows (by rwa [same_scaled hz]) hh he)
  rw [indR_no he,mul_zero]
  exact (chance_bounds _ _ _).1

end LogArm
end Whittle
