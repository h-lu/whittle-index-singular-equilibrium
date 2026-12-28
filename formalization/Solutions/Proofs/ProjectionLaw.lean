/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FiniteLaw
public import Solutions.Proofs.ChainLimits

/-! # Projecting finite-chain limits through the count observation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset

/-- Push a finite real probability vector to any discrete carrier via a map
whose range lies inside the prescribed finite set. -/
theorem image_prob {X Y : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∑ i, w i = 1) (a : X → Y) (s : Finset Y) (hs : ∀ i, a i ∈ s) :
    ∃ p : PMF Y, OnSet p s ∧
      ∀ f : Y → ℝ, ∑ y ∈ s, (p y).toReal * f y = ∑ i, w i * f (a i) := by
  classical
  let v y := ∑ i, if a i = y then w i else 0
  have hp (y) : 0 ≤ v y := sum_nonneg fun i _ => ite_nonneg (hw _) le_rfl
  have h0 (y) (hy : y ∉ s) : v y = 0 := by
    refine sum_eq_zero fun i _ => ite_eq_right ?_
    exact fun he => hy (he ▸ hs i)
  have he (f : Y → ℝ) : ∑ y ∈ s, v y * f y = ∑ i, w i * f (a i) := by
    simp only [v, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_ite_eq_of_mem _ _ (fun y => w i * f y) (hs i)
  have hv : ∑ y ∈ s, v y = 1 := by simpa [ht] using he (fun _ => 1)
  refine ⟨lawOn s v hp hv h0, ?_, fun f => by simp only [lawOn_real, he]⟩
  intro y hy
  by_contra hn
  exact (pmf_real_pos.mpr hy).ne' ((lawOn_real s v hp hv h0 y).trans (h0 _ hn))

namespace Arm
open Support
variable {d : ℕ} {b : Budget} {D : Arm d}

def chain (hD : D.Stochastic) (a : Pop d b → Move b) : FinChain (Pop d b) where
  P x := D.step x (a x)
  nonneg x := D.step_nonneg hD x (a x)
  total x := D.step_total hD x (a x)

theorem chain_power (hD : D.Stochastic) (a : Pop d b → Move b) (f : Pop d b → ℝ)
    (n : ℕ) (h x) :
    D.run (deterministic a) (fun _ x => f x) n h x = ((chain hD a).T ^ n) f x := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    rw [run, pow_succ', mul_apply_eq_comp]
    simp_rw [ih, deterministic, pmf_pure]
    rfl

theorem chain_cesaro (hD : D.Stochastic) (a : Pop d b → Move b) (ι : Initial d b) :
    D.cesaro (deterministic a) ι =
      (chain hD a).mix (fun x => (ι x).toReal) (fun x => D.reward x (a x)) := by
  have hr : (fun h x => ∑ u, (deterministic a h x u).toReal * D.reward x u) =
      fun _ x => D.reward x (a x) := by
    funext h x
    exact pmf_pure _ _
  ext n
  simp only [cesaro, meanReward, hr, expect, chain_power hD, FinChain.mix, FinChain.avg]
  rw [sum_comm]
  simp only [sum_div, mul_sum, mul_div_assoc]

theorem stationary_reward (hD : D.Stochastic) (a : Pop d b → Move b) (ι : Initial d b) :
    ∃ w, (chain hD a).Balanced w ∧
      Tendsto (D.cesaro (deterministic a) ι) atTop (𝓝 (∑ x, w x * D.reward x (a x))) := by
  obtain ⟨w,hw,hl⟩ := (chain hD a).occupation (fun x => (ι x).toReal)
    (fun _ => ENNReal.toReal_nonneg) (pmf_total ι)
  rw [chain_cesaro hD]
  exact ⟨w,hw,hl _⟩

theorem invariant_of_balanced (hD : D.Stochastic) {a : Pop d b → Move b}
    {rank : State d → ℕ} (ha : ∀ x, activeCounts x (a x) = byRank b rank (counts x))
    {w} (hw : (chain hD a).Balanced w) :
    ∃ p, D.Invariant b rank p ∧
      ∀ f : Counts d → ℝ, (∫ m, f m ∂p.toMeasure) = ∑ x, w x * f (counts x) := by
  obtain ⟨p,hp,he⟩ := image_prob w hw.1 hw.2.1 counts (countSet d b)
    (fun x => mem_countSet.mpr (counts_valid x))
  refine ⟨p, ⟨fun m hm => mem_countSet.mp (hp hm), ?_⟩, fun f => (hp.real f).trans (he f)⟩
  intro k
  let g := fun m : Counts d => if m = k then (1:ℝ) else 0
  have hb := hw.2.2 (fun x => g (counts x))
  have h1 : (p k).toReal = ∑ x, w x * g (counts x) := by
    rw [← he g]
    by_cases hk : k ∈ countSet d b
    · simp [g, mul_ite, hk]
    · simp [g, mul_ite, hk, hp.zero hk]
  rw [h1, ← hb, hp.tsum (fun m => D.countStep m (byRank b rank m) k), he]
  refine sum_congr rfl fun x _ => ?_
  rw [← ha, ← count_image]
  simp [FinChain.apply, chain, g, mul_ite]

end Arm
end Whittle
