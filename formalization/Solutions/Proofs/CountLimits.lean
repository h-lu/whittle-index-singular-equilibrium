/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StationaryTests

/-! # Balanced limits along Cesàro extrema without a policy convergence premise -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Support
variable {d : ℕ} {b : Budget} {D : Arm d} {π : Policy d b} {ι : Initial d b}

theorem flow_limit (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b)
    (m : Counts d) :
    Tendsto (fun n => ∑ z ∈ pairSet d b, countEmpirical D π ι n z *
      ((if z.1 = m then 1 else 0) - countNext D b (fun k => if k = m then 1 else 0) z))
      atTop (𝓝 0) := by
  let g : Counts d → ℝ := fun k => if k = m then 1 else 0
  have hb (n : ℕ) : 0 ≤ observe D π ι g n ∧ observe D π ι g n ≤ 1 := by
    unfold observe
    constructor
    · conv_lhs => rw [← Arm.expect_const hD π ι n 0]
      apply Arm.expect_mono hD
      intro _ _
      unfold g; split <;> norm_num
    · conv_rhs => rw [← Arm.expect_const hD π ι n 1]
      apply Arm.expect_mono hD
      intro _ _
      unfold g; split <;> norm_num
  simp_rw [flow D π ι (fun k => if k = m then (1:ℝ) else 0)]
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) tendsto_one_div_atTop_nhds_zero_nat
  rw [Function.comp_apply, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hb n,hb 0],
    by linarith [hb n,hb 0]⟩) (by positivity)

theorem empirical_limit (hD : D.Stochastic) {k : ℕ → ℕ}
    {ρ : PMF (Pair d)} (hk : StrictMono k)
    (hl : ∀ z, Tendsto (fun n => countEmpirical D π ι (k n) z) atTop (𝓝 (ρ z).toReal)) :
    D.StationaryOccupation b ρ ∧ Tendsto (D.cesaro π ι ∘ k) atTop
      (𝓝 (∫ z, countReward D b z.1 z.2 ∂ρ.toMeasure)) := by
  have hs : OnSet ρ (pairSet d b) := by
    intro z hz
    by_contra hn
    have he : (ρ z).toReal = 0 := tendsto_nhds_unique (hl z)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
        (count_zero hD π ι (k n) hn).symm))
    exact (pmf_real_pos.mpr hz).ne' he
  have hf (f : Pair d → ℝ) :
      Tendsto (fun n => ∑ z ∈ pairSet d b, countEmpirical D π ι (k n) z * f z)
        atTop (𝓝 (∑ z ∈ pairSet d b, (ρ z).toReal * f z)) :=
    tendsto_finsetSum _ fun z _ => (hl z).mul_const _
  refine ⟨stationary_iff.mpr ⟨hs, fun m => ?_⟩, ?_⟩
  · exact tendsto_nhds_unique (hf (fun z => (if z.1 = m then 1 else 0) -
      countNext D b (fun j => if j = m then 1 else 0) z))
      ((flow_limit hD π ι m).comp hk.tendsto_atTop)
  · rw [hs.real]
    exact (hf _).congr' (Eventually.of_forall fun n => (count_reward D π ι (k n)).symm)

theorem empirical_compact (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ ρ : PMF (Pair d),
      ∀ z, Tendsto (fun n => countEmpirical D π ι (k (j n)) z) atTop (𝓝 (ρ z).toReal) := by
  obtain ⟨p,hp,j,hj,hl⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => countEmpirical D π ι (k n)) fun _ => count_bounds hD π ι _
  have he (z : Pair d) : Tendsto (fun n => countEmpirical D π ι (k (j n)) z)
      atTop (𝓝 (p z)) := tendsto_pi_nhds.mp hl z
  have h0 : ∀ z ∉ pairSet d b, p z = 0 := fun z hz =>
    tendsto_nhds_unique (he z) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (count_zero hD π ι (k (j n)) hz).symm))
  have ht : ∑ z ∈ pairSet d b, p z = 1 := by
    refine tendsto_nhds_unique (tendsto_finsetSum (pairSet d b) fun z _ => he z) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hk.comp hj).tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn
    rw [count_total hD]
    exact (div_self (by exact_mod_cast (show k (j n) ≠ 0 from hn.ne'))).symm
  exact ⟨j,hj,lawOn _ p hp.1 ht h0,fun z => by rw [lawOn_real]; exact he z⟩

theorem cesaro_subseq (hD : D.Stochastic) (π : Policy d b) (ι : Initial d b)
    {r : ℝ} (hr : r ∈ ({D.lower π ι, D.upper π ι} : Set ℝ)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (D.cesaro π ι ∘ k) atTop (𝓝 r) := by
  obtain ⟨hu,hl⟩ := Arm.cesaro_bounded hD π ι
  rcases Set.mem_insert_iff.mp hr with rfl|hh
  · exact (MapClusterPt.liminf hu.isCoboundedUnder_ge hl).tendsto_subseq
  · rw [Set.mem_singleton_iff.mp hh]
    exact (MapClusterPt.limsup hl.isCoboundedUnder_le hu).tendsto_subseq

end Support

theorem Proofs.countLimits : Support.CountLimitsGoal := by
  intro d D hD b π ι
  refine ⟨fun k hk ρ hl => empirical_limit hD hk hl, fun r hr => ?_⟩
  obtain ⟨k,hk,hrk⟩ := cesaro_subseq hD π ι hr
  obtain ⟨j,hj,ρ,hl⟩ := empirical_compact hD π ι hk
  obtain ⟨hs,he⟩ := empirical_limit hD (hk.comp hj) (π := π) (ι := ι) (ρ := ρ) hl
  exact ⟨k ∘ j,ρ,hk.comp hj,hl,hs,tendsto_nhds_unique he (hrk.comp hj.tendsto_atTop)⟩

end Whittle
