/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VarianceGain

/-! # The population-scaled limit and uniform two-sided orders -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance

theorem scaled_limit (β : ℝ) (B : ℕ → Budget) (hb : Approaches cut.q β B)
    (ι : (n : ℕ) → Initial 4 (B n)) :
    Tendsto (fun n => (B n).N * arm.gain (B n) (ι n)) atTop (𝓝 (coefficient β)) := by
  obtain ⟨R,hR,hw⟩ := hb.window
  have he : Tendsto (fun n => (B n).N * arm.gain (B n) (ι n) -
      coefficient ((B n).beta cut.q)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨m,hm⟩ := scaled_approx hR (half_pos hε)
    filter_upwards [hb.1.eventually (eventually_ge_atTop m)] with n hn
    rw [Real.dist_eq,sub_zero]
    exact (hm _ hn (hw n) _).trans_lt (half_lt_self hε)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    he.add ((coefficient_cont.tendsto β).comp hb.2)

theorem gain_windows : OnWindows cut.q (fun b => (b.N : ℝ)⁻¹) arm.gain := by
  intro R hR
  have hs : (Set.Icc (-R) R).Nonempty := ⟨0,neg_nonpos.mpr hR.le,hR.le⟩
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMinOn hs coefficient_cont.continuousOn
  obtain ⟨v,_,hv⟩ := isCompact_Icc.exists_isMaxOn hs coefficient_cont.continuousOn
  have he := half_pos (coefficient_pos u)
  obtain ⟨n,hn⟩ := scaled_approx hR he
  refine ⟨coefficient u/2,coefficient v + coefficient u/2,he,add_pos (coefficient_pos v) he,n,?_⟩
  intro b hb hw ι
  have hm : b.beta cut.q ∈ Set.Icc (-R) R := abs_le.mp hw
  have hl : coefficient u ≤ coefficient (b.beta cut.q) := hu hm
  have hh : coefficient (b.beta cut.q) ≤ coefficient v := hv hm
  have ht := abs_le.mp (hn b hb hw ι)
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_iff₀ b.N_real,le_div_iff₀ b.N_real]
  exact ⟨by linarith only [ht.1,hl],by linarith only [ht.2,hh]⟩

theorem loss_windows :
    OnWindows cut.q Budget.t arm.lossW ∧ OnWindows cut.q Budget.t arm.lossOpt := by
  have hs := strict _ half_price
  exact ⟨(singular.first_order standard uniform hs.mem).onWindows
    (singular.lead_cont standard uniform _) (singular.lead_positive standard uniform hs.mem
      (hs.1.1.trans hs.1.2)),singular.opt_windows standard hs⟩

end Variance
end Whittle
