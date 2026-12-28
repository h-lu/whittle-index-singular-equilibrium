/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ResetPolicy
public import Solutions.Proofs.ResetLimit
public import Whittle.Support.Orders

/-! # Two-sided orders at exact half and the auxiliary reset conclusion -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Reset

theorem loss_rate (v : Quantity 2)
    (hv : ∀ b, b.alpha = cut.q → ∀ ι, v b ι = shortfall b) :
    TwoSided (fun b => b.alpha = cut.q) Budget.t v := by
  let c := 1 / Real.sqrt (natReal 8 * Real.pi)
  have hc : 0 < c := by unfold c natReal; positivity
  refine ⟨c/2, 2*c, by positivity, by positivity, ?_⟩
  by_contra! hn
  choose B hN ha he using hn
  have hB : Tendsto (fun n => (B n).N) atTop atTop :=
    tendsto_atTop_mono hN tendsto_id
  have hlim : Tendsto (fun n => Real.sqrt (B n).N * shortfall (B n)) atTop (𝓝 c) :=
    scaled_limit B hB ha
  obtain ⟨n,hl,hu⟩ := (hlim.eventually (Ioo_mem_nhds (show c/2 < c by linarith)
    (show c < 2*c by linarith))).exists
  obtain ⟨ι,hi⟩ := he n
  rw [hv _ (ha n) ι, Budget.t, ← div_eq_mul_inv, ← div_eq_mul_inv] at hi
  have hp := (B n).sqrt_pos
  have hl' : c/2 / Real.sqrt (B n).N ≤ shortfall (B n) := by
    rw [div_le_iff₀ hp, mul_comm]
    exact le_of_lt hl
  have hu' : shortfall (B n) ≤ 2*c / Real.sqrt (B n).N := by
    rw [le_div_iff₀ hp, mul_comm]
    exact le_of_lt hu
  exact (hi hl').not_ge hu'

end Reset
namespace Proofs
theorem reset : Support.ResetGoal :=
  ⟨Reset.uniform, Reset.strict, Reset.rank, Reset.stage,
    Reset.loss_rate _ (fun b h ι => ((Reset.losses b ι).2 h).1),
    Reset.loss_rate _ (fun b h ι => ((Reset.losses b ι).2 h).2)⟩
end Proofs
end Whittle
