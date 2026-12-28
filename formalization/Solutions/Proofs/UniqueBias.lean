/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HarmonicBias

/-! # Identifying normalized Bellman limits through the balanced optimal occupation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K L J : ℝ}
    {f g : V d → ℝ}

theorem Candidate.unique (H : C.Candidate D ν β K J g) (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hr : C.Rank D) (hl : ValueLip f L) (hf : C.Factors D f)
    (hz : f 0 = 0) (he : C.Equation D ν β 1 f (fun x => J + f x)) :
    Set.EqOn f g (tangent d) := by
  obtain ⟨μ,hμ,ha⟩ := H.occupation h hS hs
  let w := fun x => f x - g x
  have ht : ∀ᵐ z ∂μ, w z.1 ≤ C.smooth D w (C.drift D z.1 z.2) := by
    filter_upwards [hμ.2.2.1,ha] with z hu hq
    have hv := he.le hu.1 hu.2
    simp only [bell,one_mul,smooth] at hv hq
    rw [smooth,integral_sub (hl.shift C D _) (H.normal.lip.shift C D _)]
    unfold w
    linarith only [hv,hq]
  have hw : C.Factors D w := by
    intro x hx
    unfold w
    rw [hf _ hx,H.normal.factor _ hx]
  intro x hx
  have hh := hμ.constant h hS.1 hr (hl.difference H.normal.lip) hw ht x hx
  simpa only [hz,H.normal.zero,sub_self,sub_eq_zero] using hh

theorem TrackingData.discount_unique (T : C.TrackingData D ν)
    (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν) (hr : C.Rank D)
    (hf : C.DiscountLimit D ν β f) :
    Set.EqOn f (C.v D ν β) (tangent d) := by
  obtain ⟨t,ht,he,hv⟩ := T.bias_limit h hS hs hf
  have hl : Tendsto t atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall fun i => (ht i).2⟩
  have H := T.cluster h hS hs ht he hv ((T.rho_limit h hS hs β).comp hl)
  have hu := (T.optimal h hS hs β).unique h hS hs hr H.normal.lip H.normal.factor
    H.normal.zero H.normal.equation
  intro x hx
  exact (tangentExt_eq hx).symm.trans (hu hx)

end Cut
end Whittle
