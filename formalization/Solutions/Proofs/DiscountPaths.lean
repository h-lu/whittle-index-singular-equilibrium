/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.BellmanPath

/-! # The fixed point equals the infimum over all admissible strategic measures -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Finset
namespace Decision
variable {w : ℝ≥0∞} {c : ℕ → ℝ≥0∞}

def partialCost (w : ℝ≥0∞) (c : ℕ → ℝ≥0∞) (n k : ℕ) :=
  ∑ i ∈ range n, w^i*c (i+k)

theorem partial_succ (w : ℝ≥0∞) (c : ℕ → ℝ≥0∞) (n k : ℕ) :
    partialCost w c (n+1) k = c k + w*partialCost w c n (k+1) := by
  rw [partialCost,sum_range_succ',partialCost,mul_sum,add_comm _ (w^0*c (0+k))]
  simp only [pow_zero,one_mul,zero_add,pow_succ',mul_assoc,Nat.succ_add,Nat.add_succ]

theorem series_upper {F : ℕ → ℝ≥0∞} (he : ∀ n, c n + w*F (n+1) ≤ F n) :
    ∑' i, w^i*c i ≤ F 0 := by
  have hb (n k) : partialCost w c n k ≤ F k := by
    induction n generalizing k with
    | zero => simp [partialCost]
    | succ n ih =>
      rw [partial_succ]
      exact (add_le_add_right (mul_le_mul_right (ih _) _) _).trans (he k)
  exact ENNReal.tsum_le_of_sum_range_le (fun n => by simpa [partialCost] using hb n 0)

theorem series_lower {F : ℕ → ℕ → ℝ≥0∞} (hz : ∀ k, F 0 k = 0)
    (he : ∀ n k, F (n+1) k ≤ c k + w*F n (k+1)) (n : ℕ) :
    F n 0 ≤ ∑' i, w^i*c i := by
  have hb (k) : F n k ≤ partialCost w c n k := by
    induction n generalizing k with
    | zero => simp [hz,partialCost]
    | succ n ih =>
      rw [partial_succ]
      exact (he n k).trans (add_le_add_right (mul_le_mul_right (ih _) _) _)
  exact (hb 0).trans (by simpa [partialCost] using
    (sum_le_tsum (f := fun i => w^i*c i) (range n)))

end Decision

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {x : V d} {ρ : ControlLaw d}
    {ν β θ K : ℝ}

theorem Admissible.path_inequality (H : C.Admissible D β x ρ) (hs : C.Strict D ν) (n : ℕ)
    (hθ : 0 ≤ θ) {g f : V d → ℝ} (hg : ValueLip g K) (hp : ∀ y, 0 ≤ g y)
    (he : C.Equation D ν β θ g f) :
    pathCost ρ n f ≤ C.expectedCost D ν ρ n + ENNReal.ofReal θ * pathCost ρ (n+1) g := by
  rw [← H.expected_bell hs n hθ hg hp]
  apply lintegral_mono_ae
  filter_upwards [(H.2.2 n).1] with ω hw
  exact ENNReal.ofReal_le_ofReal (he.le hw.1 hw.2)

namespace TrackingData
variable (T : C.TrackingData D ν) (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
include T h hS hs hθ

theorem path_lower (H : C.Admissible D β x ρ) :
    ENNReal.ofReal (C.infiniteCost D ν β θ x) ≤
      ∑' i : ℕ, ENNReal.ofReal θ ^ i * C.expectedCost D ν ρ i := by
  have hr := T.regular h hS hs hθ
  have he := T.equation h hS hs hθ
  apply le_of_tendsto' (ENNReal.tendsto_ofReal (T.limit h hS hs hθ β x))
  intro n
  change ENNReal.ofReal (C.horizon D ν θ n β x) ≤ _
  rw [← pathCost_zero H]
  exact Decision.series_lower (F := fun n k => pathCost ρ k (C.horizon D ν θ n β))
    (fun k => by simp [pathCost,horizon]) (fun m k =>
    H.path_inequality hs k hθ.1.le ((hr m).lip β) ((hr m).nonneg β) (he m β)) n

theorem path_attain (β : ℝ) (hx : x ∈ tangent d) :
    ∃ ρ, C.Admissible D β x ρ ∧
      ∑' i : ℕ, ENNReal.ofReal θ ^ i * C.expectedCost D ν ρ i ≤
        ENNReal.ofReal (C.infiniteCost D ν β θ x) := by
  have hr := T.infinite h hS hs hθ
  let F := C.infiniteCost D ν β θ
  have hl : ValueLip F T.K := hr.lip β
  obtain ⟨σ,hσ,hm⟩ := (T.fixed h hS hs hθ β).selector h hS.1 hθ.1.le hl (hr.convex β) hl
  obtain ⟨ρ,H,hf⟩ := (Decision.selector_law h hS.1 hx hσ (fun y hy => (hm y hy).1)).exists
  refine ⟨ρ,H,?_⟩
  rw [← pathCost_zero H]
  apply Decision.series_upper (F := fun k => pathCost ρ k F)
  intro n
  rw [← H.expected_bell hs n hθ.1.le hl (hr.nonneg β)]
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [(H.2.2 n).1,hf n] with ω hw he
  rw [he,(hm _ hw.1).2]

theorem discounted_eq (β : ℝ) (hx : x ∈ tangent d) :
    C.discounted D ν β θ x = ENNReal.ofReal (C.infiniteCost D ν β θ x) := by
  obtain ⟨ρ,H,he⟩ := T.path_attain h hS hs hθ β hx
  exact le_antisymm (iInf_le_of_le ρ (iInf_le_of_le H he))
    (le_iInf fun _ => le_iInf fun hi => T.path_lower h hS hs hθ hi)

theorem discounted_real (β : ℝ) (hx : x ∈ tangent d) :
    (C.discounted D ν β θ x).toReal = C.infiniteCost D ν β θ x := by
  rw [T.discounted_eq h hS hs hθ β hx,ENNReal.toReal_ofReal ((T.infinite h hS hs hθ).nonneg _ _)]

end TrackingData
end Cut
end Whittle
