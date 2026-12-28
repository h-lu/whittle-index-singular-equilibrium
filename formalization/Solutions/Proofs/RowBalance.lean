/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ProfileMoments

/-! # The row identity with the same innovation in both Gaussian arguments -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ} {i : Branch} {x u : V d}

namespace Cut

def rowBias (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (x : V d) :=
  C.B0 D ν β i (C.proj D x) x

def linearGap (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (x u : V d) :=
  C.d0 D ν β i (C.proj D x) u - C.minRow D ν β i (C.proj D x)

def correctionCost (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (p : V d × V d) :=
  C.correction D (C.bias D ν β i) p.1 p.2

end Cut

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem rowBias_cont :
    Continuous (fun p : ℝ × V d => C.rowBias D ν p.1 i p.2) := by
  have h : Continuous (fun p : ℝ × V d => (p.1,p.2,p.2)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)
  have ht := H.B0_rows.joint.comp h
  simp only [Function.comp_def] at ht
  exact ht

theorem rowBias_bound (hR : 0 < R) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ x, |C.rowBias D ν β i x| ≤ A*(1+‖x‖)^(growth i) := by
  obtain ⟨A,hA,ha⟩ := H.B0_rows.growth hR
  refine ⟨A,hA,fun β hβ x => (ha β hβ _ (C.proj_mem D x) x).trans ?_⟩
  rw [growth_eq,pow_succ',← mul_assoc]
  gcongr
  · exact le_add_of_nonneg_left zero_le_one
  · exact C.norm_proj D x

theorem linearGap_nonneg (hu : u ∈ C.face D ν β i (C.proj D x)) :
    0 ≤ C.linearGap D ν β i x u :=
  sub_nonneg.mpr ((H.least β (C.proj_mem D x)).2 ⟨u,hu,rfl⟩)

theorem linearGap_zero (β : ℝ) (x u : V d) :
    C.linearGap D ν β i x u = 0 ↔
      IsLeast (C.linearValues D ν β i (C.proj D x)) (C.d0 D ν β i (C.proj D x) u) := by
  have ha := H.least β (C.proj_mem D x)
  rw [Cut.linearGap,sub_eq_zero]
  exact ⟨fun he => he.symm ▸ ha,fun h => h.unique ha⟩

theorem rowBias_step (hx : x ∈ tangent d) (hu : u ∈ C.face D ν β i (C.proj D x)) :
    C.smooth D (C.rowBias D ν β i) (C.drift D x u) =
      C.Ykernel D ν β i (fun z => C.B0 D ν β i z (C.A D x)) (C.proj D x) +
      C.Ykernel D ν β i (fun z => C.B0 D ν β i z (C.B D u)) (C.proj D x) +
      ∫ z, C.cross D ν β i (C.proj D x) z ∂C.noise D := by
  have hi (v) := (H.B0_rows.profile v).next_int ν β i (C.proj D x)
  rw [Cut.smooth,Cut.Ykernel,Cut.Ykernel,← integral_add' (hi _) (hi _),
    ← integral_add ((hi _).add (hi _)) (H.cross_int _ _)]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have he : C.proj D (C.drift D x u+z) = C.nextY D ν β i (C.proj D x) z := by
    rw [map_add,Cut.nextY,H.mean_face hx hu]
  obtain ⟨L,hL⟩ := H.B0_rows.linear β _ (C.nextY_mem D ν β i (C.proj D x) z)
  simp only [Cut.rowBias,he,Pi.add_apply,Cut.cross,hL,map_add]
  rw [Cut.drift,map_add]

theorem row_balance (hx : x ∈ tangent d) (hu : u ∈ C.face D ν β i (C.proj D x)) :
    C.correction D (C.bias D ν β i) x u + C.smooth D (C.rowBias D ν β i) (C.drift D x u) =
    C.rowBias D ν β i x + C.secondCost D ν β i (C.proj D x) + C.linearGap D ν β i x u := by
  rw [H.correction_eq hx hu,H.rowBias_step hx hu,Cut.rowBias,
    H.B0_identity β (C.proj_mem D x) hx,Cut.linearGap,Cut.secondCost,Cut.minRow,Cut.d0]
  ring

end Support.BranchData
end Whittle
