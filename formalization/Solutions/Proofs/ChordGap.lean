/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Curvature

/-! # Uniform convexity on each projected ball -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos exp_le_exp)
open scoped ContDiff
variable {d : ℕ} {f : V d → ℝ} {x y : V d} {r c : ℝ} {S : Submodule ℝ (V d)}

theorem chord_midpoint (hf : ContDiff ℝ ∞ f)
    (hd : ∀ m ∈ S, ‖m‖ ≤ r → ∀ v ∈ S, c * ‖v‖^2 ≤ diagonal 2 f m v)
    (hx : x ∈ S) (hy : y ∈ S) (hx' : ‖x‖ ≤ r) (hy' : ‖y‖ ≤ r) :
    c * ‖x-y‖^2 ≤ 4 * (f x + f y - 2 * f ((1/2:ℝ) • x + (1/2:ℝ) • y)) := by
  let m := (1/2:ℝ) • x + (1/2:ℝ) • y
  let v := (1/2:ℝ) • (x-y)
  have hv : v ∈ S := S.smul_mem _ (S.sub_mem hx hy)
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  have hm : m ∈ S := S.convex hx hy hp hp (by norm_num)
  have ha : m + v = x := by unfold m v; module
  have hb : m + -v = y := by unfold m v; module
  have hm' : ‖m‖ ≤ r := by
    unfold m
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hp]
    linarith
  have ht (w : V d) (hw : w ∈ S) (hB : ‖m+w‖ ≤ r) :
      c * ‖w‖^2 ≤ 2 * (f (m+w) - f m - fderiv ℝ f m w) := by
    obtain ⟨t,hu,he⟩ := expand_two hf m w
    have hr' : ‖m+t • w‖ ≤ r := by
      rw [show m+t • w = (1-t) • m + t • (m+w) by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hu.2.le),Real.norm_of_nonneg hu.1.le]
      linarith only [mul_le_mul_of_nonneg_left hm' (sub_nonneg.mpr hu.2.le),
        mul_le_mul_of_nonneg_left hB hu.1.le]
    refine (hd _ (S.add_mem hm (S.smul_mem t hw)) hr' _ hw).trans_eq ?_
    rw [he]
    ring
  have h₁ := ht v hv (by rwa [ha])
  have h₂ := ht (-v) (S.neg_mem hv) (by rwa [hb])
  rw [ha] at h₁
  rw [hb,map_neg,norm_neg] at h₂
  have hn : ‖v‖ = ‖x-y‖/2 := by unfold v; rw [norm_smul,Real.norm_of_nonneg hp]; ring
  rw [hn] at h₁ h₂
  change _ ≤ 4 * (f x + f y - 2 * f m)
  linarith only [h₁,h₂]

namespace Cut
variable {C : Cut d} {D : Arm d} {ν β K M : ℝ} {u w : V d}

def actionMean (C : Cut d) (D : Arm d) (x u : V d) := C.proj D (C.drift D x u)

theorem actionMean_mem (C : Cut d) (D : Arm d) (x u : V d) : C.actionMean D x u ∈ C.visible D :=
  C.proj_mem D _

theorem Candidate.smooth_mean (H : C.Candidate D ν β K (C.JOpt D ν β) (C.v D ν β))
    (h : C.Singular D) (hD : D.Stochastic) (hx : x ∈ tangent d) (u : V d) :
    C.smooth D (C.v D ν β) (C.drift D x u) =
      C.projectedSmooth D (C.v D ν β) (C.actionMean D x u) := by
  rw [actionMean,H.normal.factor.projected_eq h hD (C.proj_tangent D _)]
  exact H.normal.factor.smooth h hD (C.drift_mem hD hx u) (C.proj_tangent D _)
    (C.proj_proj D _).symm

end Cut
end Whittle
