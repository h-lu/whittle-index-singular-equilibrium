/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.NormalScales
public import Solutions.Proofs.CostEnergy

/-! # A minimizing action close to each feasible action -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Real (exp exp_pos exp_le_exp)
open Support Metric EqualitySystem

def expQuad (M r : ℝ) := M * exp (M*r^2)
variable {M P r s : ℝ}

theorem expQuad_pos (hM : 0 < M) (r : ℝ) : 0 < expQuad M r := mul_pos hM (exp_pos _)

theorem expQuad_mono (hM : 0 ≤ M) (hp : M ≤ P) (r : ℝ) :
    expQuad M r ≤ expQuad P r := by
  unfold expQuad
  gcongr
  exact hM.trans hp

theorem expQuad_combine {A B : ℝ} (ha : 0 ≤ A) (ha' : A ≤ M) (hb' : B ≤ M) (r : ℝ) :
    A * exp (B*r^2) ≤ expQuad M r := by
  unfold expQuad
  gcongr
  exact ha.trans ha'

theorem expQuad_scale (hM : 0 ≤ M) (hr : 0 ≤ r) (hs : r ≤ P*s) :
    expQuad M r ≤ M * exp ((M*P^2)*s^2) := by
  rw [expQuad,mul_assoc M (P^2),← mul_pow]
  gcongr

namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ} {x u : V d}

def NearMinimum (C : Cut d) (D : Arm d) (ν β M : ℝ) :=
  ∀ x ∈ tangent d, ∀ u ∈ C.actions β x,
    ∃ w ∈ C.minimizers D ν β x, ‖u-w‖^2 ≤ expQuad M (size x u) * C.residual D ν β x u

theorem Singular.near_minimum (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    (hr : C.Rank D) (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ β, |β| ≤ R → C.NearMinimum D ν β M := by
  obtain ⟨T⟩ := h.trackingData hS ν
  obtain ⟨A,B,hA,hB,hg⟩ := h.matrix_energy hS hs hr hR
  obtain ⟨U,hU,hu'⟩ := h.minimum_bound hS hs hR
  obtain ⟨F,hF,hf⟩ := error (C.optimalMatrix D ν)
  let P := 1+U
  let M := F^2*A + B*P^2
  refine ⟨M,by unfold M; positivity,?_⟩
  intro β hβ x hx u hu
  have H := T.optimal h hS hs β
  obtain ⟨v,hv⟩ := H.minima hx
  have he := (H.minima_projection h hS.1 hx).trans (H.fiber_eq h hS hs hr hx)
  have ha : v ∈ fiber (C.optimalMatrix D ν) (C.optimalRhs D ν β x) := he ▸ hv
  obtain ⟨w,hw,hw'⟩ := (structure_fiber _ _).1.exists_infDist_eq_dist ⟨v,ha⟩ u
  have hk := hf _ ⟨v,ha⟩ u hu.1
  rw [hw',dist_eq_norm,← ha.2,← map_sub] at hk
  refine ⟨w,he.symm ▸ hw,?_⟩
  have hs' : size x u ≤ P * size x u := le_mul_of_one_le_left
    (size_pos _ _).le (le_add_of_nonneg_right hU.le)
  have hx' : ‖x‖ ≤ P * size x u := le_trans (by unfold size; linarith [norm_nonneg u]) hs'
  have hu'' : ‖u‖ ≤ P * size x u := le_trans (by unfold size; linarith [norm_nonneg x]) hs'
  have hv' : ‖v‖ ≤ P * size x u := by
    refine (hu' β hβ x hx v hv).trans ?_
    rw [size]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (le_add_of_nonneg_right (norm_nonneg _)) (by positivity) (by unfold P; positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (hg β hβ x hx u hu v hv _ hx' hu'' hv')
    (sq_nonneg F)).trans ?_
  rw [← mul_assoc,← mul_assoc,mul_pow P,← mul_assoc B]
  apply mul_le_mul_of_nonneg_right _ (H.residual_nonneg hx hu)
  exact expQuad_combine (by positivity) (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (by positivity)) _

end Cut
end Whittle
