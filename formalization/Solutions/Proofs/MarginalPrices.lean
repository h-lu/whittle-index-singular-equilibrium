/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.EvaluationSlope

/-! # Endpoint costs and the drift identity for the marginal prices -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {ν β : ℝ} {x u : V d}

theorem Singular.index_le (h : C.Singular D) (hS : D.Standard) :
    D.index C.ell ≤ D.index C.j := hS.2.2.2 h.lt.le

theorem Singular.j_price (h : C.Singular D) (hS : D.Standard) : D.index C.j ∈ C.prices D :=
  ⟨h.index_le hS,le_rfl⟩

theorem Singular.ell_price (h : C.Singular D) (hS : D.Standard) : D.index C.ell ∈ C.prices D :=
  ⟨le_rfl,h.index_le hS⟩

theorem Singular.j_cost (h : C.Singular D) (hS : D.Standard) (hv : ν ∈ C.prices D) :
    C.cost D ν C.j = slope C D C.j * (D.index C.j - ν) := by
  have h₀ : C.cost D (D.index C.j) C.j = 0 := by
    simp only [cost,vec_apply,high_j,Bool.not_true]
    exact hS.slack ((hS.passive _ _).mpr le_rfl)
  have he := h.cost_diff hS hv (h.j_price hS) C.j
  rw [h₀] at he
  rw [Support.slope,s_j]
  linarith

theorem Singular.ell_cost (h : C.Singular D) (hS : D.Standard) (hv : ν ∈ C.prices D) :
    C.cost D ν C.ell = slope C D C.ell * (ν - D.index C.ell) := by
  have h₀ : C.cost D (D.index C.ell) C.ell = 0 := by
    simp only [cost,vec_apply,h.high_ell,Bool.not_false]
    exact hS.slack (hS.active _ _ le_rfl)
  have he := h.cost_diff hS (h.ell_price hS) hv C.ell
  rw [h₀] at he
  rw [Support.slope,h.s_ell]
  linarith

theorem Singular.positive_strict (h : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν) :
    BothPositive C D := by
  have h₁ := hs.2 C.j
  have h₂ := hs.2 C.ell
  rw [h.j_cost hS hs.mem] at h₁
  rw [h.ell_cost hS hs.mem] at h₂
  exact ⟨pos_of_mul_pos_left h₁ (sub_nonneg.mpr hs.1.2.le),
    pos_of_mul_pos_left h₂ (sub_nonneg.mpr hs.1.1.le)⟩

theorem resolve_drift (C : Cut d) (hS : D.Standard) (hx : x ∈ tangent d) (u : V d) :
    resolvent C D (C.drift D x u - x) =
      ∑ i, u i • resolvent C D (C.change D i) - x := by
  have hR (i) := C.resolve hS (C.change_mem hS.1 i)
  symm
  apply (C.resolvent_iff hS ((tangent d).sub_mem (C.drift_mem hS.1 hx u) hx) _).mpr
  constructor
  · exact (tangent d).sub_mem (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (hR i).1) hx
  rw [map_sub,map_sum,drift,B_apply]
  conv_rhs =>
    arg 1; arg 2
    arg 2; ext i
    rw [← (hR i).2]
  simp only [smul_sub,sum_sub_distrib,map_smul]
  abel

theorem gamma_drift (C : Cut d) (hS : D.Standard) (hx : x ∈ tangent d)
    (hu : u ∈ C.actions β x) :
    dot (gamma C D) u = β + psi C D (C.drift D x u - x) := by
  rw [psi,C.resolve_drift hS hx,dot_sub,dot_sum]
  simp only [dot_smul]
  have hh : dot (gamma C D) u =
      dot C.s u + ∑ i, u i * dot C.H (resolvent C D (C.change D i)) := by
    simp only [dot,gamma,psi,vec_apply,add_mul,sum_add_distrib]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => mul_comm _ _)
  rw [hh,hu.2]
  ring

end Cut
end Whittle
