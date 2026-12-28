/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CrossCost

/-! # Stability of the minimum of a linear form over a moving compact face -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Metric Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β γ R : ℝ} {i : Branch} {x y u : V d}

namespace Cut

def coefficients (f : V d → ℝ) := vec (fun j => f (e j))

theorem Rows.dot_coeff {k : ℕ} {f : ℝ → V d → V d → ℝ}
    (F : C.Rows D k f) (β : ℝ) (hx : x ∈ C.visible D) (u : V d) :
    dot u (coefficients (f β x)) = f β x u :=
  (F.expand β hx u).symm

theorem Rows.coeff_cont {k : ℕ} {f : ℝ → V d → V d → ℝ}
    (F : C.Rows D k f) :
    Continuous (fun z : ℝ × V d => coefficients (f z.1 (C.proj D z.2))) :=
  vec_continuous.comp (continuous_pi fun j => (F.profile (e j)).cont)

def minRow (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (y : V d) :=
  sInf (C.linearValues D ν β i y)

def rowVector (C : Cut d) (D : Arm d) (ν β : ℝ) (i : Branch) (y : V d) :=
  coefficients (C.d0 D ν β i y)

end Cut

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem row_dot (β : ℝ) (hy : y ∈ C.visible D) (v : V d) :
    dot v (C.rowVector D ν β i y) = C.d0 D ν β i y v :=
  H.d0_rows.dot_coeff _ hy v

theorem least (β : ℝ) (hy : y ∈ C.visible D) :
    IsLeast (C.linearValues D ν β i y) (C.minRow D ν β i y) := by
  obtain ⟨hn,hc,_⟩ := H.face_info β hy
  obtain ⟨L,he⟩ := H.d0_rows.linear β _ hy
  have ht : Continuous (C.d0 D ν β i y) := he.symm ▸ L.continuous_of_finiteDimensional
  obtain ⟨u,hu,hm⟩ := hc.exists_isMinOn hn ht.continuousOn
  have hh : IsLeast (C.linearValues D ν β i y) (C.d0 D ν β i y u) :=
    ⟨⟨_,hu,rfl⟩,by rintro _ ⟨v,hv,rfl⟩; exact hm hv⟩
  rwa [Cut.minRow,hh.csInf_eq]

theorem face_near (hx : x ∈ C.visible D) (hy : y ∈ C.visible D)
    (hu : u ∈ C.face D ν β i x) (γ : ℝ) :
    ∃ w ∈ C.face D ν γ i y, ‖u-w‖ ≤ hausdorffDist (C.face D ν β i x) (C.face D ν γ i y) := by
  obtain ⟨hn,hc,_⟩ := H.face_info β hx
  obtain ⟨hn',hc',_⟩ := H.face_info γ hy
  obtain ⟨w,hw,hd⟩ := hc'.exists_infDist_eq_dist hn' u
  rw [dist_eq_norm] at hd
  exact ⟨w,hw,hd.symm.trans_le (infDist_le_hausdorffDist_of_mem hu
    (hausdorffEDist_ne_top_of_nonempty_of_bounded hn hn' hc.isBounded hc'.isBounded))⟩

theorem min_diff (hx : x ∈ C.visible D) (hy : y ∈ C.visible D)
    (hr : ∀ u ∈ C.face D ν β i x, ‖u‖ ≤ R) (γ : ℝ) :
    C.minRow D ν γ i y - C.minRow D ν β i x ≤
      (‖C.rowVector D ν β i x‖ + ‖C.rowVector D ν γ i y‖) *
        hausdorffDist (C.face D ν β i x) (C.face D ν γ i y) +
      R * ‖C.rowVector D ν β i x - C.rowVector D ν γ i y‖ := by
  obtain ⟨u,hu,he⟩ := (H.least β hx).1
  obtain ⟨w,hw,hb⟩ := H.face_near hx hy hu γ
  have ht := (H.least γ hy).2 (show C.d0 D ν γ i y w ∈ C.linearValues D ν γ i y from ⟨w,hw,rfl⟩)
  let a := C.rowVector D ν β i x
  let b := C.rowVector D ν γ i y
  rw [← he,← H.row_dot β hx]
  rw [← H.row_dot γ hy] at ht
  refine (sub_le_sub ht le_rfl).trans ?_
  change dot w b - dot u a ≤ _
  rw [show dot w b - dot u a = dot (w-u) b + dot u (b-a) by
    rw [dot_comm (w-u),dot_sub,dot_sub,dot_comm b,dot_comm b]; ring]
  apply add_le_add
  · refine (le_abs_self _).trans ((abs_dot _ _).trans ?_)
    rw [mul_comm,norm_sub_rev]
    exact mul_le_mul (le_add_of_nonneg_left (norm_nonneg _)) hb (norm_nonneg _) (by positivity)
  · refine (le_abs_self _).trans ((abs_dot _ _).trans ?_)
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (hr u hu) (norm_nonneg _)

end Support.BranchData
end Whittle
