/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.TensorForms
public import Solutions.Proofs.WindowGeometry
public import Solutions.Proofs.FaceContinuity

/-! # Window bounds for the two minimizing faces and their projected means -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d n : ℕ} {C : Cut d} {D : Arm d} {ν β R : ℝ} {i : Branch} {x y : V d}

theorem Cut.drift_growth (C : Cut d) (D : Arm d) :
    ∃ L : ℝ, 0 < L ∧ ∀ x u, 1+‖C.drift D x u‖ ≤ L*size x u := by
  obtain ⟨A,hA,ha⟩ := linear_bound (C.A D)
  obtain ⟨B,hB,hb⟩ := linear_bound (C.B D)
  refine ⟨1+A+B,by positivity,fun x u => ?_⟩
  rw [Cut.drift,size]
  linarith only [norm_add_le (C.A D x) (C.B D u),ha x,hb u,
    hA,hB,norm_nonneg x,norm_nonneg u,
    mul_nonneg hA (norm_nonneg u),mul_nonneg hB (norm_nonneg x)]

namespace Support.BranchData
variable (H : BranchData C D ν i)
include H

theorem face_info (β : ℝ) (hy : y ∈ C.visible D) :
    (C.face D ν β i y).Nonempty ∧ IsCompact (C.face D ν β i y) ∧
      Convex ℝ (C.face D ν β i y) := by
  cases i with
  | priority => exact ⟨Set.singleton_nonempty _,isCompact_singleton,convex_singleton _⟩
  | optimum =>
    have hp := Proofs.face _ _ _ _ H.1 H.2.1 H.2.2.2 H.2.2.1 β y (Cut.visible_mem hy)
    dsimp only at hp
    rw [Cut.proj_self hy] at hp
    exact ⟨hp.1,hp.2.1,hp.2.2.1⟩

theorem face_bound (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ β, |β| ≤ R → ∀ y ∈ C.visible D, ∀ u ∈ C.face D ν β i y,
      ‖u‖ ≤ A*(1+‖y‖) := by
  cases i with
  | priority =>
    obtain ⟨A,hA,ha⟩ := C.w_growth hR
    exact ⟨A,hA,fun β hβ y _ u hu => (show u = C.w β y from hu) ▸ ha β hβ y⟩
  | optimum =>
    obtain ⟨A,hA,ha⟩ := H.2.1.minimum_bound H.1 H.2.2.2 hR
    exact ⟨A,hA,fun β hβ y hy => ha β hβ y (Cut.visible_mem hy)⟩

theorem mean_bound (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ β, |β| ≤ R → ∀ y ∈ C.visible D,
      1+‖C.projectedMean D ν β i y‖ ≤ A*(1+‖y‖) := by
  obtain ⟨A,hA,ha⟩ := H.face_bound hR
  obtain ⟨B,hB,hb⟩ := C.drift_growth D
  refine ⟨B*(1+A),by positivity,?_⟩
  intro β hβ y hy
  obtain ⟨u,hu⟩ := (H.face_info β hy).1
  have hm := H.mean_face (Cut.visible_mem hy)
    (show u ∈ C.face D ν β i (C.proj D y) by rwa [Cut.proj_self hy])
  rw [Cut.proj_self hy] at hm
  rw [hm,mul_assoc]
  refine (add_le_add le_rfl (C.norm_proj D _)).trans ((hb y u).trans ?_)
  rw [size,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (ha β hβ y hy u hu)) hB.le

theorem mean_derivative (hR : 0 < R) (hn : n ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ y ∈ C.visible D,
      ‖iteratedFDeriv ℝ n (C.projectedSmooth D (C.bias D ν β i)) (C.projectedMean D ν β i y)‖ ≤
        A*(1+‖y‖)^(rowDegree i) := by
  obtain ⟨A,hA,ha⟩ := H.mean_bound hR
  obtain ⟨B,hB,hb⟩ := H.bias_derivative hR hn
  refine ⟨B*A^(rowDegree i),by positivity,?_⟩
  intro β hβ y hy
  rw [mul_assoc,← mul_pow]
  exact (hb β hβ _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (ha β hβ y hy) _) hB)

theorem joint_mean_derivative (n : ℕ) :
    Continuous (fun z : ℝ × V d =>
      iteratedFDeriv ℝ n (C.projectedSmooth D (C.bias D ν z.1 i))
        (C.projectedMean D ν z.1 i (C.proj D z.2))) :=
  (H.bias_joint n).comp (continuous_fst.prodMk H.mean_cont)

end Support.BranchData
end Whittle
