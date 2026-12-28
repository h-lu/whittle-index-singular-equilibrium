/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SwitchedExpansion

/-! # The retained correction has derivatives of linear growth in the shift -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Lattice
open scoped ContDiff
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν R : ℝ} {i : Branch}

theorem kept_forms (C : Cut d) (D : Arm d) (h : V d → ℝ) (x u y : V d) :
    let g := C.projectedSmooth D h
    keptTerm C D h x u y =
      secondForm (C.baseCov D) (iteratedFDeriv ℝ 2 g y) (x-u) +
      thirdForm (C.third D) (iteratedFDeriv ℝ 3 g y) := by
  simp only [secondForm_apply,thirdForm_apply,PiLp.sub_apply,keptTerm,minus]
  rfl

theorem eval_jet {f : ℝ → V d → (V d →L[ℝ] ℝ)} {g : ℝ → V d → ℝ}
    (h : JetBounds R 1 f) (h' : JetBounds R 1 g) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ x u : V d,
      let F := fun y => f β y (x-u)+g β y
      ContDiff ℝ ∞ F ∧ ∀ y, ‖iteratedFDeriv ℝ n F y‖ ≤ A*size x u*(1+‖y‖)^1 := by
  obtain ⟨P,hP,hp⟩ := h.bound n
  obtain ⟨Q,hQ,hq⟩ := h'.bound n
  let L : V d →L[ℝ] (V d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  refine ⟨P+Q,by positivity,?_⟩
  intro β hβ x u
  have hv := (h.smooth β).clm_apply (contDiff_const (c := x-u))
  refine ⟨hv.add (h'.smooth β),fun y => ?_⟩
  change ‖iteratedFDeriv ℝ n ((L (x-u)) ∘ (f β) + g β) y‖ ≤ _
  rw [iteratedFDeriv_add_apply ((L _).contDiff.comp (h.smooth β) |>.of_le (by simp) |>.contDiffAt)
    ((h'.smooth β).of_le (by simp) |>.contDiffAt)]
  have he : ‖L (x-u)‖ ≤ size x u := by
    apply ContinuousLinearMap.opNorm_le_bound _ (size_pos _ _).le
    intro f
    change ‖f (x-u)‖ ≤ _
    rw [mul_comm]
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le x u).trans (show ‖x‖+‖u‖ ≤ size x u by unfold size; linarith))
      (norm_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add
    (((L (x-u)).norm_iteratedFDeriv_comp_left (h.smooth β).contDiffAt (by simp)).trans
      (mul_le_mul he (hp β hβ y) (norm_nonneg _) (size_pos _ _).le))
    (hq β hβ y)).trans ?_)
  have hu := le_mul_of_one_le_right (show 0 ≤ Q*(1+‖y‖)^1 by positivity) (size_one x u)
  linarith only [hu]

theorem Support.BranchData.kept_jets (H : BranchData C D ν i) (hR : 0 < R) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β, |β| ≤ R → ∀ x u : V d,
      let F := keptTerm C D (C.bias D ν β i) x u
      ContDiff ℝ ∞ F ∧ ∀ y, ‖iteratedFDeriv ℝ n F y‖ ≤ A*size x u*(1+‖y‖)^1 := by
  have h := H.bias_jets hR
  obtain ⟨A,hA,ha⟩ := eval_jet ((h.jet 2).left (secondForm (C.baseCov D)))
    ((h.jet 3).left (thirdForm (C.third D))) n
  refine ⟨A,hA,fun β hβ x u => ?_⟩
  rw [show keptTerm C D (C.bias D ν β i) x u = _ from funext (kept_forms C D _ x u)]
  exact ha β hβ x u

end Whittle
