/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.RowRegression

/-! # Smooth averages of a row applied to its own Gaussian innovation -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Gaussian Support
namespace Cut
variable {d k : ℕ} {C : Cut d} {D : Arm d} {L : V d →L[ℝ] V d}
    {f : ℝ → V d → V d → ℝ}

def rowAverage (C : Cut d) (D : Arm d) (f : ℝ → V d → V d → ℝ) (β : ℝ) (m v : V d) :=
  C.projectedSmooth D (fun y => f β y v) m

namespace Rows
variable (F : C.Rows D k f)
include F

theorem evaluate (L : V d →L[ℝ] V d) :
    C.Profile D (k+1) (fun β y => f β y (L y)) := by
  refine ⟨F.joint.comp (continuous_fst.prodMk (continuous_snd.prodMk
    (L.continuous.comp ((C.proj D).continuous.comp continuous_snd)))),?_⟩
  intro R hR
  obtain ⟨A,hA,ha⟩ := F.growth hR
  refine ⟨A*‖L‖,by positivity,fun β hβ y hy => ?_⟩
  refine (ha _ hβ _ hy _).trans ?_
  have hl := (L.le_opNorm y).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hA) (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

theorem average_linear (β : ℝ) (m : V d) :
    ∃ A : V d →ₗ[ℝ] ℝ, C.rowAverage D f β m = A := by
  have hi (x) := ((F.profile x).shift β m).integrable
  refine ⟨{ toFun := C.rowAverage D f β m
            map_add' := ?_
            map_smul' := ?_ },rfl⟩
  · intro x y
    simp only [rowAverage,projected_formula]
    rw [← integral_add (hi x) (hi y)]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    obtain ⟨A,ha⟩ := F.linear β _ (C.proj_mem D (m+z))
    simp only [ha,map_add A]
  intro c x
  simp only [rowAverage,projected_formula,RingHom.id_apply,smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  obtain ⟨A,ha⟩ := F.linear β _ (C.proj_mem D (m+z))
  simp only [ha,map_smul,smul_eq_mul]

theorem average_expand (β : ℝ) (m v : V d) :
    C.rowAverage D f β m v =
      ∑ j, v j * C.projectedSmooth D (fun y => f β y (e j)) m := by
  obtain ⟨A,ha⟩ := F.average_linear β m
  have ht := congrArg A (coord_synthesis v)
  simp only [map_sum,map_smul,smul_eq_mul] at ht
  change C.rowAverage D f β m v = ∑ j, v j * C.rowAverage D f β m (e j)
  rw [ha]
  exact ht.symm

theorem affine_integral (hL : C.Lifts D L) (β : ℝ) (m u : V d) :
    (∫ z, f β (C.proj D (m+z)) (u+z) ∂C.noise D) =
      C.projectedSmooth D (fun y => f β y (C.regress D L y)) m +
        C.rowAverage D f β m (u-C.regress D L (C.proj D m)) := by
  rw [F.regress_integral hL β m u,rowAverage,projected_formula,projected_formula,
    ← integral_add (((F.evaluate (C.regress D L)).shift β m).integrable)
      (((F.profile _).shift β m).integrable)]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  obtain ⟨A,ha⟩ := F.linear β _ (C.proj_mem D (m+z))
  simp only [ha,← map_add]
  rw [map_add (C.proj D),map_add]
  simp only [map_add,map_sub]
  abel

theorem cross_integral (hL : C.Lifts D L) (β : ℝ) (m : V d) :
    (∫ z, f β (C.proj D (m+z)) z ∂C.noise D) =
      C.projectedSmooth D (fun y => f β y (C.regress D L y)) m -
        C.rowAverage D f β m (C.regress D L (C.proj D m)) := by
  obtain ⟨A,ha⟩ := F.average_linear β m
  simpa only [ha,zero_add,zero_sub,map_neg,sub_eq_add_neg] using F.affine_integral hL β m 0

end Rows
end Cut
end Whittle
