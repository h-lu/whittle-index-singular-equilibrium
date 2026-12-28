/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CovarianceLift

/-! # Projected normal coupling at the faster scale -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support MatrixOrder
namespace Trial
variable {d : ℕ} {C : Cut d} {D : Arm d}

theorem update_cost (h : C.Singular D) (hD : D.Stochastic) (hr : C.Rank D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ b m l,
      RMS ((multivariateGaussian 0 (enlarged C D b m l)).map (C.proj D))
        ((C.noise D).map (C.proj D)) (M*b.t*size (C.X b m) (C.U b m l)) := by
  obtain ⟨K,hK,hk⟩ := lift_bound h hD hr
  obtain ⟨L,hL,hl⟩ := linear_bound (root C D)
  obtain ⟨J,hJ,hj⟩ := second_limit (stdGaussian (V d))
  refine ⟨L*K*J,by positivity,?_⟩
  intro b m l
  obtain ⟨T,ht,hb,he⟩ := hk b m l
  let w := root C D
  let S := linear (CFC.sqrt (1+T))
  have hw := w.continuous_of_finiteDimensional.measurable
  have hs := S.continuous_of_finiteDimensional.measurable
  have hp := (C.proj D).continuous.measurable
  let r := size (C.X b m) (C.U b m l)
  have ht' := b.t_pos
  have hr' : 0 < r := size_pos _ _
  rw [← shifted_law C D (Matrix.PosSemidef.one.add ht) (enlarged_psd h hD _ _ _) he,
    Cut.noise,gaussian_map,Measure.map_map hp (linear _).continuous_of_finiteDimensional.measurable]
  apply SqBound.rms (hp.comp (hw.comp hs)) (hp.comp hw) _
    (show 0 ≤ L*K*J*b.t*r by positivity) (le_refl _)
  apply SqBound.dominate (by fun_prop) (hj.1.const_mul ((L*K*b.t*r)^2))
  · filter_upwards with z
    change ‖C.proj D (w (S z)) - C.proj D (w z)‖^2 ≤ (L*K*b.t*r)^2 * ‖z‖^2
    rw [← map_sub,← map_sub,← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((C.norm_proj D _).trans ((hl _).trans ?_)) 2
    exact (mul_le_mul_of_nonneg_left ((positive_update ht z).trans (hb z)) hL).trans_eq
      (by unfold r; ring)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hj.2 (sq_nonneg _)).trans_eq (by ring)

theorem projected (h : C.Singular D) (hS : D.Standard) (hr : C.Rank D) :
    ∃ M : ℝ, 0 < M ∧ ∀ b m l, Feasible b m l →
      RMS ((xiLaw C D b m l).map (C.proj D))
        ((C.noise D).map (C.proj D)) (M*b.t*size (C.X b m) (C.U b m l)) := by
  obtain ⟨K,hK,hk⟩ := enlarge h hS
  obtain ⟨L,hL,hl⟩ := update_cost h hS.1 hr
  refine ⟨2*(K+L),by positivity,?_⟩
  intro b m l hf
  have he := (hk b m l hf).map (C.proj D).continuous.measurable zero_le_one
    (fun x y => by rw [one_mul,← map_sub]; exact C.norm_proj D _)
  exact (he.trans (hl b m l)).mono (by exact le_of_eq (by ring))

theorem projected_if (h : C.Singular D) (hS : D.Standard) :
    ∃ M : ℝ, 0 < M ∧ ∀ b m l, Feasible b m l → C.Rank D →
      RMS ((xiLaw C D b m l).map (C.proj D))
        ((C.noise D).map (C.proj D)) (M*b.t*size (C.X b m) (C.U b m l)) := by
  by_cases hr : C.Rank D
  · obtain ⟨K,hK,hk⟩ := projected h hS hr
    exact ⟨K,hK,fun b m l hf _ => hk b m l hf⟩
  exact ⟨1,one_pos,fun _ _ _ _ he => (hr he).elim⟩

end Trial

theorem Proofs.normalCoupling : Lemma_4_3 := by
  intro d D C hS h
  obtain ⟨A,hA,ha⟩ := Trial.full h hS
  obtain ⟨B,hB,hb⟩ := Trial.projected_if h hS
  obtain ⟨K,hK,hk⟩ := Trial.retained h hS
  obtain ⟨L,hL,hl⟩ := Trial.actual_normal h hS.1
  refine ⟨A+B+K+L,by positivity,?_⟩
  intro b m l hf
  have ht := b.t_pos
  have hs := size_pos (C.X b m) (C.U b m l)
  exact ⟨(ha b m l hf).mono (by gcongr; linarith),fun hr =>
    (hb b m l hf hr).mono (by gcongr; linarith),
    (hk b m l hf).mono (by gcongr; linarith),
    (hl b m l hf).mono (by gcongr; linarith)⟩

end Whittle
