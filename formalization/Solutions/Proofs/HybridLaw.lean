/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.CoupledWeights

/-! # Replacing only the retained sum by an independent base Gaussian -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
open Real (exp exp_pos)
variable {d : ℕ} {μ ν : Measure (V d)} {a b c M N : ℝ}

theorem TangentTail.relax (h : TangentTail μ a M) (hc : c ≤ a) (hM : M ≤ N) :
    TangentTail μ c N :=
  ⟨h.carrier,square_major h.tail.1 (h.tail.2.trans hM)
    (ae_of_all _ fun _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))⟩

theorem TangentTail.plus [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : TangentTail μ a M) (h' : TangentTail ν b N) (hc : 0 < c)
    (ha : 2*c ≤ a) (hb : 2*c ≤ b) (hM : 0 ≤ M) :
    TangentTail (plusLaw μ ν) c (M*N) := by
  let f := fun z : V d × V d => z.1+z.2
  have hf : Measurable f := by unfold f; fun_prop
  constructor
  · apply (ae_map_iff hf.aemeasurable (tangent d).isClosed_of_finiteDimensional.measurableSet).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.carrier,
      Measure.quasiMeasurePreserving_snd.ae h'.carrier] with z hx hy
    exact (tangent d).add_mem hx hy
  have hi := h.tail.1.mul_prod h'.tail.1
  have hm : (∫ z : V d × V d, sqWeight a z.1 * sqWeight b z.2 ∂μ.prod ν) ≤ M*N := by
    rw [integral_prod_mul (sqWeight a) (sqWeight b)]
    exact mul_le_mul h.tail.2 h'.tail.2 (integral_nonneg fun _ => (exp_pos _).le) hM
  have he (z : V d × V d) : sqWeight c (f z) ≤ sqWeight a z.1 * sqWeight b z.2 := by
    rw [sqWeight,sqWeight,sqWeight,← Real.exp_add,Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z.1 z.2) 2) hc.le).trans ?_
    nlinarith only [mul_nonneg hc.le (sq_nonneg (‖z.1‖-‖z.2‖)),
      mul_le_mul_of_nonneg_right ha (sq_nonneg ‖z.1‖),
      mul_le_mul_of_nonneg_right hb (sq_nonneg ‖z.2‖)]
  have hj := hi.mono_nonneg ((sqWeight_cont d c).measurable.comp hf).aestronglyMeasurable
    (ae_of_all _ fun _ => (sqWeight_pos c _).le) (ae_of_all _ he)
  refine ⟨(integrable_map_measure (sqWeight_cont d c).aestronglyMeasurable
    hf.aemeasurable).mpr hj,?_⟩
  change (∫ z, sqWeight c z ∂(μ.prod ν).map f) ≤ M*N
  rw [integral_map hf.aemeasurable (sqWeight_cont d c).aestronglyMeasurable]
  exact (integral_mono hj hi he).trans hm

namespace Trial
variable {D : Arm d} {C : Cut d}

def hybrid (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) :=
  plusLaw (C.noise D) (partLaw C D b m l true)

theorem hybrid_bound (h : C.Singular D) (hS : D.Standard) :
    ∃ c M K : ℝ, 0 < c ∧ 0 < M ∧ 0 < K ∧ ∀ b m l, Feasible b m l →
      TangentTail (xiLaw C D b m l) c M ∧ TangentTail (hybrid C D b m l) c M ∧
      RMS (xiLaw C D b m l) (hybrid C D b m l) (K*b.t*size (C.X b m) (C.U b m l)) := by
  obtain ⟨a,ha,hi⟩ := IsGaussian.exists_integrable_exp_sq (C.noise D)
  obtain ⟨K,hK,hk⟩ := retained h hS
  let P := ∫ z, sqWeight a z ∂C.noise D
  have hP : 0 ≤ P := integral_nonneg fun _ => (sqWeight_pos _ _).le
  have hn : TangentTail (C.noise D) a P := ⟨(h.centered hS.1).2.1,hi,le_rfl⟩
  let c := min a (rate d) / 2
  have hb := bound_pos hS.1.1
  have hr := rate_pos hS.1.1
  have hc : 0 < c := by unfold c; positivity
  have hca : 2*c ≤ a := by unfold c; linarith [min_le_left a (rate d)]
  have hcb : 2*c ≤ rate d := by unfold c; linarith [min_le_right a (rate d)]
  refine ⟨c,bound d + P*bound d,2*K,hc,by positivity,by positivity,?_⟩
  intro b m l hf
  have he : TangentTail (xiLaw C D b m l) (rate d) (bound d) :=
    ⟨(xi_centered h hS.1 hf).2.1,atoms.integrable _ _ _,xi_exp h hS.1 hf⟩
  have hv := part_centered C hS.1 b m l true
  have := hv.1
  have hw : TangentTail (partLaw C D b m l true) (rate d) (bound d) :=
    ⟨hv.2.1,part_tail C hS.1 hf true⟩
  refine ⟨he.relax (by linarith) (le_add_of_nonneg_right (by positivity)),
    (hn.plus hw hc hca hcb hP).relax le_rfl (le_add_of_nonneg_left hb.le),?_⟩
  rw [parts_sum h hS.1 hf]
  exact ((hk b m l hf).plus (RMS.refl _)).mono (by ring_nf; exact le_rfl)

end Trial
end Whittle
