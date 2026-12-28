/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FiniteLower

/-! # Conditional comparison for Lipschitz values on the observable subspace -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {K M ε : ℝ} {g : V d → ℝ} {y : V d}
    {T : V d →L[ℝ] V d} {s : Budget → ℝ} {b : Budget} {m l : Counts d}

theorem ValueLip.project (hg : ValueLip g K) {μ : Measure (V d)}
    (ht : ∀ x ∈ tangent d, g x = g (T x)) (hy : y ∈ tangent d)
    (hm : carriedBy (tangent d) μ) :
    (∫ z, g (y+z) ∂μ) = ∫ z, g (T y + z) ∂μ.map T := by
  have hc := hg.cont
  rw [integral_map T.continuous.measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [hm] with z hz
  rw [← map_add,← ht _ ((tangent d).add_mem hy hz)]

theorem NoiseRate.lip_compare (H : NoiseRate C D T s M) (h : C.Singular D) (hD : D.Stochastic)
    (hg : ValueLip g K) (ht : ∀ x ∈ tangent d, g x = g (T x)) (hf : Feasible b m l) :
    |countNext D b (fun m => g (C.X b m)) (m,l) -
      C.smooth D g (C.drift D (C.X b m) (C.U b m l))| ≤
        K*M*s b*size (C.X b m) (C.U b m l) := by
  let y := C.drift D (C.X b m) (C.U b m l)
  have hy := C.drift_mem hD (h.X_mem hf.1) (C.U b m l)
  have hc := hg.cont
  have hi : Integrable (fun z => g (T y+z)) ((xiLaw C D b m l).map T) := by
    rw [integrable_map_measure (by fun_prop) T.continuous.measurable.aemeasurable]
    exact atoms.integrable _ _ _
  have hj : Integrable (fun z => g (T y+z)) ((C.noise D).map T) :=
    hg.comp_int (measurable_const.add measurable_id)
      ((integrable_const _).add IsGaussian.integrable_id).norm
  rw [Trial.next_test C hD hf,Cut.smooth,hg.project ht hy (Trial.xi_centered h hD hf).2.1,
    hg.project ht hy (h.centered hD).2.1]
  exact (hg.rms (H.error b m l hf) hi hj).trans_eq (by ring)

namespace Cut

def finiteRate (C : Cut d) (D : Arm d) (b : Budget) := b.t ^ C.kappa D

theorem ranked_rate (hr : C.Rank D) (b : Budget) : C.finiteRate D b = b.t := by
  simp [finiteRate,kappa,hr]

theorem unranked_rate (hr : ¬C.Rank D) (b : Budget) :
    C.finiteRate D b = Real.sqrt b.t := by
  norm_num [finiteRate,kappa,hr,ratio,natReal,Real.sqrt_eq_rpow]

theorem finiteRate_lower (C : Cut d) (D : Arm d) (b : Budget) : b.t ≤ C.finiteRate D b := by
  by_cases hr : C.Rank D
  · exact (ranked_rate hr _).ge
  · rw [unranked_rate hr]
    exact Real.le_sqrt_of_sq_le (by nlinarith [b.t_pos,b.t_le_one])

theorem finiteRate_pos (C : Cut d) (D : Arm d) (b : Budget) : 0 < C.finiteRate D b :=
  b.t_pos.trans_le (C.finiteRate_lower D b)

theorem finiteRate_mul (C : Cut d) (D : Arm d) (b : Budget) :
    b.t*C.finiteRate D b = b.t ^ ((1:ℝ)+C.kappa D) := by
  rw [Real.rpow_add b.t_pos,Real.rpow_one,finiteRate]

theorem Singular.finite_lip (h : C.Singular D) (hS : D.Standard) :
    ∃ M : ℝ, 0 < M ∧ ∀ b m l, Feasible b m l → ∀ g : V d → ℝ, ∀ K,
      ValueLip g K → C.Factors D g →
      |countNext D b (fun m => g (C.X b m)) (m,l) -
        C.smooth D g (C.drift D (C.X b m) (C.U b m l))| ≤
          K*M*C.finiteRate D b*size (C.X b m) (C.U b m l) := by
  by_cases hr : C.Rank D
  · obtain ⟨M,H⟩ := h.projected_rate hS hr
    refine ⟨M,H.pos,?_⟩
    intro b m l hf g K hg ht
    rw [ranked_rate hr]
    exact H.lip_compare h hS.1 hg ht hf
  · obtain ⟨M,H⟩ := h.plain_rate hS
    refine ⟨M,H.pos,?_⟩
    intro b m l hf g K hg _
    rw [unranked_rate hr]
    exact H.lip_compare h hS.1 hg (fun _ _ => rfl) hf

end Cut
end Whittle
