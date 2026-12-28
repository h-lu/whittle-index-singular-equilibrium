/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PriorityError
public import Solutions.Proofs.MomentLimit

/-! # Uniform stationary bounds for the one-step and reward discrepancies -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {T : V d →L[ℝ] V d}
    {M R K : ℝ} {s : Budget → ℝ}

theorem quartic_major (u : ℝ) (hu : 0 ≤ u) : (1+u)^4 ≤ 16*(1+(u^2)^2) := by
  rcases le_total u 1 with h|h
  · linarith [pow_le_pow_left₀ (by positivity) (add_le_add_right h (1 : ℝ)) 4,
      sq_nonneg (u^2)]
  · linarith [pow_le_pow_left₀ (by positivity) (add_le_add_left h u) 4]

theorem Cut.Singular.fourth (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ b, window C.q R b → ∀ π, D.StationaryW b π →
      (∫ m, (1+‖C.X b m‖)^4 ∂π.toMeasure) ≤ L := by
  obtain ⟨c,J,hc,hJ,ht⟩ := h.window_tail hS hu hR
  refine ⟨16*(1+Real.exp ((2:ℝ)^2/c)*J),by positivity,?_⟩
  intro b hw π H
  have he := ((ht b hw π H).1.rpow_sq hc (show (0:ℝ) < 2 by norm_num)).2
  rw [(H.scaled_int _ (by fun_prop)).2] at he
  simp only [Real.rpow_two] at he
  let f := fun m => (‖C.X b m‖^2)^2
  refine (integral_mono (H.onSet.integrable _)
    (H.onSet.integrable (fun m => 16*(1+f m))) (fun _ => quartic_major _ (norm_nonneg _))).trans ?_
  rw [integral_const_mul,integral_add (integrable_const _) (H.onSet.integrable f),
    integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right he _) (by norm_num)

theorem Arm.StationaryW.test_error {π : CountLaw d} {b : Budget} (H : D.StationaryW b π)
    {f g v : Counts d → ℝ} (he : ∀ m, ValidCounts b m → |f m - g m| ≤ K*v m)
    (hv : (∫ m, v m ∂π.toMeasure) ≤ M) (hk : 0 ≤ K) :
    |(∫ m, f m ∂π.toMeasure) - ∫ m, g m ∂π.toMeasure| ≤ K*M := by
  rw [← integral_sub (H.onSet.integrable f) (H.onSet.integrable g),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (H.onSet.integrable _) ((H.onSet.integrable v).const_mul K) ?_).trans ?_)
  · filter_upwards [H.onSet.ae] with m hm
    exact (Real.norm_eq_abs _).trans_le (he m (mem_countSet.mp hm))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hv hk

theorem NoiseRate.mean (H : NoiseRate C D T s M) (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hR : 0 < R) (hK : 0 ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b, window C.q R b → ∀ π, D.StationaryW b π →
      ∀ g, WeightedTest g K →
        |(∫ m, g (T (C.X b m)) ∂π.toMeasure) -
          ∫ m, C.Q D (b.beta C.q) (fun x => g (T x)) (C.X b m) ∂π.toMeasure| ≤ L*s b := by
  obtain ⟨P,hP,hp⟩ := H.priority h hS hR hK
  obtain ⟨L,hL,hl⟩ := h.fourth hS hu hR
  refine ⟨P*L,by positivity,?_⟩
  intro b hw π hi g hg
  have ht := b.t_pos.trans_le (H.lower b)
  have he := hi.test_error (fun m hm => hp b hw m hm g hg) (hl b hw π hi) (mul_nonneg hP ht.le)
  rw [mul_right_comm P]
  exact (hi.iterate 1 _).symm ▸ he

end Whittle
