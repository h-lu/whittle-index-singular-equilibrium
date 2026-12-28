/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.InnovationRate

/-! # A uniform polynomial bound for the priority one-step discrepancy -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {T : V d →L[ℝ] V d}
    {M R K : ℝ} {s : Budget → ℝ}

theorem NoiseRate.priority (H : NoiseRate C D T s M) (h : C.Singular D)
    (hS : D.Standard) (hR : 0 < R) {K : ℝ} (hK : 0 ≤ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b, window C.q R b → ∀ m, ValidCounts b m →
      ∀ g, WeightedTest g K →
      |D.nextW b (fun m => g (T (C.X b m))) m -
        C.Q D (b.beta C.q) (fun x => g (T x)) (C.X b m)| ≤
          L*s b*(1+‖C.X b m‖)^4 := by
  obtain ⟨U,hU,hu⟩ := h.action_growth hS hR
  obtain ⟨P,hP,hp⟩ := C.f_growth D hR
  obtain ⟨Y,hY,hy⟩ := linear_bound (C.B D)
  obtain ⟨J,hJ,hj⟩ := second_limit ((C.noise D).map T)
  let A := Y*U+M*U
  let B := P+J
  have hm := H.pos
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨K*(4*(1+4*B)*A + 4*A^2),by positivity,?_⟩
  intro b hw m hv g hg
  let x := C.X b m
  let u := C.U b m (wCounts b m)
  let β := b.beta C.q
  let t := 1 + ‖x‖
  have ht : 1 ≤ t := le_add_of_nonneg_right (norm_nonneg x)
  have ht' := zero_lt_one.trans_le ht
  have hs := b.t_pos.trans_le (H.lower b)
  have ha' : ‖C.drift D x u - C.f D β x‖ + M*s b*size x u ≤ A*s b*t^2 := by
    have hi : ‖C.drift D x u - C.f D β x‖ ≤ Y*(U*s b*t^2) := by
      rw [Cut.f,Cut.drift,Cut.drift,add_sub_add_left_eq_sub,← map_sub]
      refine (hy _).trans (mul_le_mul_of_nonneg_left ((hu b hw m hv).2.trans ?_) hY)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (H.lower b) hU.le) (sq_nonneg _)
    have hj' : size x u ≤ U*t^2 := (hu b hw m hv).1.trans
      (mul_le_mul_of_nonneg_left (by nlinarith) hU.le)
    exact (add_le_add hi (mul_le_mul_of_nonneg_left hj' (mul_pos hm hs).le)).trans_eq
      (by unfold A; ring)
  have hb' : ‖C.f D β x‖ + J ≤ B*t :=
    (add_le_add (hp β hw x) (le_mul_of_one_le_right hJ.le ht)).trans_eq (add_mul P J t).symm
  exact (H.compare hS.1 hv.wip_feasible hg hJ.le hj ha' hb').trans
    (quartic hs.le (H.upper b) ht ha hb hK)

end Whittle
