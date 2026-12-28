/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ProjectedTests

/-! # Weighted difference bound and Poisson identity of Lemma 4.4 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β M r R : ℝ}

set_option maxHeartbeats 550000 in
theorem Decays.diff (hd : C.Decays D ν R M r) (h : C.Singular D) (hS : D.Standard)
    (hu : D.Uniform C.q C.p) (hr : C.Rank D) (hR : 0 < R) :
    ∃ L, 0 ≤ L ∧ ∀ β : ℝ, |β| ≤ R → ∀ x ∈ tangent d, ∀ y ∈ tangent d,
      |C.hW D ν β x - C.hW D ν β y| ≤ L * (1 + ‖x‖ + ‖y‖) * ‖x-y‖ := by
  let G := M*(1-r)⁻¹
  have hG : 0 ≤ G := mul_nonneg hd.1.le (inv_nonneg.mpr (sub_nonneg.mpr hd.2.2.1.le))
  obtain ⟨A,B,hA,hB,ht⟩ := hr.local_smooth h hS.1 hG hR.le
  obtain ⟨K,hk⟩ := C.wCost_lip D ν
  have hK := hk.pos
  let L := max (K+B) (2*G*A)
  have hL : 0 ≤ L := le_trans (by positivity) (le_max_left _ _)
  refine ⟨L,hL,?_⟩
  intro β hb x hx y hy
  by_cases hxy : A*‖x-y‖ ≤ 1
  · have hc : Continuous (fun x => C.hW D ν β (C.proj D x)) := by
      simpa only [Function.comp_def] using (h.hW_cont hS hu hr ν).comp (show Continuous (fun x : V d => (β,x)) by fun_prop)
    have he := ht _ (h.hW_proj hS.1 ν β) hc (fun _ ha => hd.growth hb ha) β hb x hx y hy hxy
    have hw : C.hW D ν β x - C.hW D ν β y =
        (C.wCost D ν β x - C.wCost D ν β y) +
          (C.Q D β (C.hW D ν β) x - C.Q D β (C.hW D ν β) y) := by
      linarith only [hd.equation h hS.1 hb hx,hd.equation h hS.1 hb hy]
    rw [hw]
    refine (abs_add_le _ _).trans ((add_le_add (hk.fixed β x y) he).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    nlinarith [norm_nonneg x,norm_nonneg y]
  · refine (abs_sub _ _).trans ((add_le_add (hd.growth hb hx) (hd.growth hb hy)).trans ?_)
    change G*(1+‖x‖)+G*(1+‖y‖) ≤ _
    have hv : G*(1+‖x‖)+G*(1+‖y‖) ≤ 2*G*(1+‖x‖+‖y‖) := by
      nlinarith [norm_nonneg x,norm_nonneg y]
    refine hv.trans ((le_mul_of_one_le_right (by positivity) (le_of_not_ge hxy)).trans ?_)
    rw [show 2*G*(1+‖x‖+‖y‖)*(A*‖x-y‖) = 2*G*A*(1+‖x‖+‖y‖)*‖x-y‖ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (norm_nonneg _)

end Cut

theorem Proofs.poisson : Lemma_4_4 := by
  intro d D C hS h hu hr ν _
  refine ⟨h.hW_cont hS hu hr ν,?_,?_⟩
  · intro β x hx
    obtain ⟨M,r,hd⟩ := h.series_decay hS hu hr (show 0 < |β|+1 by positivity) ν
    have hb := le_add_of_nonneg_right (a := |β|) zero_le_one
    exact ⟨hd.series hb hx,h.hW_proj hS.1 ν β x hx,
      (hd.int_series h hS.1 hb (C.f_mem hS.1 β hx)).1,hd.equation h hS.1 hb hx⟩
  · intro R hR
    obtain ⟨M,r,hd⟩ := h.series_decay hS hu hr hR ν
    obtain ⟨L,_,hl⟩ := hd.diff h hS hu hr hR
    let K := max (max M (M*(1-r)⁻¹)) L
    have hM : M ≤ K := (le_max_left _ _).trans (le_max_left _ _)
    refine ⟨K,r,hd.1.trans_le hM,hd.2.1,hd.2.2.1,?_⟩
    intro β hb x hx
    have hp := hd.2.1
    refine ⟨fun n => (hd.2.2.2 β hb x hx n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (by positivity)) (by positivity)),
      (hd.growth hb hx).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)),?_⟩
    intro y hy
    exact (hl β hb x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg _))

end Whittle
