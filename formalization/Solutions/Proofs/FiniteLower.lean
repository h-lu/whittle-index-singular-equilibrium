/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OccupationDrift

/-! # Uniform lower bounds for the finite hard control at strict prices -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Concentration
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}
    {ρ : PMF (Pair d)} {ν β K R M P B : ℝ}

namespace Cut
def Kept (C : Cut d) (D : Arm d) (ν : ℝ) (b : Budget) (m l : Counts d) (M : ℝ) : Prop :=
  let x := C.X b m
  let u := C.U b m l
  let y := C.drift D x u
  let g := C.v D ν (b.beta C.q)
  let kept := ∫ z, g (y+z) ∂partLaw C D b m l false
  C.smooth D g y - M*b.t*size x u ≤ kept ∧ kept ≤ ∫ z, g (y+z) ∂xiLaw C D b m l

theorem Candidate.keep (H : C.Candidate D ν (b.beta C.q) K (C.JOpt D ν (b.beta C.q))
    (C.v D ν (b.beta C.q))) (h : C.Singular D) (hD : D.Stochastic) (hf : Feasible b m l)
    (hr : RMS (partLaw C D b m l false) (C.noise D) (P*b.t*size (C.X b m) (C.U b m l)))
    (hm : K*P ≤ M) : C.Kept D ν b m l M := by
  let x := C.X b m
  let u := C.U b m l
  let y := C.drift D x u
  have hg := H.normal.lip
  refine ⟨?_,Trial.keep h hD hf hg.cont H.normal.convex (C.drift_mem hD (h.X_mem hf.1) _)⟩
  have hb := hg.rms hr (atoms.integrable _ _ _) (hg.shift C D y)
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm b.t_pos.le)
    (size_pos x u).le
  change C.smooth D _ y - M*b.t*size x u ≤ _
  unfold smooth
  dsimp only [y,x,u] at *
  linarith only [he,(abs_le.mp hb).1]

theorem Candidate.finite (H : C.Candidate D ν (b.beta C.q) K (C.JOpt D ν (b.beta C.q))
    (C.v D ν (b.beta C.q))) (h : C.Singular D) (hD : D.Stochastic)
    (hρ : D.StationaryOccupation b ρ) (hk : ∀ m l, Feasible b m l → C.Kept D ν b m l M) :
    C.JOpt D ν (b.beta C.q) ≤
      (∫ z, dot (C.cost D ν) (C.U b z.1 z.2) ∂ρ.toMeasure) +
        M*b.t*∫ z, size (C.X b z.1) (C.U b z.1 z.2) ∂ρ.toMeasure := by
  let g := C.v D ν (b.beta C.q)
  have he : (∫ _ : Pair d, C.JOpt D ν (b.beta C.q) ∂ρ.toMeasure) ≤
      ∫ z, dot (C.cost D ν) (C.U b z.1 z.2) + M*b.t*size (C.X b z.1) (C.U b z.1 z.2)
        ∂ρ.toMeasure := by
    apply hρ.compare_drift (fun m => g (C.X b m)) (-1)
    intro m l hf
    have ht := (H.normal.equation _ (h.X_mem hf.1)).2 (Set.mem_image_of_mem _ (h.U_mem hf))
    rw [bell,one_mul] at ht
    have hl := (hk m l hf).1.trans (hk m l hf).2
    dsimp only [g]
    rw [Trial.next_test C hD hf]
    linarith only [ht,hl]
  rwa [integral_const,probReal_univ,one_smul,integral_add (hρ.onSet.integrable _)
    (hρ.onSet.integrable _),integral_const_mul] at he

end Cut

theorem Proofs.finiteLower : FiniteLowerGoal := by
  intro d D C ν hS h hs R hR
  obtain ⟨T⟩ := h.trackingData hS ν
  obtain ⟨B,H⟩ := C.stable hS
  obtain ⟨P,hP,hp⟩ := Trial.retained h hS
  obtain ⟨a,ha,he⟩ := hs.coercive
  have hh := meanBound_pos hS.1.1
  have hc := T.topCost_pos hR.le
  have hk := T.k_nonneg
  have hB := (zero_lt_one.trans_le H.one)
  let E := T.K*P
  let A := 1+B*meanBound d + (1+B)*(T.topCost R/a)
  let M := B*(1+meanBound d)+E+E*A
  have hE : 0 ≤ E := mul_nonneg hk hP.le
  have hA : 0 ≤ A := by unfold A; positivity
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M,hm,?_⟩
  intro b hb β
  have G := T.optimal h hS hs (b.beta C.q)
  have ht := b.t_pos
  refine ⟨?_,fun m l hf => G.keep h hS.1 hf (hp _ _ _ hf)
    (show E ≤ M from by unfold M; nlinarith [mul_nonneg hE hA])⟩
  intro ρ hρ
  let U := ∫ z, l1 (C.U b z.1 z.2) ∂ρ.toMeasure
  have hu : 0 ≤ U := integral_nonneg fun z => (norm_nonneg _).trans (norm_le_l1 _)
  refine ⟨(H.occupation h hS.1 hρ).trans ?_,?_⟩
  · have hl : B*(1+meanBound d) ≤ M := by unfold M; linarith [mul_nonneg hE hA]
    change B*(meanBound d+U) ≤ M*(1+U)
    nlinarith [mul_nonneg (mul_pos hB hh).le hu,mul_le_mul_of_nonneg_right hl hu]
  · let V := ∫ z, dot (C.cost D ν) (C.U b z.1 z.2) ∂ρ.toMeasure
    change C.JOpt D ν (b.beta C.q) - M*b.t ≤ V
    by_cases hj : C.JOpt D ν (b.beta C.q) ≤ V
    · exact (sub_le_self _ (mul_pos hm ht).le).trans hj
    have hl : a*U ≤ V := by
      unfold U V
      rw [← integral_const_mul]
      exact integral_mono_ae (hρ.onSet.integrable _) (hρ.onSet.integrable _)
        (hρ.feasible.mono fun _ hf => (he _ _ _ (h.U_mem hf)).2)
    have hu' : U ≤ T.topCost R/a := (le_div_iff₀ ha).mpr (by
      rw [mul_comm]
      exact hl.trans ((lt_of_not_ge hj).le.trans (T.opt_bound h hS hs hb).2))
    have hs' : (∫ z, size (C.X b z.1) (C.U b z.1 z.2) ∂ρ.toMeasure) ≤ A :=
      (H.size_occupation h hS.1 hρ).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hu' (by positivity)) _)
    have hf := G.finite h hS.1 hρ (M := E) (fun _ _ hf => G.keep h hS.1 hf (hp _ _ _ hf) le_rfl)
    have hm' : E*A ≤ M := by unfold M; nlinarith
    apply sub_le_iff_le_add.mpr
    exact hf.trans (add_le_add_right ((mul_le_mul_of_nonneg_left hs' (mul_nonneg hE ht.le)).trans
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hm' ht.le)) _)

end Whittle
