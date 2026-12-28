/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.EqualBias

/-! # Endpoint price rigidity of all minimizing actions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β : ℝ} {x u w : V d}

namespace Cut

theorem invisible_psi (hS : D.Standard) (hx : x ∈ C.invisible D) :
    psi C D x = 0 := by
  have hn (n : ℕ) : (C.A D ^ n) x ∈ C.invisible D := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact invisible_A hS.1 ih
  exact invisible_H ((C.power_sum hS (invisible_mem hx)).hasSum.mem
    (C.invisible D).isClosed_of_finiteDimensional hn)

theorem Represents.project (hw : C.Represents D w) (hS : D.Standard) (hx : x ∈ tangent d) :
    dot w x = dot w (C.proj D x) := by
  rw [← sub_eq_zero,← dot_sub,← hw _ ((tangent d).sub_mem hx (C.proj_tangent D x))]
  exact invisible_psi hS (C.sub_proj D hx)

theorem Singular.same_endpoint (h : C.Singular D) (hS : D.Standard) (hv : ν ∈ C.prices D)
    (hx : x ∈ tangent d) (hu : u ∈ C.actions β x) (hw : w ∈ C.actions β x)
    (hm : C.proj D (C.drift D x u) = C.proj D (C.drift D x w))
    (he : dot (C.cost D ν) u = dot (C.cost D ν) w)
    {ξ : ℝ} (hξ : ξ ∈ C.prices D) :
    dot (C.cost D ξ) u = dot (C.cost D ξ) w := by
  obtain ⟨v,hv'⟩ := C.representation hS
  have hg : dot (gamma C D) u = dot (gamma C D) w := by
    have ht := congrArg (dot v) hm
    rw [← hv'.project hS (C.drift_mem hS.1 hx u),
      ← hv'.project hS (C.drift_mem hS.1 hx w),
      hv'.drift hS hx hu,hv'.drift hS hx hw] at ht
    exact add_left_cancel ht
  have hcost : C.cost D ξ - C.cost D ν = (ξ-ν) • gamma C D := by
    ext j
    exact h.cost_diff hS hv hξ j
  have hd (a : V d) := congrArg (dot a) hcost
  have h1 := hd u
  have h2 := hd w
  rw [dot_sub,dot_smul,dot_comm u,dot_comm u,dot_comm u] at h1
  rw [dot_sub,dot_smul,dot_comm w,dot_comm w,dot_comm w] at h2
  rw [hg,he] at h1
  linarith only [h1,h2]

theorem EndpointUnique.eq_single (ha : C.EndpointUnique D) (hS : D.Standard)
    {j : State d} (hj : j = C.j ∨ j = C.ell) (hs : C.s j ≠ 0)
    (hu : u ∈ C.actions β x) {t : ℝ} (hw : t • e j ∈ C.actions β x)
    (hz : dot (C.cost D (D.index j)) u = dot (C.cost D (D.index j)) (t • e j)) :
    u = t • e j := by
  rw [dot_smul,dot_e,(ha j hj j).mpr rfl,mul_zero] at hz
  have hn (i : State d) (_ : i ∈ univ) : 0 ≤ C.cost D (D.index j) i * u i :=
    mul_nonneg (Arm.slack_nonneg hS.1 hS.2.1 _ _ _) (hu.1 i)
  have he := (sum_eq_zero_iff_of_nonneg hn).mp hz
  have hv : u = u j • e j := by
    ext i
    rw [PiLp.smul_apply,smul_eq_mul,e_apply]
    by_cases hij : i = j
    · simp [hij]
    · have hi := (mul_eq_zero.mp (he i (mem_univ _))).resolve_left (mt (ha j hj i).mp hij)
      simp [hi,Ne.symm hij]
  have hb := hu.2.trans hw.2.symm
  rw [hv,dot_smul,dot_smul,dot_e] at hb
  exact hv.trans (congrArg (· • e j) (mul_right_cancel₀ hs hb))

end Cut

theorem Support.BranchData.endpoint_unique (H : BranchData C D ν .optimum)
    (hu : D.Uniform C.q C.p) (he : C.JW D ν β = C.JOpt D ν β) (ha : C.EndpointUnique D)
    (hx : x ∈ tangent d) : C.minimizers D ν β x = {C.w β x} := by
  obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
  have G := T.optimal H.2.1 H.1 H.2.2.2 β
  have hw := (H.priority_selects hu he).2 x hx
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨hw,?_⟩
  intro u h
  have h₁ := G.common H.2.1 H.1 H.2.2.2 H.2.2.1 hx h
  have h₂ := G.common H.2.1 H.1 H.2.2.2 H.2.2.1 hx hw
  have hb {ξ : ℝ} (hξ : ξ ∈ C.prices D) := H.2.1.same_endpoint H.1 (Cut.Strict.mem H.2.2.2) hx h.1 hw.1
    (h₁.2.trans h₂.2.symm) (h₁.1.trans h₂.1.symm) hξ
  have hm := hw.1
  rcases le_total (dot C.H x) β with hq | hq
  · have he' := hb (H.2.1.ell_price H.1)
    rw [Cut.w,max_eq_right (sub_nonpos.mpr hq),zero_smul,zero_add] at hm he' ⊢
    exact ha.eq_single H.1 (Or.inr rfl) (by rw [H.2.1.s_ell]; norm_num) h.1 hm he'
  have he' := hb (H.2.1.j_price H.1)
  rw [Cut.w,max_eq_right (sub_nonpos.mpr hq),zero_smul,add_zero] at hm he' ⊢
  exact ha.eq_single H.1 (Or.inl rfl) (by rw [C.s_j]; norm_num) h.1 hm he'

end Whittle
