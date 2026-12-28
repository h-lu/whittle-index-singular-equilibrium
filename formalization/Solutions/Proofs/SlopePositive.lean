/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.MarginalPrices
public import Solutions.Proofs.LocalHalving

/-! # Nonpositive slopes produce noncontracting rays -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {i : State d} {x : V d}

theorem s_sq (C : Cut d) (i) : (C.s i)^2 = 1 := by
  rw [← sq_abs,C.s_abs,one_pow]

theorem slope_eq (C : Cut d) (D : Arm d) (i) : slope C D i =
    1 + C.s i * dot C.H (resolvent C D (C.change D i)) := by
  rw [Support.slope,gamma,vec_apply,mul_add,← sq,C.s_sq,psi]

theorem Singular.w_ray (h : C.Singular D) (hi : i = C.j ∨ i = C.ell)
    (hx : dot C.H x = -C.s i) {a : ℝ} (ha : 0 ≤ a) :
    C.w 0 (a • x) = a • e i := by
  rw [w,dot_smul,hx]
  rcases hi with rfl|rfl
  · simp [ha,s_j]
  · simp [ha,h.s_ell]

theorem Singular.no_ray (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (hi : i = C.j ∨ i = C.ell) (hx : x ∈ tangent d) (hd : dot C.H x = -C.s i)
    {a : ℝ} (ha : 1 ≤ a) (he : C.A D x + C.change D i = a • x) : False := by
  have hp : 0 < a := by linarith
  have hm (n : ℕ) : (C.f D 0)^[n] x = (a^n) • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,f,drift,h.w_ray hi hd (by positivity),
        map_smul,map_smul,B_e,← smul_add,he,smul_smul,pow_succ]
  have hn : x ≠ 0 := by
    intro h₀
    subst x
    simp [dot] at hd
    have h₁ := C.s_abs i
    simp [hd] at h₁
  obtain ⟨k,_,hk⟩ := h.half hS hu
  have hh := hk x hx
  rw [hm,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hp _)] at hh
  linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ ha (n := k)) (norm_nonneg x),norm_pos_iff.mpr hn]

theorem Singular.positive_side (h : C.Singular D) (hS : D.Standard) (hu : D.Uniform C.q C.p)
    (hi : i = C.j ∨ i = C.ell) : 0 < slope C D i := by
  by_contra! hneg
  let v := C.change D i
  have hv : v ∈ tangent d := C.change_mem hS.1 i
  let F := fun t : ℝ => 1 + C.s i * dot C.H (t • C.response D v t)
  have hc : ContinuousOn F (Set.Icc (0:ℝ) 1) :=
    continuousOn_const.add (continuousOn_const.mul ((dot_continuous C.H).comp_continuousOn
      (continuousOn_id.smul (C.response_continuous hS hv))))
  have h₀ : F 0 = 1 := by simp [F,dot]
  have h₁ : F 1 = slope C D i := by simp [F,v,slope_eq,C.response_one]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1) hc
    (show (0:ℝ) ∈ Set.Icc (F 1) (F 0) by rw [h₀,h₁]; exact ⟨hneg,zero_le_one⟩)
  have ht' : 0 < t := ht.1.lt_of_ne (fun e => by rw [← e,h₀] at he; norm_num at he)
  let y := C.response D v t
  have hh : dot C.H (t • y) = -C.s i := by
    change 1 + C.s i * dot C.H (t • y) = 0 at he
    have he' := congrArg (C.s i * ·) he
    rw [mul_add,mul_one,← mul_assoc,← sq,C.s_sq,one_mul,mul_zero] at he'
    linarith
  refine h.no_ray hS hu hi ((tangent d).smul_mem t (C.response_mem hS hv ht)) hh
    ((one_le_inv₀ ht').mpr ht.2) ?_
  rw [map_smul,inv_smul_smul₀ ht'.ne',add_comm]
  exact (C.response_eq hS hv ht).symm

end Cut

theorem Proofs.price : PriceGoal := by
  intro d D C hS h
  refine ⟨fun ν => Arm.rule_pair hS.1 hS.2.1 ν C.high,
    fun _ _ _ _ hv hw => Cut.extended_diff hS hv hw,
    fun _ hv => ⟨h.evaluates hS hv,h.j_cost hS hv,h.ell_cost hS hv⟩,?_,
    fun _ _ hx _ hu => C.gamma_drift hS hx hu⟩
  rintro (hu|⟨_,hs⟩)
  · exact ⟨h.positive_side hS hu (.inl rfl),h.positive_side hS hu (.inr rfl)⟩
  · exact h.positive_strict hS hs

end Whittle
