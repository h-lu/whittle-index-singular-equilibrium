/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ProfileKernel

/-! # Uniform moment bounds for iterated projected rows -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν β K R : ℝ} {i : Branch}
    {g : V d → ℝ}

namespace Cut

theorem nextY_priority (C : Cut d) (hD : D.Stochastic) (ν β : ℝ)
    {x : V d} (hx : x ∈ tangent d) (z : V d) :
    C.nextY D ν β .priority (C.proj D x) z = C.proj D (C.f D β x+z) := by
  rw [nextY,priority_mean,← C.proj_f hD hx,map_add]

theorem Gauge.row_iterate {L P a : ℝ} {k : ℕ} (hg : C.Gauge D k L P a)
    (h : C.Singular D) (hD : D.Stochastic) (ν : ℝ) (hβ : |β| ≤ R)
    (hK : 0 ≤ K) (hb : ∀ y ∈ C.visible D, |g y| ≤ K*(1+‖y‖))
    (n : ℕ) (x : V d) (hx : x ∈ tangent d) :
    |(C.Ykernel D ν β .priority)^[n] g (C.proj D x)| ≤
      K * (1 + a^n * C.gauge D k x + (1-a^n)*(C.driftConstant D P R/(1-a))) := by
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,one_mul,sub_self,zero_mul,add_zero]
    exact (hb _ (C.proj_mem D _)).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((C.norm_proj D _).trans (hg.lower x))) hK)
  | succ n ih =>
    have hp := zero_le_one.trans hg.beta
    have ha := pow_nonneg hg.nonneg n
    let b := C.driftConstant D P R/(1-a)
    let G := fun z : V d =>
      K*(1 + a^n * (a*C.gauge D k x+P*(R+‖z‖)) + (1-a^n)*b)
    have hi : Integrable G (C.noise D) := (((integrable_const (1:ℝ)).add
      (((integrable_const _).add (((integrable_const R).add
        (C.noise_int D)).const_mul P)).const_mul (a^n))).add (integrable_const _)).const_mul K
    rw [Function.iterate_succ_apply',Ykernel,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
    · filter_upwards [(h.centered hD).2.1] with z hz
      rw [Real.norm_eq_abs,C.nextY_priority hD ν β hx]
      refine (ih _ ((tangent d).add_mem (C.f_mem hD β hx) hz)).trans ?_
      have ht := (hg.perturbed x hx β z).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (add_le_add hβ le_rfl) hp))
      unfold G b
      gcongr
    · have he : (1-a)*b = C.driftConstant D P R :=
        mul_div_cancel₀ _ (sub_pos.mpr hg.lt).ne'
      change _ = K * (1 + a^(n+1) * C.gauge D k x + (1-a^(n+1))*b)
      unfold G
      rw [integral_const_mul,integral_add _ (integrable_const _),integral_add (integrable_const _),
          integral_const_mul,integral_add (integrable_const _),integral_const_mul P,
          integral_add (integrable_const _) (C.noise_int D)]
      · simp only [integral_const,probReal_univ,one_smul]
        rw [← driftConstant,← he,pow_succ]
        ring
      · exact ((integrable_const _).add (C.noise_int D)).const_mul _
      · exact ((integrable_const _).add
          (((integrable_const _).add (C.noise_int D)).const_mul _)).const_mul _
      · exact (integrable_const _).add (((integrable_const _).add
          (((integrable_const _).add (C.noise_int D)).const_mul _)).const_mul _)

end Cut

theorem Support.BranchData.row_iterations (H : BranchData C D ν i) (hR : 0 < R) :
    ∃ A : ℝ, 0 < A ∧ ∀ β, |β| ≤ R → ∀ K, 0 ≤ K → ∀ g : V d → ℝ,
      (∀ y ∈ C.visible D, |g y| ≤ K*(1+‖y‖)^rowDegree i) →
      ∀ n, ∀ y ∈ C.visible D, |(C.Ykernel D ν β i)^[n] g y| ≤
        A*K*(1+‖y‖)^rowDegree i := by
  cases i with
  | optimum =>
    simp only [rowDegree,pow_zero,mul_one]
    refine ⟨1,one_pos,?_⟩
    intro β _ K _ f hf n y hy
    rw [one_mul]
    induction n generalizing y with
    | zero => exact hf y hy
    | succ n ih =>
      rw [Function.iterate_succ_apply',Cut.Ykernel]
      exact int_bound fun z => ih _ (C.nextY_mem D ν β .optimum y z)
  | priority =>
    obtain ⟨k,L,P,a,hg⟩ := H.2.1.gauge H.1 H.2.2.2.1
    let b := C.driftConstant D P R/(1-a)
    have hL := zero_le_one.trans hg.Lip
    have hb : 0 ≤ b := div_nonneg
      (C.driftConstant_nonneg D (zero_le_one.trans hg.beta) hR.le) (sub_nonneg.mpr hg.lt.le)
    simp only [rowDegree,pow_one]
    refine ⟨1+L+b,by positivity,?_⟩
    intro β hβ K hK f hf n y hy
    have hx := hg.row_iterate H.2.1 H.1.1 ν hβ hK hf n y (Cut.visible_mem hy)
    rw [Cut.proj_self hy] at hx
    refine hx.trans ?_
    rw [mul_comm _ K,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK
    have he := (mul_le_of_le_one_left ((norm_nonneg y).trans (hg.lower y))
      (pow_le_one₀ hg.nonneg hg.lt.le (n := n))).trans (hg.upper y)
    change 1 + a^n * _ + (1-a^n)*b ≤ _
    linarith only [he,hL,mul_nonneg (pow_nonneg hg.nonneg n) hb,norm_nonneg y,
      mul_nonneg hb (norm_nonneg y)]

end Whittle
