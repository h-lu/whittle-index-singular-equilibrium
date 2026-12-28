/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Energy

/-! # Uniform bias and action bounds for all discounted minimizers -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {x u : V d} {g : V d → ℝ}
    {a b B ν β θ K J M U R ε : ℝ}

theorem Penalty.action_bound (P : C.Penalty D ν a b B) (hS : D.Standard)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hU : 0 ≤ U) :
    ∃ L : ℝ, 0 < L ∧ ∀ β θ J g, C.Normalized D ν β θ K J g → θ ∈ Set.Icc (0:ℝ) 1 →
      J ≤ M → (∀ y ∈ tangent d, -U ≤ C.energy D g a y) →
      ∀ x ∈ tangent d, ∀ u ∈ C.actions β x, ∀ e : ℝ, 0 ≤ e →
        C.bell D ν θ g x u ≤ J+g x+e → l1 u ≤ L*(1+‖x‖+e) := by
  let L := (M + K*C.firstNoise D + U + (K+a*B) + 1)/b
  have hB := zero_lt_one.trans_le P.stable.one
  have ha := P.pos
  have hb := P.cost
  have hn := C.firstNoise_nonneg D
  refine ⟨L,by unfold L; positivity,?_⟩
  intro β θ J g H hθ hj hu x hx u hm e he hle
  have hd := P.dissipate hS H hθ hx hm
  have ht := mul_le_mul_of_nonneg_left (hu _ (C.drift_mem hS.1 hx u)) hθ.1
  have hv := mul_le_of_le_one_left hU hθ.2
  have hq := P.energy_upper H hx
  rw [energy] at hq
  have hs : b*l1 u ≤ M+K*C.firstNoise D+U+(K+a*B)*‖x‖+e := by
    linarith only [hd,ht,hv,hq,hle,hj,mul_nonneg ha.le (norm_nonneg x)]
  unfold L
  rw [div_mul_eq_mul_div,le_div_iff₀ hb,mul_comm (l1 u)]
  refine hs.trans ?_
  have hp : 0 ≤ M+K*C.firstNoise D+U := by positivity
  have hk : 0 ≤ K+a*B := by positivity
  linarith only [hp,hk,he,norm_nonneg x,mul_nonneg hp (norm_nonneg x),mul_nonneg hp he,
    mul_nonneg hk he]

namespace TrackingData
variable (T : C.TrackingData D ν) (h : C.Singular D) (hS : D.Standard)
    (hs : C.Strict D ν) (hR : 0 < R)

def budget (T : C.TrackingData D ν) (R a : ℝ) :=
  T.K*((T.topCost R+T.K*C.firstNoise D+1)/a) + 1

theorem budget_pos (hR : 0 < R) (ha : 0 < a) : 0 < T.budget R a := by
  have hk := T.k_nonneg
  have hp := T.topCost_pos hR.le
  have hn := C.firstNoise_nonneg D
  unfold budget
  positivity

include h hS hs

theorem floor (P : C.Penalty D ν a b B) (hb : |β| ≤ R) (hθ : θ ∈ Set.Ioo (0:ℝ) 1)
    (hx : x ∈ tangent d) :
    -T.budget R a ≤ C.energy D (C.discountBias D ν β θ) a x := by
  have hl : BddBelow (C.energy D (C.discountBias D ν β θ) a '' (tangent d : Set (V d))) := by
    refine ⟨-C.infiniteCost D ν β θ 0,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    rw [energy,discountBias]
    linarith only [(T.infinite h hS hs hθ).nonneg β y,
      mul_nonneg P.pos.le ((norm_nonneg _).trans (C.stable_ge hS hy))]
  have hm := P.bottom hS (T.normalized h hS hs hθ β) (Set.Ioo_subset_Icc_self hθ)
    (T.rho_bound h hS hs hθ hb).2 hl hx
  unfold budget
  linarith

include T hR

theorem lower (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, |β| ≤ R → ∀ θ ∈ Set.Ioo (0:ℝ) 1, ∀ x ∈ tangent d,
      -M - ε*‖x‖ ≤ C.discountBias D ν β θ x := by
  obtain ⟨a,b,B,P,hb⟩ := hs.penalty hS hε
  refine ⟨T.budget R a,T.budget_pos hR P.pos,?_⟩
  intro β ht θ hθ x hx
  have he := T.floor h hS hs P ht hθ hx
  rw [energy] at he
  linarith only [he,mul_le_mul_of_nonneg_left (P.stable.bound _ hx) P.pos.le,
    mul_le_mul_of_nonneg_right hb (norm_nonneg x)]

theorem actions :
    ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, |β| ≤ R → ∀ θ ∈ Set.Ioo (0:ℝ) 1, ∀ x ∈ tangent d,
      ∀ u ∈ C.actions β x,
        C.bell D ν θ (C.discountBias D ν β θ) x u = discountedRho C D ν β θ + C.discountBias D ν β θ x →
        l1 u ≤ M * (1 + ‖x‖) := by
  obtain ⟨a,b,B,P,_⟩ := hs.penalty hS one_pos
  obtain ⟨L,hL,hl⟩ := P.action_bound hS T.k_nonneg (T.topCost_pos hR.le).le (T.budget_pos hR P.pos).le
  refine ⟨L,hL,?_⟩
  intro β hb θ hθ x hx u hu he
  have ht := hl _ _ _ _ (T.normalized h hS hs hθ β) (Set.Ioo_subset_Icc_self hθ)
    (T.rho_bound h hS hs hθ hb).2 (fun _ hy => T.floor h hS hs P hb hθ hy) x hx u hu 0
    le_rfl (by rw [he,add_zero])
  simpa only [add_zero] using ht

end TrackingData
end Cut

theorem Proofs.biasBounds : Lemma_5_2 := by
  intro d D C ν hS h hs R hR
  obtain ⟨T⟩ := h.trackingData hS ν
  constructor
  · intro ε hε
    obtain ⟨M,hM,hm⟩ := T.lower h hS hs hR hε
    exact ⟨M,hM,fun _ hb _ hθ _ hx =>
      (hm _ hb _ hθ _ hx).trans_eq (T.bias_relative h hS hs hθ _ hx)⟩
  · obtain ⟨M,hM,hm⟩ := T.actions h hS hs hR
    refine ⟨M,hM,?_⟩
    intro β hb θ hθ x hx u hu hmin
    have H := T.normalized h hS hs hθ β
    apply hm β hb θ hθ x hx u hu
    apply le_antisymm _ (H.equation.le hx hu)
    obtain ⟨w,hw,he⟩ := H.equation.attained hx
    have hc := Cut.bell_eq_on h hS.1 ν θ (T.bias_relative h hS hs hθ β) hx
    rw [← he,hc]
    exact hmin w hw

end Whittle
