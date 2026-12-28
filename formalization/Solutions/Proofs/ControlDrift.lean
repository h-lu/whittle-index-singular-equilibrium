/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LowerAverages

/-! # A common Lyapunov estimate carrying the full Bellman residual -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {g V : Whittle.V d → ℝ}
    {ν β K J r M a b B L U : ℝ}

structure StableControl (C : Cut d) (D : Arm d) (ν β J : ℝ) (g V : Whittle.V d → ℝ)
    (M r : ℝ) : Prop where
  pos : 0 < M
  rate : 0 < r
  lt : r < 1
  lower : ∀ x ∈ tangent d, (1+‖x‖)/M ≤ V x
  upper : ∀ x ∈ tangent d, V x ≤ M*(1+‖x‖)
  lip : ∀ x ∈ tangent d, ∀ y ∈ tangent d, |V x-V y| ≤ M*‖x-y‖
  step : ∀ x ∈ tangent d, ∀ u ∈ C.actions β x, ∀ e : ℝ, 0 ≤ e →
    C.bell D ν 1 g x u ≤ J+g x+e →
      V (C.drift D x u) ≤ r*V x + M + e ∧ l1 u ≤ M*(1+‖x‖+e)

theorem Penalty.drift (P : C.Penalty D ν a b B) (hS : D.Standard)
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hU : 0 < U) :
    ∃ M r : ℝ, 0 < M ∧ 0 < r ∧ r < 1 ∧ ∀ β J g, C.Normalized D ν β 1 K J g →
      J ≤ L → (∀ x ∈ tangent d, -U-a/2*‖x‖ ≤ g x) →
      C.StableControl D ν β J g (fun x => C.energy D g a x + (U+1)) M r := by
  have ha := P.pos
  have hB := zero_lt_one.trans_le P.stable.one
  have hn := C.firstNoise_nonneg D
  obtain ⟨A,hA,hh⟩ := P.action_bound hS hK hL hU.le
  let M := 1 + 2/a + (K+a*B) + (U+1) + A + (L+K*C.firstNoise D+a)
  have hM : 0 < M := by unfold M; positivity
  have h₁ : 2/a ≤ M := by
    unfold M
    linarith [show 0 ≤ K+a*B by positivity,show 0 ≤ K*C.firstNoise D by positivity]
  have hf : 0 ≤ 2/a := by positivity
  have hq : 0 ≤ a*B := by positivity
  have hk := mul_nonneg hK hn
  have h₀ : 1 ≤ M := by unfold M; linarith
  have h₂ : K+a*B ≤ M := by unfold M; linarith
  have h₃ : U+1 ≤ M := by unfold M; linarith
  have h₄ : A ≤ M := by unfold M; linarith
  have h₅ : L+K*C.firstNoise D+a ≤ M := by unfold M; linarith
  let t := a/(M+a)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hm : t*M ≤ a := by
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [sq_nonneg a]
  have hr := sub_pos.mpr ht'
  have hr' := sub_lt_self 1 ht
  refine ⟨M,1-t,hM,hr,hr',?_⟩
  intro β J g H hj hl
  have he (x) (hx : x ∈ tangent d) : -U+a/2*‖x‖ ≤ C.energy D g a x := by
    rw [energy]
    linarith only [hl x hx,mul_le_mul_of_nonneg_left (C.stable_ge hS hx) ha.le]
  have hu (x) (hx : x ∈ tangent d) : C.energy D g a x + (U+1) ≤ M*(1+‖x‖) := by
    linarith only [P.energy_upper H hx,h₃,mul_le_mul_of_nonneg_right h₂ (norm_nonneg x)]
  refine ⟨hM,hr,hr',?_,hu,?_,?_⟩
  · intro x hx
    have hv := (div_le_iff₀ ha).mp h₁
    have hb : 1+‖x‖ ≤ M*(1+a/2*‖x‖) := by
      linarith only [h₀,mul_le_mul_of_nonneg_right hv (norm_nonneg x)]
    rw [div_le_iff₀ hM,mul_comm]
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [he x hx]) hM.le)
  · intro x hx y hy
    rw [add_sub_add_right_eq_sub]
    exact (P.energy_lip H hx hy).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  · intro x hx u hw e hp hd
    constructor
    · have hb := P.dissipate hS H (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩) hx hw
      have ht₁ : t*(C.energy D g a x + (U+1)) ≤ a*(1+‖x‖) := by
        refine (mul_le_mul_of_nonneg_left (hu x hx) ht.le).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hm (by positivity)
      unfold energy at *
      linarith only [hb,hd,hj,h₅,ht₁,mul_nonneg P.cost.le (show 0 ≤ l1 u from taxicab_nonneg u)]
    · have hv (y) (hy : y ∈ tangent d) : -U ≤ C.energy D g a y :=
        (le_add_of_nonneg_right (by positivity)).trans (he _ hy)
      exact (hh _ _ _ _ H ⟨zero_le_one,le_rfl⟩ hj hv _ hx u hw e hp hd).trans
        (mul_le_mul_of_nonneg_right h₄ (by positivity))

theorem Candidate.stable (H : C.Candidate D ν β K J g) (hS : D.Standard)
    (hs : C.Strict D ν) : ∃ V M r, C.StableControl D ν β J g V M r := by
  obtain ⟨a,b,B,P,_⟩ := hs.penalty hS one_pos
  obtain ⟨U,hU,hu⟩ := H.lower (a/2) (half_pos P.pos)
  obtain ⟨M,r,_,_,_,he⟩ := P.drift hS H.normal.lip.pos (abs_nonneg J) hU
  exact ⟨_,M,r,he _ _ _ H.normal (le_abs_self J) hu⟩

end Cut
end Whittle
