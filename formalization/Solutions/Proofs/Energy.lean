/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StableNorm

/-! # Uniform lower bounds from a perturbed bias and the one-step drift -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Cut
variable {d : ℕ} {D : Arm d} {C : Cut d} {x u : V d} {g : V d → ℝ}
    {a b B ν β θ K J M ε : ℝ}

def energy (C : Cut d) (D : Arm d) (g : V d → ℝ) (a : ℝ) (x : V d) :=
  g x + a * stableNorm C D x

structure Penalty (C : Cut d) (D : Arm d) (ν a b B : ℝ) : Prop where
  stable : C.Stable D B
  pos : 0 < a
  cost : 0 < b
  pays : ∀ i, a*B+b ≤ C.cost D ν i

theorem Strict.penalty (hs : C.Strict D ν) (hS : D.Standard) (hε : 0 < ε) :
    ∃ a b B, C.Penalty D ν a b B ∧ a*B ≤ ε := by
  obtain ⟨B,H⟩ := C.stable hS
  have hB := zero_lt_one.trans_le H.one
  obtain ⟨c,hc,he⟩ := hs.minimum
  let a := min ε (c/2) / B
  have ha : 0 < a := by unfold a; positivity
  have hb : a*B = min ε (c/2) := div_mul_cancel₀ _ hB.ne'
  refine ⟨a,c/2,B,⟨H,ha,by positivity,?_⟩,hb.trans_le (min_le_left _ _)⟩
  intro i
  linarith only [hb,he i,min_le_right ε (c/2)]

namespace Penalty
variable (P : C.Penalty D ν a b B) (hS : D.Standard)
include P

theorem energy_upper (H : C.Normalized D ν β θ K J g) (hx : x ∈ tangent d) :
    C.energy D g a x ≤ (K+a*B)*‖x‖ := by
  rw [energy,add_mul,mul_assoc a]
  exact add_le_add ((le_abs_self _).trans (H.absolute _))
    (mul_le_mul_of_nonneg_left (P.stable.bound _ hx) P.pos.le)

theorem energy_lip (H : C.Normalized D ν β θ K J g) (hx : x ∈ tangent d)
    {y : V d} (hy : y ∈ tangent d) :
    |C.energy D g a x - C.energy D g a y| ≤ (K+a*B)*‖x-y‖ := by
  rw [energy,energy,add_sub_add_comm,← mul_sub,add_mul,mul_assoc a]
  refine (abs_add_le _ _).trans (add_le_add (H.lip.bound _ _) ?_)
  rw [abs_mul,abs_of_pos P.pos]
  exact mul_le_mul_of_nonneg_left (P.stable.lip _ hx _ hy) P.pos.le

include hS

theorem dissipate (H : C.Normalized D ν β θ K J g) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ tangent d) (hu : u ∈ C.actions β x) :
    θ*C.energy D g a (C.drift D x u) + a*‖x‖ + b*l1 u ≤
      C.bell D ν θ g x u + a*stableNorm C D x + K*C.firstNoise D := by
  let y := C.drift D x u
  have ht := H.lip.smooth_error C D y
  have hg : θ*g y ≤ θ*C.smooth D g y + K*C.firstNoise D := by
    have hm := mul_nonneg H.lip.pos (C.firstNoise_nonneg D)
    have he : g y - C.smooth D g y ≤ K*C.firstNoise D := by
      rw [abs_sub_comm] at ht
      exact (le_abs_self _).trans ht
    have hl := mul_le_mul_of_nonneg_left he hθ.1
    linarith only [hl,mul_le_of_le_one_left hm hθ.2]
  have hc := cost_lower hu P.pays
  have hz := mul_nonneg P.pos.le
    ((norm_nonneg _).trans (C.stable_ge hS (C.drift_mem hS.1 hx u)))
  rw [energy,bell]
  unfold y at hg
  linarith only [hg,hc,mul_le_of_le_one_left hz hθ.2,
    mul_le_mul_of_nonneg_left (P.stable.step _ hx u) P.pos.le]

theorem bottom (H : C.Normalized D ν β θ K J g) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (hj : J ≤ M)
    (hb : BddBelow (C.energy D g a '' (tangent d : Set (V d)))) (hx : x ∈ tangent d) :
    -(K*((M+K*C.firstNoise D+1)/a)) ≤ C.energy D g a x := by
  let A := C.energy D g a '' (tangent d : Set (V d))
  let m := sInf A
  let r := (M+K*C.firstNoise D+1)/a
  have hm (y) (hy : y ∈ tangent d) : m ≤ C.energy D g a y :=
    csInf_le hb (Set.mem_image_of_mem _ hy)
  have hn : m ≤ 0 := by simpa [energy,H.zero] using hm 0 (tangent d).zero_mem
  have he : min (m+1) (-(K*r)) ≤ m := by
    apply le_csInf (show A.Nonempty from ⟨_,0,(tangent d).zero_mem,rfl⟩)
    rintro _ ⟨y,hy,rfl⟩
    rcases le_total ‖y‖ r with h|h
    · refine (min_le_right _ _).trans ?_
      have ha := mul_nonneg P.pos.le ((norm_nonneg _).trans (C.stable_ge hS hy))
      rw [energy]
      linarith only [(abs_le.mp (H.absolute y)).1,ha,mul_le_mul_of_nonneg_left h H.lip.pos]
    · refine (min_le_left _ _).trans ?_
      have hy' : M+K*C.firstNoise D+1 ≤ ‖y‖*a := (div_le_iff₀ P.pos).mp h
      obtain ⟨v,hv,hv'⟩ := H.equation.attained hy
      have ht := P.dissipate hS H hθ hy hv
      rw [hv'] at ht
      have hp := mul_le_mul_of_nonneg_left (hm _ (C.drift_mem hS.1 hy v)) hθ.1
      have hq := mul_le_mul_of_nonpos_right hθ.2 hn
      have hv0 := mul_nonneg P.cost.le (show 0 ≤ l1 v from taxicab_nonneg v)
      rw [energy]
      linarith only [ht,hp,hq,hv0,hj,hy']
  rcases min_le_iff.mp he with h|h
  · linarith
  · exact h.trans (hm _ hx)

end Penalty
end Cut
end Whittle
