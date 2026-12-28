/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Chain

/-! # Invariant probabilities representing Cesàro limits from each initial law -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace FinChain
variable {X : Type*} [Fintype X] (Q : FinChain X)

/-- A real vector satisfying the stationarity equation on test functions. -/
def Balanced (p : X → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ r : X → ℝ, ∑ i, p i * Q.T r i = ∑ i, p i * r i

def mix (w r : X → ℝ) (n : ℕ) := ∑ i, w i * Q.avg r i n

theorem mix_limit {r g h : X → ℝ} (w : X → ℝ) (hg : Q.T g = g) (hr : r = g + (h - Q.T h)) :
    Tendsto (Q.mix w r) atTop (𝓝 (∑ i, w i * g i)) := by
  exact tendsto_finsetSum univ (fun i _ => (Q.avg_limit hg hr i).const_mul (w i))

theorem mix_limit_same (w r : X → ℝ) :
    ∃ a, Tendsto (Q.mix w r) atTop (𝓝 a) ∧ Tendsto (Q.mix w (Q.T r)) atTop (𝓝 a) := by
  obtain ⟨g,h,hg,hr⟩ := Q.split r
  exact ⟨_, Q.mix_limit w hg hr, Q.mix_limit (h := Q.T h) w hg (by rw [hr, map_add, map_sub, hg])⟩

theorem mix_nonneg {w r : X → ℝ} (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) (n : ℕ) :
    0 ≤ Q.mix w r n := by
  refine sum_nonneg fun i _ => mul_nonneg (hw i)
    (div_nonneg (sum_nonneg fun k _ => ?_) (by positivity))
  have hm := Q.pow_mono (f := 0) (g := r) hr k
  rw [map_zero] at hm
  exact hm i

theorem mix_expand [DecidableEq X] (w r : X → ℝ) (n : ℕ) :
    Q.mix w r n = ∑ j, Q.mix w (fun i => if i = j then 1 else 0) n * r j := by
  let f := fun j i : X => if i = j then (1:ℝ) else 0
  have he : r = ∑ j, r j • f j := by
    ext i
    simp [f, mul_ite]
  conv_lhs => rw [he]
  unfold mix avg
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_rhs =>
    simp only [sum_mul]
    rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [sum_div, mul_sum, sum_mul, f]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem occupation (w : X → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    ∃ p, Q.Balanced p ∧ ∀ r, Tendsto (Q.mix w r) atTop (𝓝 (∑ i, p i * r i)) := by
  classical
  let f := fun j i : X => if i = j then (1:ℝ) else 0
  choose p hp using fun j => (Q.mix_limit_same w (f j)).imp fun _ h => h.1
  have hl : ∀ r, Tendsto (Q.mix w r) atTop (𝓝 (∑ i, p i * r i)) := by
    intro r
    exact (tendsto_finsetSum univ fun i _ => (hp i).mul_const (r i)).congr'
      (Eventually.of_forall fun n => (Q.mix_expand w r n).symm)
  refine ⟨p, ⟨fun i => ?_, ?_, ?_⟩, hl⟩
  · exact ge_of_tendsto (hp i) (Eventually.of_forall (Q.mix_nonneg hw (fun j => by
      unfold f; split <;> norm_num)))
  · have hl' := hl (fun _ => 1)
    simp only [mul_one] at hl'
    apply tendsto_nhds_unique hl'
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have he (i : X) : Q.avg (fun _ => 1) i n = 1 := by
      unfold avg
      simp_rw [Q.pow_fixed (Q.const 1)]
      simp [hn.ne']
    simp_rw [mix, he, mul_one, ht]
  · intro r
    obtain ⟨_,hr,hr'⟩ := Q.mix_limit_same w r
    exact (tendsto_nhds_unique (hl _) hr').trans (tendsto_nhds_unique hr (hl _))

theorem stationary [Nonempty X] : ∃ p, Q.Balanced p := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨p,hp,_⟩ := Q.occupation (fun j => if j = x then 1 else 0)
    (fun j => by split <;> norm_num) (by simp)
  exact ⟨p,hp⟩

theorem Balanced.balance {Q : FinChain X} {p : X → ℝ} (hp : Q.Balanced p) (j : X) :
    ∑ i, p i * Q.P i j = p j := by
  classical
  simpa [FinChain.apply, mul_ite] using hp.2.2 (fun i => if i = j then 1 else 0)

theorem balanced_iff {p : X → ℝ} :
    Q.Balanced p ↔ (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ j, ∑ i, p i * Q.P i j = p j := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.balance⟩, ?_⟩
  rintro ⟨hp,ht,hb⟩
  refine ⟨hp,ht,fun r => ?_⟩
  simp only [apply, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, hb]

end FinChain
end Whittle
