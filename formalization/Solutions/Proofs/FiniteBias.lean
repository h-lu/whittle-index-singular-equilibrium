/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.DiscountFinite

/-! # The two Bellman comparisons for a finite multichain control problem -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
variable {X A : Type*} [Fintype X]

namespace FinChain
variable (Q : FinChain X)

/-- Removing the pole and the constant term from a rule's discounted value
leaves a uniformly bounded multiple of the distance to discount one. -/
theorem expansion {g h k r v : X → ℝ} (hg : Q.T g = g)
    (hr : r = g + (h - Q.T h)) (hk : h = k - Q.T k)
    {δ : ℝ} (hδ : 0 < δ) (h1 : δ < 1) (hv : v = r + (1 - δ) • Q.T v) :
    ‖(v - δ⁻¹ • g) - h‖ ≤ δ * (‖k‖ + ‖k‖) := by
  let w := v - δ⁻¹ • g - h + δ • Q.T k
  have hw : w = (1-δ) • Q.T w + δ^2 • Q.T (Q.T k) := by
    unfold w
    rw [map_add, map_sub, map_sub, map_smul, map_smul, hg]
    conv_lhs => rw [hv, hr]
    rw [hk, map_sub]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hw' : ‖w‖ ≤ δ * ‖k‖ := by
    have hle : ‖w‖ ≤ (1-δ) * ‖w‖ + δ^2 * ‖k‖ := by
      conv_lhs => rw [hw]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h1.le),
        Real.norm_of_nonneg (sq_nonneg δ)]
      exact add_le_add (mul_le_mul_of_nonneg_left (Q.norm_le _) (by linarith))
        (mul_le_mul_of_nonneg_left ((Q.norm_le _).trans (Q.norm_le _)) (sq_nonneg _))
    apply le_of_mul_le_mul_left _ hδ
    nlinarith
  rw [show v - δ⁻¹ • g - h = w - δ • Q.T k by simp [w], mul_add]
  refine (norm_sub_le _ _).trans (add_le_add hw' ?_)
  rw [norm_smul, Real.norm_of_nonneg hδ.le]
  exact mul_le_mul_of_nonneg_left (Q.norm_le _) hδ.le

end FinChain
namespace FinControl
variable (D : FinControl X A)

theorem offer_bound {δ : ℝ} (hδ : 0 < δ) {f : X → A} {v : X → ℝ}
    (hv : D.Discount δ f v) (g : X → ℝ) (i : X) (a : A) :
    δ * (D.offer (1-δ) (v - δ⁻¹ • g) i a - (v - δ⁻¹ • g) i - (D.kernel a).T g i)
    ≤ g i - (D.kernel a).T g i := by
  unfold offer
  rw [map_sub, map_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have he := mul_le_mul_of_nonneg_left (hv.2 i a) hδ.le
  field_simp
  linarith

theorem offer_limit {δ : ℕ → ℝ} {u : ℕ → X → ℝ} {h : X → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 h)) (i : X) (a : A) :
    Tendsto (fun n => D.offer (1-δ n) (u n) i a) atTop (𝓝 (D.offer 1 h i a)) := by
  have hh := tendsto_pi_nhds.mp
    (((D.kernel a).T.continuous_of_finiteDimensional).continuousAt.tendsto.comp hu) i
  simpa only [offer, Function.comp_apply, sub_zero] using
    (((hδ.const_sub 1).mul hh).const_add (D.reward i a))

/-- The second comparison is needed only in rows with no decrease of gain. -/
def Comparisons (f : X → A) (g h : X → ℝ) : Prop :=
  (D.chain f).T g = g ∧
  (∀ i, g i + h i = D.reward i (f i) + (D.chain f).T h i) ∧
  ∀ i a, (D.kernel a).T g i ≤ g i ∧
    ((D.kernel a).T g i = g i → D.reward i a + (D.kernel a).T h i ≤ g i + h i)

variable [Fintype A] [Nonempty A]

theorem comparisons : ∃ f g h, D.Comparisons f g h := by
  obtain ⟨f,δ,v,hδ,hv⟩ := D.common_rule
  obtain ⟨g,h,k,hg,hr,hk⟩ := (D.chain f).split_biased (fun i => D.reward i (f i))
  let u := fun n => v n - (δ n)⁻¹ • g
  have hu : Tendsto u atTop (𝓝 h) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht := hδ.mul_const (‖k‖ + ‖k‖)
    rw [zero_mul] at ht
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (D.chain f).expansion hg hr hk (hv n).1 (hv n).2.1 (hv n).2.2.1) ht
  refine ⟨f,g,h,hg,fun i => ?_,fun i a => ?_⟩
  · have he := congrFun hr i
    simp only [Pi.add_apply, Pi.sub_apply] at he
    linarith
  · have hl := ((D.offer_limit hδ hu i a).sub (tendsto_pi_nhds.mp hu i)).sub_const
      ((D.kernel a).T g i)
    have he := fun n => D.offer_bound (hv n).1 (hv n).2.2 g i a
    constructor
    · have ht := le_of_tendsto (hδ.mul hl) (Eventually.of_forall he)
      rw [zero_mul] at ht
      exact sub_nonneg.mp ht
    · intro heq
      have hh := le_of_tendsto hl (b := 0) (Eventually.of_forall fun n => by
        have hne := he n
        rw [← heq, sub_self] at hne
        exact nonpos_of_mul_nonpos_right hne (hv n).1)
      rw [offer, one_mul, heq] at hh
      linarith

/-- Absorb strict decreases in gain into a single bias correction,
so one inequality can be summed under history-dependent feedback. -/
theorem adjusted :
    ∃ f g h, (D.chain f).T g = g ∧
    (∀ i, g i + h i = D.reward i (f i) + (D.chain f).T h i) ∧
    ∀ i a, (D.kernel a).T g i ≤ g i ∧ D.reward i a + (D.kernel a).T h i ≤ g i + h i := by
  obtain ⟨f,g,h,hg,hh,ha⟩ := D.comparisons
  let c (ia : X × A) :=
    (D.reward ia.1 ia.2 + (D.kernel ia.2).T h ia.1 - (g ia.1 + h ia.1)) /
      (g ia.1 - (D.kernel ia.2).T g ia.1)
  let C := ∑ ia, |c ia|
  have hc (i a) : c (i,a) ≤ C :=
    (le_abs_self _).trans (single_le_sum (f := fun ia => |c ia|)
      (fun _ _ => abs_nonneg _) (mem_univ (i,a)))
  refine ⟨f,g,h + C • g,hg,fun i => ?_,fun i a => ⟨(ha i a).1,?_⟩⟩
  · simp only [map_add, map_smul, hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hh i]
  · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases (ha i a).1.eq_or_lt with h0|hlt
    · rw [h0]
      linarith [(ha i a).2 h0]
    · have hb := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hc i a)
      linarith

end FinControl
end Whittle
