/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SplitCost

/-! # Categorical normal coupling by induction on the support -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Finset
namespace Fourier
variable {d : ℕ} {p : V d}

theorem Represent.point (i : State d) : Represent (e i) := by
  let F := fun _ : ℝ => (0 : V d)
  refine ⟨ℝ,inferInstance,Quantile.normal,inferInstance,fun _ => F,F,0,
    fun _ => measurable_const,measurable_const,?_,?_,?_⟩
  · intro n
    have := category_prob (e_simplex i) n
    apply test_eq (F := F) measurable_const
    intro t
    rw [category_cf (e_simplex i)]
    have he : single (e i) t = 1 := by
      rw [single,sum_eq_single_of_mem i (mem_univ i)]
      · simp [e_apply]
      · intro j _ hj; simp [e_apply,hj.symm]
    simp [F,he]
  · apply test_eq (F := F) measurable_const
    intro t
    rw [gaussian_cf (e_simplex i).cat_psd,quad_cat,dot_e]
    simp [F,e_apply,ite_mul]
  · intro n; simp [F,SqBound]

def supp (p : V d) := univ.filter fun i => 0 < p i

theorem decompose (hp : simplex p) :
    (∃ i, p = e i) ∨ ∃ (i : State d) (a : unitInterval) (q : V d),
      0 < (a : ℝ) ∧ (a : ℝ) < 1 ∧ simplex q ∧ (supp q).card < (supp p).card ∧
      p = (a : ℝ) • e i + (1-(a : ℝ)) • q := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < p i := by
    by_contra! he
    have ht : mass p ≤ 0 := sum_nonpos (fun j _ => he j)
    rw [hp.2] at ht
    exact one_pos.not_ge ht
  have hu : ∀ j, 0 ≤ (p - p i • e i) j := by
    intro j
    by_cases hj : i = j
    · subst j; simp [e_apply]
    · simpa [e_apply,hj] using hp.1 j
  rcases (hp.coord_le i).eq_or_lt with he|he
  · left
    refine ⟨i,sub_eq_zero.mp ?_⟩
    rw [he,one_smul] at hu
    have hz : ∑ j, (p - e i) j = 0 :=
      (mem_tangent _).mp (hp.tangent_sub (e_simplex _))
    ext j
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => hu j)).mp hz j (mem_univ j)
  right
  let q := (1-p i)⁻¹ • (p - p i • e i)
  have ha := sub_pos.mpr he
  refine ⟨i,⟨p i,(hp.1 i),(hp.coord_le i)⟩,q,hi,he,⟨?_,?_⟩,?_,?_⟩
  · intro j
    exact mul_nonneg (inv_nonneg.mpr ha.le) (hu j)
  · rw [show q = _ from rfl,mass_smul,mass_sub,mass_smul,hp.2,(e_simplex i).2,
      mul_one,inv_mul_cancel₀ ha.ne']
  · apply card_lt_card
    constructor
    · intro j hj
      have hv : 0 < q j := (mem_filter.mp hj).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,lt_of_not_ge fun ht => ?_⟩
      have hj' := (hp.1 j).antisymm ht
      by_cases h : i = j
      · subst j; exact hi.ne hj'
      · simp [q,e_apply,h,hj'.symm] at hv
    · intro h
      have hv : 0 < q i := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,hi⟩))).2
      simp [q,e_apply] at hv
  · change p = p i • e i + (1-p i) • q
    unfold q
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul,add_sub_cancel]

theorem represent (hp : simplex p) : Represent p := by
  induction hn : (supp p).card using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    rcases decompose hp with ⟨i,rfl⟩|⟨i,a,q,ha,hb,hq,hl,he⟩
    · exact Represent.point _
    · exact Represent.mix hq hp ha hb he (ih _ (hl.trans_eq hn) hq rfl)

end Fourier

theorem Proofs.categorical : CategoricalGoal := by
  intro d p hp
  obtain ⟨Ω,m,μ,hμ,F,G,M,h⟩ := Fourier.represent hp
  have hm := (h.error 0).nonneg
  refine ⟨Real.sqrt (M+1),by positivity,?_⟩
  intro n
  have he := SqBound.rms (h.count n) (g := fun ω => Real.sqrt n • G ω)
    (by have := h.normal; fun_prop) (h.error n) (Real.sqrt_nonneg (M+1))
    (by rw [Real.sq_sqrt (by positivity)]; linarith)
  rw [h.finite,Fourier.gauss_scale hp.cat_psd h.normal h.gaussian (Nat.cast_nonneg n)] at he
  exact he

end Whittle
