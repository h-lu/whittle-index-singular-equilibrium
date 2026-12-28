/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.StateTotals

/-! # Lower comparison for arbitrary expected averages, including infinite stage costs -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Finset
namespace Decision

/-- A terminal time can be chosen among the last k steps. Here k depends only on
the desired error, and the estimate is applied when the total is small. -/
theorem tail_comparison {F X : ℕ → ℝ} {W P Q K J b : ℝ} (hm : Monotone F)
    (hx : ∀ n, 0 ≤ X n) (hw : 0 ≤ W) (hp : 0 ≤ P) (hk : 0 ≤ K)
    (ht : ∀ n, (∑ m ∈ range n, X m) ≤ W+P*F n+Q*n)
    (hl : ∀ n : ℕ, n*J+b ≤ F n + K*X n)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, J-ε ≤ F n/n := by
  have he : 0 < ε/2 := by positivity
  obtain ⟨k,hk'⟩ := exists_nat_gt (max 0 (K*(W+P*|J|+Q)/(ε/2)))
  have hk₀ : 0 < k := by
    exact_mod_cast ((le_max_left _ _).trans_lt hk' : (0:ℝ) < k)
  have hk₁ := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hk')
  obtain ⟨N,hN⟩ := exists_nat_ge ((k*|J|+|b|)/(ε/2))
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop N] with n hn hn'
  have hn₀ := hk₀.trans_le hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn₀
  have hn₂ := (div_le_iff₀ he).mp (hN.trans (Nat.cast_le.mpr hn'))
  rw [le_div_iff₀ (by positivity)]
  by_contra! hlt
  have hF : F n ≤ n*|J| := by
    linarith only [hlt,mul_le_mul_of_nonneg_left (le_abs_self J) (show (0:ℝ) ≤ n by positivity),
      show 0 ≤ (n:ℝ)*ε by positivity]
  have hB : (∑ i ∈ Ico (n-k) n, K*X i) ≤ ∑ _i ∈ Ico (n-k) n, (n:ℝ)*(ε/2) := by
    rw [← mul_sum,sum_const,Nat.card_Ico,Nat.sub_sub_self hn,nsmul_eq_mul]
    have hs := sum_le_sum_of_subset_of_nonneg (s := Ico (n-k) n) (t := range n)
      (f := X) (fun i hi => mem_range.mpr (mem_Ico.mp hi).2) (fun i _ _ => hx i)
    have ha : (∑ i ∈ Ico (n-k) n, X i) ≤ (W+P*|J|+Q)*n := by
      linarith only [hs,ht n,mul_le_mul_of_nonneg_left hF hp,
        mul_le_mul_of_nonneg_left hn₁ hw]
    linarith only [mul_le_mul_of_nonneg_left ha hk,
      mul_le_mul_of_nonneg_right hk₁.le (show (0:ℝ) ≤ n by positivity)]
  obtain ⟨m,hmi,hm'⟩ := exists_le_of_sum_le (nonempty_Ico.mpr (by omega)) hB
  obtain ⟨hm₁,hm₂⟩ := mem_Ico.mp hmi
  have hmn : (n:ℝ)-m ≤ k := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : n ≤ k+m)
  have hd : ((n:ℝ)-m)*J ≤ k*|J| := (mul_le_mul_of_nonneg_left (le_abs_self J) (by
      exact sub_nonneg.mpr (Nat.cast_le.mpr hm₂.le))).trans (mul_le_mul_of_nonneg_right hmn (abs_nonneg J))
  linarith only [hl m,hm hm₂.le,hm',hd,neg_le_abs b,hn₂,hlt]

end Decision
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ρ : ControlLaw d} {g : V d → ℝ}
    {x : V d} {ν β K J : ℝ}

theorem Moments.eventually_lower (H : C.Moments D β x ρ) (hS : D.Standard)
    (hs : C.Strict D ν) (Hn : C.Normalized D ν β 1 K J g) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, J-ε ≤ C.realAverage D ν ρ n := by
  obtain ⟨W,P,Q,hw,hp,_,ht⟩ := H.state_totals hS hs
  exact Decision.tail_comparison (H.law.totals_mono hs) (stateSize_nonneg ρ)
    hw hp Hn.lip.pos ht (b := g x) (fun n => (H.lower Hn n).trans
      (add_le_add_right ((le_abs_self _).trans (H.test_bound Hn n)) _)) ε hε

theorem Admissible.lower_average (H : C.Admissible D β x ρ) (hS : D.Standard)
    (hs : C.Strict D ν) (Hn : C.Normalized D ν β 1 K J g) :
    ENNReal.ofReal J ≤ liminf (C.average D ν ρ) atTop := by
  by_cases hf : ∀ n, C.expectedCost D ν ρ n < ⊤
  · have hm := H.finite hs hf
    have hl : Tendsto (fun ε : ℝ => ENNReal.ofReal (J-ε)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal J)) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds (x := J) |>.sub
        (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hm.eventually_lower hS hs Hn ε hε,eventually_gt_atTop 0] with n hn hn'
    rw [hm.average_eq hs hn']
    exact ENNReal.ofReal_le_ofReal hn
  · push Not at hf
    obtain ⟨i,hi⟩ := hf
    refine le_liminf_of_le (h := ?_)
    filter_upwards [eventually_gt_atTop i] with n hn
    have he : (∑ k ∈ range n, C.expectedCost D ν ρ k) = ⊤ :=
      top_unique (hi.trans (single_le_sum (fun _ _ => bot_le) (mem_range.mpr hn)))
    rw [average,he,ENNReal.top_div_of_ne_top (by simp)]
    exact le_top

end Cut
end Whittle
