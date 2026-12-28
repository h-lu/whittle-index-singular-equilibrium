/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Perturbation

/-! # Common polynomial majorants for the frequency multipliers -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Whittle.Fourier
namespace Support.Lattice
variable {d k : ℕ} {C : Cut d} {D : Arm d} {x u v : V d} {s : V k}
    {q S : ℝ}

theorem mix_bound (C : Cut d) (D : Arm d) {g : V d → V d → ℂ} {w : V d}
    (hw : ∀ i, |w i| ≤ S) (hg : ∀ i, ‖g (rowP C D i) v‖ ≤ q) :
    ‖mixRow C D g w v‖ ≤ d*(S*q) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => S*q) fun i _ => ?_).trans_eq ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hw i) (hg i) (norm_nonneg _) ((abs_nonneg _).trans (hw i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem frequency_terms (h : C.Singular D) (hD : D.Stochastic)
    (hq : 1 ≤ q) (hv : 2*‖v‖ ≤ q) (x u : V d) :
    let W := (5+4*(d:ℝ))*size x u*q^5
    ‖firstLog C D (x-u) v‖ ≤ W ∧ ‖secondLog C D (x-u) v‖ ≤ W ∧
    3*(2*‖v‖)^5+‖mixRow C D cum4 (x-u) v‖ ≤ W := by
  have hs := size_one x u
  have hp := size_pos x u
  have hz (i) : |(x-u) i| ≤ size x u := sub_size _ _ _
  have hw (i) : |C.p i| ≤ size x u := by
    rw [abs_of_nonneg (h.1.simplex.1 _)]
    exact (h.1.simplex.coord_le _).trans hs
  have hb (j : ℕ) (hj : j ≤ 5) : (2*‖v‖)^j ≤ q^5 :=
    (pow_le_pow_left₀ (by positivity) hv j).trans (pow_le_pow_right₀ hq hj)
  have h2 i := (cum2_bound (hD.2 i (C.high i)) v).trans (hb 2 (by decide))
  have h3 i := (cum3_bound (hD.2 i (C.high i)) v).trans (hb 3 (by decide))
  have h4 i := (cum4_bound (hD.2 i (C.high i)) v).trans
    (mul_le_mul_of_nonneg_left (hb 4 (by decide)) (by norm_num))
  have ha := (norm_add_le _ _).trans
    (add_le_add (mix_bound C D (g := cum2) hz h2) (mix_bound C D (g := cum3) hw h3))
  have hl := (norm_add_le _ _).trans
    (add_le_add (mix_bound C D (g := cum3) hz h3) (mix_bound C D (g := cum4) hw h4))
  have hc := add_le_add (mul_le_mul_of_nonneg_left (hb 5 le_rfl) (by norm_num : (0:ℝ)≤3))
    (mix_bound C D (g := cum4) hz h4)
  have hq' := zero_lt_one.trans_le hq
  have hd : 0 ≤ (d:ℝ) * size x u * q^5 := by positivity
  have he := le_mul_of_one_le_left (show 0 ≤ q^5 by positivity) hs
  refine ⟨ha.trans ?_,hl.trans ?_,hc.trans ?_⟩ <;>
    linarith only [hd,he,pow_nonneg hq'.le 5]

namespace Roots

def freqConst (R : Roots d k) := 2+2*‖R.freq‖

def majorConst (R : Roots d k) := (5+4*(d:ℝ))*(R.freqConst)^5

theorem freq_bound (R : Roots d k) (s : V k) :
    1 ≤ R.freqConst*(1+‖s‖) ∧ 2*‖R.freq s‖ ≤ R.freqConst*(1+‖s‖) ∧
    2*‖s‖ ≤ R.freqConst*(1+‖s‖) := by
  unfold freqConst
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [norm_nonneg s,norm_nonneg R.freq,
    norm_nonneg (R.freq s),R.freq.le_opNorm s]

theorem major_pos (R : Roots d k) : 0 < R.majorConst := by
  unfold majorConst freqConst
  positivity

theorem major (R : Roots d k) (x u : V d) (s : V k) :
    let q := R.freqConst*(1+‖s‖)
    let W := R.majorConst*size x u*(1+‖s‖)^5
    W = (5+4*(d:ℝ))*size x u*q^5 ∧ 1 ≤ W ∧ 2*‖R.freq s‖ ≤ W ∧ 2*‖s‖ ≤ W := by
  obtain ⟨hq,hv,hs⟩ := R.freq_bound s
  have hh : R.freqConst*(1+‖s‖) ≤ R.majorConst*size x u*(1+‖s‖)^5 := by
    unfold majorConst
    rw [mul_right_comm _ _ (size x u),mul_assoc _ (R.freqConst^5),← mul_pow]
    exact (show R.freqConst*(1+‖s‖) ≤ (R.freqConst*(1+‖s‖))^5 from
      le_self_pow₀ hq (by decide)).trans (le_mul_of_one_le_left
        (pow_nonneg (zero_le_one.trans hq) 5)
        (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d]) (size_one _ _)))
  exact ⟨by unfold majorConst; ring,hq.trans hh,hv.trans hh,hs.trans hh⟩

end Roots
end Support.Lattice
end Whittle
