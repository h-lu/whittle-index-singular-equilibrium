/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Exchange

/-! # Uniform remainder after rescaling the gain by the population -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance
variable {R : ℝ}

theorem coefficient_cont : Continuous coefficient := by
  have H := data half_price
  rw [show coefficient = fun β => cut.SW arm (1/2) β - cut.SOpt arm (1/2) β from
    funext fun β => (exchange_gap half_price β).symm]
  exact (H.priority_data uniform).S_cont.sub H.S_cont

theorem variance_remainder (hR : 0 < R) :
    ∃ A B δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → window cut.q R b →
      ∀ ι, |b.N * arm.gain b ι - coefficient (b.beta cut.q)| ≤ A*b.t+B*b.t^δ := by
  have H := data half_price
  obtain ⟨A,_,n,hn⟩ := (H.priority_data uniform).priority_cubic hR
  obtain ⟨δ,B,_,hd,_,_,_,_,m,_,hm⟩ := H.second_bounds hR
  refine ⟨A,B,δ,hd,max n m,?_⟩
  intro b hb hw ι
  obtain ⟨hn',hm'⟩ := max_le_iff.mp hb
  let β := b.beta cut.q
  have hw' := hn b hn' hw ι
  have ho := (hm b hm' hw).1 ι
  have he : |arm.gain b ι - b.t^2*coefficient β| ≤ A*b.t^3 + B*b.t^(natReal 2+δ) := by
    refine (le_of_eq ?_).trans ((abs_sub _ _).trans (add_le_add hw' ho))
    congr 1
    rw [← exchange_gap half_price]
    unfold β Arm.gain Arm.lossW Arm.lossOpt Cut.leadW Cut.leadOpt
    rw [(identify_high half_price _).1]
    ring
  have hN : (b.N : ℝ)*b.t^2 = 1 := by rw [b.t_sq,mul_inv_cancel₀ b.N_real.ne']
  rw [Real.rpow_add b.t_pos,natReal,Real.rpow_natCast] at he
  have ht := mul_le_mul_of_nonneg_left he b.N_real.le
  rw [← abs_of_pos b.N_real,← abs_mul,abs_of_pos b.N_real,mul_sub,← mul_assoc,hN,one_mul] at ht
  refine ht.trans_eq ?_
  calc
    _ = (b.N : ℝ)*b.t^2 * (A*b.t+B*b.t^δ) := by ring
    _ = _ := by rw [hN,one_mul]

theorem scaled_approx (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → window cut.q R b → ∀ ι,
      |b.N * arm.gain b ι - coefficient (b.beta cut.q)| ≤ ε := by
  obtain ⟨A,B,δ,hd,n,hn⟩ := variance_remainder hR
  obtain ⟨m,hm⟩ := window_of_sequences cut.q R
    (P := fun b => A*b.t+B*b.t^δ ≤ ε) (by
      intro β F hf
      have ht := Budget.t_tendsto hf.1
      have he := (ht.const_mul A).add ((ht.rpow_const (Or.inr hd.le)).const_mul B)
      rw [Real.zero_rpow hd.ne',mul_zero,mul_zero,add_zero] at he
      exact he.eventually (ge_mem_nhds hε))
  refine ⟨max n m,fun b hb hw ι => ?_⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp hb
  exact (hn b ha hw ι).trans (hm b hb hw)

end Variance
end Whittle
