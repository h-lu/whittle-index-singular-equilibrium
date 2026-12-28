/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ReturnFrequency

/-! # Joint action and state moments for ordinary steps including return blocks -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Timed
open Real (exp exp_pos exp_le_exp)
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {σ : Selector d}
    {r M B c a e K ν R : ℝ} {h : ℕ} {ρ : TimedLaw d} {T : Table d}
    {L : V d → ℝ} {m l : Counts d}

theorem Cut.Singular.size_cap (h : C.Singular D) (hf : Feasible b m l) :
    size (C.X b m) (C.U b m l) ≤ 4 / b.t := by
  rw [le_div_iff₀ b.t_pos,mul_comm,size,mul_add,mul_add,mul_one,C.t_norm]
  linarith only [b.t_le_one,hf.1.simplex.dist h.1.simplex,C.t_U hf]

theorem Cut.Singular.near_size (H : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : Budget, window C.q R b → ∀ σ, C.Selects D ν (b.beta C.q) σ →
      ∀ m l, NearRound C b m l (σ (C.X b m)) →
        size (C.X b m) (C.U b m l) ≤ K*(1+‖C.X b m‖) := by
  obtain ⟨Q⟩ := H.trackingData hS ν
  obtain ⟨_,_,K,_,_,hK,_,_,he⟩ := Q.drift H hS hs hR
  refine ⟨1+d+K,by positivity,?_⟩
  intro b hb σ hσ m l hl
  have hx := H.X_mem hl.1.1
  have hu := hσ.2 _ hx
  have hk := ((he _ hb).minimizer hx hu).2
  have ht := (hl.norm hu.1).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) b.t_le_one)
  have hv := norm_sub_norm_le (C.U b m l) (σ (C.X b m))
  unfold size
  linarith only [hk,ht,hv,show 0 ≤ (d:ℝ)*‖C.X b m‖ by positivity]

namespace Timed

def joint (C : Cut d) (b : Budget) (T : Table d) (z : Obs d) :=
  size (C.X b z.2) (C.U b z.2 (T z.1 z.2))

theorem exp_global (H : C.Singular D) (hf : Feasible b m l) (hc : 0 < c) (ha : c*16 ≤ a) :
    exp (c*size (C.X b m) (C.U b m l)^2) ≤ exp (a*b.N) := by
  have he := pow_le_pow_left₀ (size_pos _ _).le (H.size_cap hf) 2
  rw [div_pow,b.t_sq,div_inv_eq_mul,show (4:ℝ)^2 = 16 by norm_num] at he
  rw [exp_le_exp]
  exact (mul_le_mul_of_nonneg_left he hc.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha b.N_real.le)

theorem exp_near (hM : 0 < M) (hK : 0 < K) (hc : 0 < c) (he : c*(K*M)^2 ≤ e)
    (hl : (1+‖C.X b m‖)/M ≤ L (C.X b m))
    (hu : size (C.X b m) (C.U b m l) ≤ K*(1+‖C.X b m‖)) :
    exp (c*size (C.X b m) (C.U b m l)^2) ≤ Epoch.weight C b L e m := by
  have ht : size (C.X b m) (C.U b m l) ≤ K*M*L (C.X b m) := by
    rw [mul_assoc,mul_comm M]
    exact hu.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hM).mp hl) hK.le)
  rw [Epoch.weight,exp_le_exp]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (size_pos _ _).le ht 2) hc.le).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

end Timed

theorem Support.TimedInvariant.ordinary (H : TimedInvariant C D b r h T ρ)
    (hs : C.Singular D) (hv : ValidTable C b σ r h T) (hM : 0 < M) (hK : 0 < K)
    (hc : 0 < c) (ha : c*16 ≤ a) (he : c*(K*M)^2 ≤ e)
    (hl : ∀ x ∈ tangent d, (1+‖x‖)/M ≤ L x)
    (hu : ∀ m l, NearRound C b m l (σ (C.X b m)) →
      size (C.X b m) (C.U b m l) ≤ K*(1+‖C.X b m‖))
    (hi : ∫ z, decision (Epoch.weight C b L e) z ∂ρ.toMeasure ≤ M)
    (hb : ρ.toMeasure.real (returning C b r) ≤ B*exp (-a*b.N)) :
    (∫ z, exp (c * (Timed.joint C b T z)^2) ∂ρ.toMeasure) ≤ M+B := by
  let A := returning C b r
  let W := Epoch.weight C b L e
  have hf : ∀ᵐ z ∂ρ.toMeasure, exp (c * (Timed.joint C b T z)^2) ≤
      decision W z + A.indicator (fun _ => exp (a*b.N)) z := by
    filter_upwards [H.onSet.ae] with z hz
    obtain ⟨hk,hm⟩ := mem_carrier.mp hz
    by_cases hn : near C b r z.1 z.2
    · rw [Set.indicator_of_notMem (show z ∉ A from fun ht => ht hn),add_zero,decision,
        ite_eq_left hn.1]
      exact exp_near hM hK hc he (hl _ (hs.X_mem hm)) (hu _ _ ((hv _ hk _ hm).1 hn))
    · rw [Set.indicator_of_mem (show z ∈ A from hn)]
      apply le_add_of_nonneg_of_le _ (exp_global hs (hv.feasible hk hm) hc ha)
      exact ite_nonneg (exp_pos _).le le_rfl
  refine (integral_mono_ae (H.onSet.integrable _) (H.onSet.integrable _) hf).trans ?_
  rw [integral_add (H.onSet.integrable _) (H.onSet.integrable _),
    integral_indicator_const _ (Set.to_countable _).measurableSet,smul_eq_mul]
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at hb
  exact add_le_add hi hb

end Whittle
