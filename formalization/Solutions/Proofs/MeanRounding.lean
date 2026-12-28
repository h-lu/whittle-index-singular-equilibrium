/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ReturnTail
public import Solutions.Proofs.FiniteComparison

/-! # Mean rounding distance including the exponentially rare forced actions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Timed
open Real (exp exp_pos)
variable {d : ℕ} {C : Cut d} {D : Arm d} {b : Budget} {σ : Selector d}
    {r M B c ν R : ℝ} {h : ℕ} {ρ : TimedLaw d} {T : Table d}

theorem Budget.exp_le_sq (b : Budget) (hc : 0 < c) :
    exp (-c * b.N) ≤ (1/c)*b.t^2 := by
  rw [neg_mul,Real.exp_neg,b.t_sq,one_div,← mul_inv,inv_le_inv₀ (exp_pos _) (mul_pos hc b.N_real)]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

namespace Timed

def distance (C : Cut d) (b : Budget) (σ : Selector d) (T : Table d) (z : Obs d) :=
  ‖C.U b z.2 (T z.1 z.2) - σ (C.X b z.2)‖

end Timed

namespace Support.TimedInvariant
variable (H : TimedInvariant C D b r h T ρ)
include H

theorem mean_size (hc : 0 < c)
    (hi : (∫ z, exp (c*(Timed.joint C b T z)^2) ∂ρ.toMeasure) ≤ M) :
    (∫ z, Timed.joint C b T z ∂ρ.toMeasure) ≤ (1+1/c)*M := by
  have he (z : Obs d) := Concentration.scalar_first hc (Timed.joint C b T z)
  refine (integral_mono (H.onSet.integrable _) (H.onSet.integrable _) he).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem mean_distance (hs : C.Singular D) (hc : 0 < c) (hM : 0 < M)
    (hb : 0 ≤ B) (hv : ValidTable C b σ r h T) (hσ : C.Selects D ν (b.beta C.q) σ)
    (he : ∀ x ∈ tangent d, ‖σ x‖ ≤ B*(1+‖x‖))
    (ht : ρ.toMeasure.real (returning C b r) ≤ M*exp (-c*b.N)) :
    (∫ z, distance C b σ T z ∂ρ.toMeasure) ≤ (d+M*(1/c)*((1+B)*4))*b.t := by
  let A := returning C b r
  let K := (1+B)*4
  have hK : 0 < K := by unfold K; positivity
  have hx : ∀ᵐ z ∂ρ.toMeasure, distance C b σ T z ≤
      d*b.t + A.indicator (fun _ => K/b.t) z := by
    filter_upwards [H.onSet.ae] with z hz
    obtain ⟨hk,hm⟩ := mem_carrier.mp hz
    by_cases hn : near C b r z.1 z.2
    · rw [Set.indicator_of_notMem (show z ∉ A from fun ha => ha hn),add_zero]
      exact ((hv _ hk _ hm).1 hn).norm (hσ.feasible (hs.X_mem hm))
    rw [Set.indicator_of_mem (show z ∈ A from hn)]
    refine le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) b.t_pos.le) ?_
    let u := C.U b z.2 (T z.1 z.2)
    let x := C.X b z.2
    have hm' := hs.size_cap (hv.feasible hk hm)
    have hu : distance C b σ T z ≤ (1+B)*size x u := by
      refine (norm_sub_le u (σ x)).trans ?_
      unfold size
      linarith only [he x (hs.X_mem hm),norm_nonneg x,mul_nonneg hb (norm_nonneg u),
        zero_le_one (α := ℝ)]
    exact hu.trans ((mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 1+B)).trans_eq
      (by unfold K; ring))
  refine (integral_mono_ae (H.onSet.integrable _) (H.onSet.integrable _) hx).trans ?_
  rw [integral_add (integrable_const _) (H.onSet.integrable _),integral_const,probReal_univ,
    one_smul,integral_indicator_const _ (Set.to_countable _).measurableSet,smul_eq_mul,add_mul]
  have hl : ρ.toMeasure.real A ≤ M*((1/c)*b.t^2) :=
    ht.trans (mul_le_mul_of_nonneg_left (b.exp_le_sq hc) hM.le)
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_right hl (div_pos hK b.t_pos).le).trans_eq ?_
  change M*((1/c)*b.t^2)*(K/b.t) = M*(1/c)*K*b.t
  have := b.t_pos
  field_simp

end Support.TimedInvariant
end Whittle
