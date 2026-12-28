/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.DensityRows
public import Solutions.Proofs.PartScale

/-! # Actual node masses, their weighted sum, and polynomial tail envelopes -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Concentration
namespace Support.Lattice.Roots
open Grid
variable {k d : ℕ} {R : Roots d k} {C : Cut d} {D : Arm d} {b : Budget} {m l : Counts d}

def massAt (R : Roots d k) (C : Cut d) (D : Arm d) (b : Budget) (m l : Counts d) (z : V k) :=
  ((partLaw C D b m l false).map R.coordinates).real {z}

theorem mass_bound (R : Roots d k) (C : Cut d) (hD : D.Stochastic) (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ b m l, Feasible b m l → ∀ z,
      R.massAt C D b m l z * (1+‖z‖)^p ≤ M := by
  have hK := bound_pos hD.1
  let A := (1+‖R.readMap‖)^p
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A * (Real.exp ((p:ℝ)^2/rate d)*bound d),by positivity,fun b m l hf z => ?_⟩
  have := (Trial.part_centered C hD b m l false).1
  obtain ⟨hi,hh⟩ := (Trial.part_tail C hD hf false).polynomial (rate_pos hD.1) p
  rw [massAt,map_measureReal_apply R.read_meas (measurableSet_singleton _),
    ← smul_eq_mul,← setIntegral_const]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hA)
  rw [← integral_const_mul]
  have hg := hi.const_mul A
  refine le_trans ?_ (setIntegral_le_integral (s := R.coordinates ⁻¹' {z}) hg
    (ae_of_all _ fun _ => by change 0 ≤ _; positivity))
  apply setIntegral_mono_on (integrable_const _) hg.integrableOn
    (R.read_meas (measurableSet_singleton _))
  intro x hx
  change R.readMap x = z at hx
  rw [← hx,show A = _ from rfl,← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by linarith only [R.readMap.le_opNorm x,norm_nonneg R.readMap,norm_nonneg x]) _

theorem Valid.mass_sum (hR : R.Valid C D) (hS : D.Standard) (h : C.Singular D)
    (b : Budget) (m l : Counts d) (f : V k → ℝ) :
    SumAt (R.shift C D b m l) b.t (fun z => R.massAt C D b m l z / b.t^k * f z)
      (∫ y, f (R.coordinates y) ∂partLaw C D b m l false) := by
  let v := node (R.shift C D b m l) b.t
  let S := fun n => R.coordinates ⁻¹' {v n}
  have hs (n) : MeasurableSet (S n) := R.read_meas (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => hij (node_inj (R.shift C D b m l) b.t_pos ?_)
    exact (show R.coordinates x = v i from hx).symm.trans hy
  have hi := hasSum_integral_iUnion (f := fun y => f (R.coordinates y))
    (μ := partLaw C D b m l false) hs hd (Trial.part_int _).integrableOn
  have ht : ∀ᵐ y ∂partLaw C D b m l false, y ∉ ⋃ n, S n → f (R.coordinates y) = 0 := by
    filter_upwards [hR.support hS h b m l] with y hy
    obtain ⟨n,hn⟩ := hy.2
    exact fun he => (he (Set.mem_iUnion.mpr ⟨n,hn.symm⟩)).elim
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero ht] at hi
  refine hi.congr_fun fun n => ?_
  change b.t^k * (R.massAt C D b m l (v n) / b.t^k * f (v n)) = _
  rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ b.t_pos.ne'),massAt,
    map_measureReal_apply R.read_meas (measurableSet_singleton _),← smul_eq_mul,
    ← setIntegral_const]
  exact setIntegral_congr_fun (hs n) fun x hx => congrArg f (show R.coordinates x = v n from hx).symm

end Support.Lattice.Roots
end Whittle
