/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.PriorityPieces

/-! # Common halving times and the two criteria for uniform attraction -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
namespace Dynamics
variable {d : ℕ} {F : V d → V d} {p : V d}

theorem HalfStep.uniform (hh : HalfStep F p) (hp : simplex p) (hs : ∀ m, simplex m → simplex (F m)) :
    UniformTo F p := by
  obtain ⟨h,_,hh⟩ := hh
  have hb (k : ℕ) (m) (hm : simplex m) : ‖F^[h*k] m - p‖ ≤ (1/2 : ℝ)^k * 2 := by
    induction k with
    | zero => simpa using hm.dist hp
    | succ k ih =>
      rw [Nat.mul_succ,add_comm, Function.iterate_add_apply,pow_succ]
      exact (hh _ (iterate_simplex hs _ hm)).trans (by linarith)
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_const 2
  rw [zero_mul] at ht
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const hε).exists
  refine ⟨h*k,fun n hn m hm => ?_⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Function.iterate_add_apply]
  exact (hb k _ (iterate_simplex hs l hm)).trans_lt hk

end Dynamics
namespace Arm
variable {d : ℕ} {D : Arm d} {p : V d} {q : ℝ}

theorem Uniform.halving (hu : D.Uniform q p) (hD : D.Stochastic) (hf : D.Fixed q p) :
    D.Halving q p := by
  have h := Dynamics.halving hf.simplex hf.2.2.2 (D.fluid_continuous q).continuousOn
    (fun _ => fluid_simplex hD q) (D.fluid_polyhedral q ⟨hf.1.le,hf.2.1.le⟩) hu
  simpa only [Halving,natReal,Nat.cast_ofNat,Dynamics.HalfStep] using h

theorem Halving.uniform (hh : D.Halving q p) (hD : D.Stochastic) (hf : D.Fixed q p) :
    D.Uniform q p := by
  apply Dynamics.HalfStep.uniform _ hf.simplex (fun _ => fluid_simplex hD q)
  simpa only [Halving,natReal,Nat.cast_ofNat,Dynamics.HalfStep] using hh

end Arm

theorem Proofs.attraction : AttractionGoal := by
  intro d D hD q p hf
  have hc := D.fluid_continuous q
  have hs := fun m => Arm.fluid_simplex hD q (p := m)
  exact ⟨D.fluid_polyhedral q ⟨hf.1.le,hf.2.1.le⟩,hc.continuousOn,hs,
    ⟨fun hu => ⟨Dynamics.UniformTo.pointwise hu,Dynamics.UniformTo.stable hu
      hf.simplex hf.2.2.2 hc.continuousOn hs⟩,
    fun ⟨ht,hb⟩ => Dynamics.StableAt.uniform hb hc hs ht⟩,
    ⟨fun hu => hu.halving hD hf,fun hh => hh.uniform hD hf⟩⟩

end Whittle
