/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VarianceFluid
public import Solutions.Proofs.ObservableRank

/-! # Every point of the simplex reaches the singular fixed point in five steps -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
namespace Variance
variable {m : V 4}

theorem reset (hm : simplex m) : (arm.fluid cut.q)^[5] m = cut.p := by
  have h₁ := fluid_in hm
  have h₂ := fluid_in h₁
  have h₃ := fluid_in h₂
  have h₄ := fluid_in h₃
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  rw [passive_step h₄ (high_twice h₂),passive_step h₃ (high_twice h₁),
    passive_step h₂ (high_twice hm),passive_three h₂]

theorem singular : cut.Singular arm := by
  have hm : simplex cut.p := by
    constructor
    · intro i; fin_cases i <;> norm_num [cut]
    · norm_num [mass,Fin.sum_univ_four,cut]
  have he := reset (fluid_in hm)
  rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',reset hm] at he
  refine ⟨⟨by norm_num [cut],by norm_num [cut],hm,he⟩,rfl,?_⟩
  change through cut.p 0 = _
  rw [through_eq,before_first _ rfl,zero_add]
  rfl

theorem uniform : arm.Uniform cut.q cut.p := by
  intro ε hε
  refine ⟨5,fun n hn m hm => ?_⟩
  induction n,hn using Nat.le_induction generalizing m with
  | base => rwa [reset hm,sub_self,norm_zero]
  | succ n hn ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (fluid_in hm)

theorem rank : cut.Rank arm := singular.rank_positive standard (fun a i j => (rational a i j).1)

end Variance

theorem Proofs.varianceData : VarianceDataGoal :=
  ⟨Variance.passive_cube,fun _ hm =>
    ⟨Variance.split_fluid hm,Variance.high_twice hm,Variance.reset hm⟩,Variance.ties⟩

end Whittle
