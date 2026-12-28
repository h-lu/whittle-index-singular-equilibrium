module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportSampling : Whittle.Support.ConditionalNoiseGoal ∧
  Whittle.Support.Lemma_4_3 ∧
  Whittle.Support.BinomialGoal ∧
  Whittle.Support.CategoricalGoal :=
  ⟨Whittle.Proofs.conditionalNoise,
    Whittle.Proofs.normalCoupling,
    Whittle.Proofs.binomial,
    Whittle.Proofs.categorical⟩

end Whittle.Proofs
