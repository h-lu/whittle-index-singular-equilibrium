module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportStationary : Whittle.Support.QuotientGoal ∧
  Whittle.Support.GramianGoal ∧
  Whittle.Support.GaussianPathGoal ∧
  Whittle.Support.CommonComponentGoal ∧
  Whittle.Support.Lemma_4_2 ∧
  Whittle.Support.LawContinuityGoal ∧
  Whittle.Support.Lemma_4_4 ∧
  Whittle.Support.PriceIndependenceGoal ∧
  Whittle.Support.HingeGoal :=
  ⟨Whittle.Proofs.quotient,
    Whittle.Proofs.gramian,
    Whittle.Proofs.gaussianPath,
    Whittle.Proofs.commonComponent,
    Whittle.Proofs.lemma_4_2,
    Whittle.Proofs.lawContinuity,
    Whittle.Proofs.poisson,
    Whittle.Proofs.priceIndependence,
    Whittle.Proofs.hinge⟩

end Whittle.Proofs
