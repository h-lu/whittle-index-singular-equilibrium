module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportAverage : Whittle.Support.ExtensionGoal ∧
  Whittle.Support.CausalRepresentationGoal ∧
  Whittle.Support.TrackingGoal ∧
  Whittle.Support.DiscountedGoal ∧
  Whittle.Support.Lemma_5_2 ∧
  Whittle.Support.DriftGoal ∧
  Whittle.Support.EndpointObstructionGoal ∧
  Whittle.Support.SignedDriftGoal :=
  ⟨Whittle.Proofs.extension,
    Whittle.Proofs.causalRepresentation,
    Whittle.Proofs.tracking,
    Whittle.Proofs.discounted,
    Whittle.Proofs.biasBounds,
    Whittle.Proofs.drift,
    Whittle.Proofs.endpoint,
    Whittle.Proofs.signedDrift⟩

end Whittle.Proofs
