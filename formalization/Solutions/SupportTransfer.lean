module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportTransfer : Whittle.Support.ResidualGoal ∧
  Whittle.Support.OptimalTailsGoal ∧
  Whittle.Support.EqualityGoal ∧
  Whittle.Support.LocalExpansionGoal :=
  ⟨Whittle.Proofs.residual,
    Whittle.Proofs.optimalTails,
    Whittle.Proofs.equality,
    Whittle.Proofs.localExpansion⟩

end Whittle.Proofs
