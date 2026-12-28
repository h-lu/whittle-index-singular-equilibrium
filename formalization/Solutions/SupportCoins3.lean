module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportCoins3 : Whittle.Support.Coins.AuxiliaryComparisonGoal :=
  Whittle.Proofs.auxiliaryComparison

end Whittle.Proofs
