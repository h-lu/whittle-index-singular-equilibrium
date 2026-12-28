module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportCoins1 : Whittle.Support.Coins.VarianceDataGoal :=
  Whittle.Proofs.varianceData

end Whittle.Proofs
