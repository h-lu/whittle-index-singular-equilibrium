module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportCoins7 : Whittle.Support.Coins.CoinDifferenceGoal :=
  Whittle.Proofs.coinDifference

end Whittle.Proofs
