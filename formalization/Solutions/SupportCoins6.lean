module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportCoins6 : Whittle.Support.Coins.ExchangeGoal :=
  Whittle.Proofs.exchange

end Whittle.Proofs
