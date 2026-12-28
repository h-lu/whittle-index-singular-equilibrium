module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportCoins4 : Whittle.Support.Coins.OrderGoal :=
  Whittle.Proofs.order

end Whittle.Proofs
