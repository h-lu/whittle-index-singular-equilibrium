module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportCoins5 : Whittle.Support.Coins.ScalarGoal :=
  Whittle.Proofs.scalar

end Whittle.Proofs
