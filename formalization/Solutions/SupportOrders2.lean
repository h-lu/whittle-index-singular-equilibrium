module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportOrders2 : Whittle.Support.RayPriceGoal :=
  Whittle.Proofs.rayPrice

end Whittle.Proofs
