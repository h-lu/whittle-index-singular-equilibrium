module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportOrders8 : Whittle.Support.Boundary.FiniteHorizonStepGoal :=
  Whittle.Proofs.finiteHorizonStep

end Whittle.Proofs
