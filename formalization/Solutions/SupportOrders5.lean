module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportOrders5 : Whittle.Support.Boundary.SufficiencyGoal :=
  Whittle.Proofs.sufficiency

end Whittle.Proofs
