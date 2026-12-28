module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportLogarithmic4 : Whittle.Support.Logarithmic.ForcingGoal :=
  Whittle.Proofs.forcing

end Whittle.Proofs
