module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportCorrection4 : Whittle.Support.SecondPoissonGoal :=
  Whittle.Proofs.secondPoisson

end Whittle.Proofs
