module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportLogarithmic1 : Whittle.Support.Logarithmic.PriceWitnessGoal :=
  Whittle.Proofs.priceWitness

end Whittle.Proofs
