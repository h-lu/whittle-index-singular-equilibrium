module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportLogarithmic2 : Whittle.Support.Logarithmic.OrbitGoal :=
  Whittle.Proofs.orbit

end Whittle.Proofs
