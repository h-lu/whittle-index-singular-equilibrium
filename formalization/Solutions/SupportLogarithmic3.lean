module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportLogarithmic3 : Whittle.Support.Logarithmic.SplitGoal :=
  Whittle.Proofs.split

end Whittle.Proofs
