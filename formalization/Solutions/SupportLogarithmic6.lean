module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportLogarithmic6 : Whittle.Support.Logarithmic.ExcursionComparisonGoal :=
  Whittle.Proofs.excursionComparison

end Whittle.Proofs
