module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportCorrection5 : Whittle.Support.RegressionGoal :=
  Whittle.Proofs.regression

end Whittle.Proofs
