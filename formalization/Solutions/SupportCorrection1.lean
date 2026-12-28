module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportCorrection1 : Whittle.Support.OneStepGoal :=
  Whittle.Proofs.oneStep

end Whittle.Proofs
