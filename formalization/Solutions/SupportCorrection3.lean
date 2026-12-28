module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportCorrection3 : Whittle.Support.LiftingGoal :=
  Whittle.Proofs.lifting

end Whittle.Proofs
