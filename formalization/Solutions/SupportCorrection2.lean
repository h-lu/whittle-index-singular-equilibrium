module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportCorrection2 : Whittle.Support.RowGoal :=
  Whittle.Proofs.rows

end Whittle.Proofs
