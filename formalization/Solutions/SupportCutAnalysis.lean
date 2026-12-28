module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportCutAnalysis : Whittle.Support.StableMatrixGoal ∧
  Whittle.Support.PriceGoal ∧
  Whittle.Support.QuotaShiftGoal ∧
  Whittle.Support.IntegerActionsGoal ∧
  Whittle.Support.LocalPriorityGoal ∧
  Whittle.Support.OccupationSlackGoal :=
  ⟨Whittle.Proofs.stableMatrix,
    Whittle.Proofs.price,
    Whittle.Proofs.quotaShift,
    Whittle.Proofs.integerActions,
    Whittle.Proofs.localPriority,
    Whittle.Proofs.occupationSlack⟩

end Whittle.Proofs
