module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportSingle : Whittle.Support.RecurrenceGoal ∧
  Whittle.Support.BellmanGoal ∧
  Whittle.Support.ChargedGainGoal ∧
  Whittle.Support.RowChangeGoal ∧
  Whittle.Support.IndexGoal ∧
  Whittle.Support.RelaxedRealizationGoal ∧
  Whittle.Support.OccupationLimitGoal ∧
  Whittle.Support.RelaxationGoal ∧
  Whittle.Support.ConditionalSplitGoal :=
  ⟨Whittle.Proofs.recurrence,
    Whittle.Proofs.bellman,
    Whittle.Proofs.chargedGain,
    Whittle.Proofs.rowChange,
    Whittle.Proofs.index,
    Whittle.Proofs.relaxedRealization,
    Whittle.Proofs.occupationLimit,
    Whittle.Proofs.relaxation,
    Whittle.Proofs.conditionalSplit⟩

end Whittle.Proofs
