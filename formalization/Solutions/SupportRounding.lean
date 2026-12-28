module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportRounding : Whittle.Support.FiniteLowerGoal ∧
  Whittle.Support.IntegerRoundingGoal ∧
  Whittle.Support.TableRealizationGoal ∧
  Whittle.Support.ReturnTailGoal ∧
  Whittle.Support.EpochGoal :=
  ⟨Whittle.Proofs.finiteLower,
    Whittle.Proofs.integerRounding,
    Whittle.Proofs.tableRealization,
    Whittle.Proofs.returnTail,
    Whittle.Proofs.epoch⟩

end Whittle.Proofs
