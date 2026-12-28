module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportFinite : Whittle.Support.PathLawGoal ∧
  Whittle.Support.BehavioralGoal ∧
  Whittle.Support.CountReductionGoal ∧
  Whittle.Support.PriorityLawGoal ∧
  Whittle.Support.StationaryTransferGoal ∧
  Whittle.Support.FiniteMDPGoal ∧
  Whittle.Support.RealizeOccupationGoal ∧
  Whittle.Support.CountLimitsGoal ∧
  Whittle.Support.QuotaGoal :=
  ⟨Whittle.Proofs.pathLaw,
    Whittle.Proofs.behavioral,
    Whittle.Proofs.countReduction,
    Whittle.Proofs.priorityLaw,
    Whittle.Proofs.stationaryTransfer,
    Whittle.Proofs.finiteMDP,
    Whittle.Proofs.realizeOccupation,
    Whittle.Proofs.countLimits,
    Whittle.Proofs.quota⟩

end Whittle.Proofs
