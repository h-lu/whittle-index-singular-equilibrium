module

public import Solutions.SupportAll

@[expose] public section
set_option autoImplicit false
namespace Whittle.Proofs

theorem supportFluid : Whittle.Support.FixedPointGoal ∧
  Whittle.Support.StrictCutGoal ∧
  Whittle.Support.PriorityMeanGoal ∧
  Whittle.Support.Lemma_2_3 ∧
  Whittle.Support.AttractionGoal ∧
  Whittle.Support.ConditionalConcentrationGoal ∧
  Whittle.Support.BlockGoal ∧
  Whittle.Support.ZeroSlackNeighborhoodGoal :=
  ⟨Whittle.Proofs.fixedPoint,
    Whittle.Proofs.strictCut,
    Whittle.Proofs.priorityMean,
    Whittle.Proofs.lemma_2_3,
    Whittle.Proofs.attraction,
    Whittle.Proofs.conditionalConcentration,
    Whittle.Proofs.block,
    Whittle.Proofs.zeroSlackNeighborhood⟩

end Whittle.Proofs
