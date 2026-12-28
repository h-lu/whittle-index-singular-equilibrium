/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle
public import Solutions.Calibrations
public import Solutions.Family
public import Solutions.Optimal
public import Solutions.Pointwise
public import Solutions.Proofs.Charged
public import Solutions.Proofs.OccupationPolicy
public import Solutions.Proofs.Realization
public import Solutions.Proofs.ResetSupport
public import Solutions.Ray
public import Solutions.Reset
public import Solutions.SecondOrder
public import Solutions.Stationary
public import Solutions.Uniform
public import Solutions.Variance

/-! # A downstream check of the two frozen conjunctions
This module is outside every target proof and imports no Challenges.
-/

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Whittle.Proofs

theorem allStatements : Whittle.paperStatements :=
  ⟨Whittle.theorem_6_2,
    Whittle.theorem_6_3,
    Whittle.theorem_5_1,
    Whittle.theorem_3_1,
    Whittle.theorem_6_1,
    Whittle.theorem_reset,
    Whittle.theorem_7_1,
    Whittle.theorem_4_1,
    Whittle.theorem_2_4,
    Whittle.theorem_8_1⟩

theorem allSupport : Whittle.supportObligations :=
  ⟨Whittle.Proofs.pathLaw,
    Whittle.Proofs.behavioral,
    Whittle.Proofs.countReduction,
    Whittle.Proofs.priorityLaw,
    Whittle.Proofs.stationaryTransfer,
    Whittle.Proofs.finiteMDP,
    Whittle.Proofs.realizeOccupation,
    Whittle.Proofs.countLimits,
    Whittle.Proofs.quota,
    Whittle.Proofs.recurrence,
    Whittle.Proofs.bellman,
    Whittle.Proofs.chargedGain,
    Whittle.Proofs.rowChange,
    Whittle.Proofs.index,
    Whittle.Proofs.relaxedRealization,
    Whittle.Proofs.occupationLimit,
    Whittle.Proofs.relaxation,
    Whittle.Proofs.conditionalSplit,
    Whittle.Proofs.fixedPoint,
    Whittle.Proofs.strictCut,
    Whittle.Proofs.priorityMean,
    Whittle.Proofs.lemma_2_3,
    Whittle.Proofs.attraction,
    Whittle.Proofs.conditionalConcentration,
    Whittle.Proofs.block,
    Whittle.Proofs.zeroSlackNeighborhood,
    Whittle.Proofs.priceWitness,
    Whittle.Proofs.orbit,
    Whittle.Proofs.split,
    Whittle.Proofs.forcing,
    Whittle.Proofs.lemma_3_2,
    Whittle.Proofs.excursionComparison,
    Whittle.Proofs.alternative,
    Whittle.Proofs.jordan,
    Whittle.Proofs.entry,
    Whittle.Proofs.stableMatrix,
    Whittle.Proofs.price,
    Whittle.Proofs.quotaShift,
    Whittle.Proofs.integerActions,
    Whittle.Proofs.localPriority,
    Whittle.Proofs.occupationSlack,
    Whittle.Proofs.conditionalNoise,
    Whittle.Proofs.normalCoupling,
    Whittle.Proofs.binomial,
    Whittle.Proofs.categorical,
    Whittle.Proofs.quotient,
    Whittle.Proofs.gramian,
    Whittle.Proofs.gaussianPath,
    Whittle.Proofs.commonComponent,
    Whittle.Proofs.lemma_4_2,
    Whittle.Proofs.lawContinuity,
    Whittle.Proofs.poisson,
    Whittle.Proofs.priceIndependence,
    Whittle.Proofs.hinge,
    Whittle.Proofs.extension,
    Whittle.Proofs.causalRepresentation,
    Whittle.Proofs.tracking,
    Whittle.Proofs.discounted,
    Whittle.Proofs.biasBounds,
    Whittle.Proofs.drift,
    Whittle.Proofs.endpoint,
    Whittle.Proofs.signedDrift,
    Whittle.Proofs.finiteLower,
    Whittle.Proofs.integerRounding,
    Whittle.Proofs.tableRealization,
    Whittle.Proofs.returnTail,
    Whittle.Proofs.epoch,
    Whittle.Proofs.reset,
    Whittle.Proofs.rayPrice,
    Whittle.Proofs.printed,
    Whittle.Proofs.familyData,
    Whittle.Proofs.sufficiency,
    Whittle.Proofs.necessity,
    Whittle.Proofs.prefix,
    Whittle.Proofs.finiteHorizonStep,
    Whittle.Proofs.projected,
    Whittle.Proofs.hoffman,
    Whittle.Proofs.face,
    Whittle.Proofs.curvature,
    Whittle.Proofs.faceGrowth,
    Whittle.Proofs.oneStep,
    Whittle.Proofs.rows,
    Whittle.Proofs.lifting,
    Whittle.Proofs.secondPoisson,
    Whittle.Proofs.regression,
    Whittle.Proofs.secondSampling,
    Whittle.Proofs.coordinates,
    Whittle.Proofs.inversion,
    Whittle.Proofs.midpoint,
    Whittle.Proofs.addChanges,
    Whittle.Proofs.residual,
    Whittle.Proofs.optimalTails,
    Whittle.Proofs.equality,
    Whittle.Proofs.localExpansion,
    Whittle.Proofs.varianceData,
    Whittle.Proofs.auxiliaryBias,
    Whittle.Proofs.auxiliaryComparison,
    Whittle.Proofs.order,
    Whittle.Proofs.scalar,
    Whittle.Proofs.exchange,
    Whittle.Proofs.coinDifference⟩

end Whittle.Proofs

#print axioms Whittle.Proofs.allStatements
#print axioms Whittle.Proofs.allSupport
