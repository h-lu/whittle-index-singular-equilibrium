/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Statements.Calibrations
public import Whittle.Statements.Family
public import Whittle.Statements.Optimal
public import Whittle.Statements.Pointwise
public import Whittle.Statements.Ray
public import Whittle.Statements.Reset
public import Whittle.Statements.SecondOrder
public import Whittle.Statements.Stationary
public import Whittle.Statements.Uniform
public import Whittle.Statements.Variance
public import Whittle.Support.Finite
public import Whittle.Support.Single
public import Whittle.Support.Fluid
public import Whittle.Support.Logarithmic
public import Whittle.Support.CutAnalysis
public import Whittle.Support.Sampling
public import Whittle.Support.Stationary
public import Whittle.Support.Average
public import Whittle.Support.Rounding
public import Whittle.Support.Orders
public import Whittle.Support.Projected
public import Whittle.Support.Correction
public import Whittle.Support.Lattice
public import Whittle.Support.Transfer
public import Whittle.Support.Coins

/-! # Whittle statement inventory

These two conjunctions are proposition values for readback and export only.
Neither asserts its truth. No paired skeleton is imported into this root.
-/

@[expose] public section
set_option autoImplicit false
namespace Whittle

def paperStatements : Prop :=
  claim_6_2 ∧
  claim_6_3 ∧
  claim_5_1 ∧
  claim_3_1 ∧
  claim_6_1 ∧
  claim_reset ∧
  claim_7_1 ∧
  claim_4_1 ∧
  claim_2_4 ∧
  claim_8_1

def supportObligations : Prop :=
  Support.PathLawGoal ∧
  Support.BehavioralGoal ∧
  Support.CountReductionGoal ∧
  Support.PriorityLawGoal ∧
  Support.StationaryTransferGoal ∧
  Support.FiniteMDPGoal ∧
  Support.RealizeOccupationGoal ∧
  Support.CountLimitsGoal ∧
  Support.QuotaGoal ∧
  Support.RecurrenceGoal ∧
  Support.BellmanGoal ∧
  Support.ChargedGainGoal ∧
  Support.RowChangeGoal ∧
  Support.IndexGoal ∧
  Support.RelaxedRealizationGoal ∧
  Support.OccupationLimitGoal ∧
  Support.RelaxationGoal ∧
  Support.ConditionalSplitGoal ∧
  Support.FixedPointGoal ∧
  Support.StrictCutGoal ∧
  Support.PriorityMeanGoal ∧
  Support.Lemma_2_3 ∧
  Support.AttractionGoal ∧
  Support.ConditionalConcentrationGoal ∧
  Support.BlockGoal ∧
  Support.ZeroSlackNeighborhoodGoal ∧
  Support.Logarithmic.PriceWitnessGoal ∧
  Support.Logarithmic.OrbitGoal ∧
  Support.Logarithmic.SplitGoal ∧
  Support.Logarithmic.ForcingGoal ∧
  Support.Logarithmic.Lemma_3_2 ∧
  Support.Logarithmic.ExcursionComparisonGoal ∧
  Support.Logarithmic.AlternativeGoal ∧
  Support.Logarithmic.JordanGoal ∧
  Support.Logarithmic.EntryGoal ∧
  Support.StableMatrixGoal ∧
  Support.PriceGoal ∧
  Support.QuotaShiftGoal ∧
  Support.IntegerActionsGoal ∧
  Support.LocalPriorityGoal ∧
  Support.OccupationSlackGoal ∧
  Support.ConditionalNoiseGoal ∧
  Support.Lemma_4_3 ∧
  Support.BinomialGoal ∧
  Support.CategoricalGoal ∧
  Support.QuotientGoal ∧
  Support.GramianGoal ∧
  Support.GaussianPathGoal ∧
  Support.CommonComponentGoal ∧
  Support.Lemma_4_2 ∧
  Support.LawContinuityGoal ∧
  Support.Lemma_4_4 ∧
  Support.PriceIndependenceGoal ∧
  Support.HingeGoal ∧
  Support.ExtensionGoal ∧
  Support.CausalRepresentationGoal ∧
  Support.TrackingGoal ∧
  Support.DiscountedGoal ∧
  Support.Lemma_5_2 ∧
  Support.DriftGoal ∧
  Support.EndpointObstructionGoal ∧
  Support.SignedDriftGoal ∧
  Support.FiniteLowerGoal ∧
  Support.IntegerRoundingGoal ∧
  Support.TableRealizationGoal ∧
  Support.ReturnTailGoal ∧
  Support.EpochGoal ∧
  Support.ResetGoal ∧
  Support.RayPriceGoal ∧
  Support.PrintedGoal ∧
  Support.Boundary.FamilyDataGoal ∧
  Support.Boundary.SufficiencyGoal ∧
  Support.Boundary.NecessityGoal ∧
  Support.PrefixGoal ∧
  Support.Boundary.FiniteHorizonStepGoal ∧
  Support.Lemma_7_2 ∧
  Support.HoffmanGoal ∧
  Support.FaceGoal ∧
  Support.CurvatureGoal ∧
  Support.Lemma_7_3 ∧
  Support.OneStepGoal ∧
  Support.RowGoal ∧
  Support.LiftingGoal ∧
  Support.SecondPoissonGoal ∧
  Support.RegressionGoal ∧
  Support.SecondSamplingGoal ∧
  Support.Lattice.CoordinatesGoal ∧
  Support.Lattice.InversionGoal ∧
  Support.Lattice.MidpointGoal ∧
  Support.Lattice.AddChangesGoal ∧
  Support.ResidualGoal ∧
  Support.OptimalTailsGoal ∧
  Support.EqualityGoal ∧
  Support.LocalExpansionGoal ∧
  Support.Coins.VarianceDataGoal ∧
  Support.Coins.Lemma_8_2 ∧
  Support.Coins.AuxiliaryComparisonGoal ∧
  Support.Coins.OrderGoal ∧
  Support.Coins.ScalarGoal ∧
  Support.Coins.ExchangeGoal ∧
  Support.Coins.CoinDifferenceGoal

end Whittle
