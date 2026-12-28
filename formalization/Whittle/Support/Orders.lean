/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Rounding
public import Whittle.Family
public import Whittle.Printed
public import Whittle.Reset

/-! # Open obligations for the two- and three-state examples (§§1,6) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support

def ResetGoal : Prop :=
  Reset.arm.Uniform Reset.cut.q Reset.cut.p ∧ Reset.cut.Strict Reset.arm (1/2) ∧
  Reset.cut.Rank Reset.arm ∧
  (∀ b : Budget, ∀ ι : Initial 2 b, ∀ π, ∀ n, Reset.arm.meanReward π ι n ≤ Reset.arm.meanReward wip ι n) ∧
  TwoSided (fun b => b.alpha = Reset.cut.q) Budget.t Reset.arm.lossW ∧
  TwoSided (fun b => b.alpha = Reset.cut.q) Budget.t Reset.arm.lossOpt

def RayPriceGoal : Prop := ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  D.Uniform C.q C.p → ∀ ν ∈ C.prices D, ∀ ν' ∈ C.prices D, ∀ x ∈ tangent d,
    Summable (C.deterministicCosts D ν x) ∧ ∀ u ∈ C.actions 0 x,
      dot (C.cost D ν) u + C.DW D ν (C.drift D x u) - C.DW D ν x =
      dot (C.cost D ν') u + C.DW D ν' (C.drift D x u) - C.DW D ν' x

def PrintedGoal : Prop := (∀ transfer : Bool,
    let C := Printed.cut transfer
    let D := Printed.arm transfer
    let ν := Printed.middle transfer
    let x := vec ![-1,0,1]
    let u := vec ![0,1/2,1/2]
    let f := C.f D 0
    let y := C.drift D x u
    (∀ α ∈ Set.Icc (0:ℝ) 1, ∀ m m', simplex m → simplex m' →
      l1 (D.fluid α m - D.fluid α m') ≤ 56/100 * l1 (m-m')) ∧
    (6003/10000 < ∑ i ∈ Finset.range 3, C.wCost D ν 0 (f^[i] x)) ∧
    dot (C.cost D ν) u + (∑ i ∈ Finset.range 2, C.wCost D ν 0 (f^[i] y)) < 576/1000 ∧
    l1 (f^[2] y) < 366/10000 ∧ C.DW D ν (f^[2] y) < 161/10000) ∧
  ∀ B : ℕ → Budget, Tendsto (fun n => (B n).N) atTop atTop →
    (∀ n, (B n).alpha = 2/5) → Tendsto (fun n => (B n).beta (Printed.cut false).q) atTop atTop

namespace Boundary
open Family

def advantage (lam χ ν : ℝ) : ℝ :=
  -d0 lam / (1+a) - ν + d0 lam / (1+a) * (max (1-ν) 0 - 3/4 * max (-χ-ν) 0)

def FamilyDataGoal : Prop := ∀ lam χ : ℝ, parameters lam χ →
  let D := arm lam χ
  let z := fun m : V 3 => cut.q - m 0
  let F := D.fluid cut.q
  StrictAnti (advantage lam χ) ∧ advantage lam χ 0 = 0 ∧
    (∀ ν, let f : Rule 3 := fun i => decide (i ≠ 1 ∧ ν < D.r true i)
      ∀ w, ruleEquation D ν f w →
        D.charged ν w.2 1 true - D.charged ν w.2 1 false = advantage lam χ ν) ∧
    a*lam < 1 ∧ ∀ m, simplex m →
      (F m) 1 = (1 - F m 0)/4 ∧
      z (F (F m)) = -a * z (F m) - d0 lam * min (max (z (F m)) 0) (F m 1) ∧
      |z (F (F (F m)))| ≤ a*lam * |z (F m)|

def highDiff (z : ℝ) : V 3 := vec ![-z, z/4, 3*z/4]
def splitChange (z w : ℝ) : V 3 := vec ![0,z-w,w]
def totalSlack (χ : ℝ) {b : Budget} (h : Past 3 b) : ℝ :=
  (h.map fun z => ((counts z.1 0 - activeCounts z.1 z.2 0 : ℕ) : ℝ) +
    χ * activeCounts z.1 z.2 2).sum

/-- Sufficiency is a finite-horizon *slack* comparison, including the
arbitrary first split. At off-cut quotas do not identify this with stage reward. -/
def SufficiencyGoal : Prop := ∀ lam χ : ℝ, parameters lam χ →
  χ ≥ (lam-a)/(1-a*lam) →
  let D := arm lam χ
  let plus := (1 + a*χ)/(1-a^2)
  let minus := (χ + a)/(1-a^2)
  d0 lam * plus ≤ χ ∧ minus ≤ plus ∧ lam ≤ 1 ∧
  cut.cost D 0 = vec ![1,0,χ] ∧ ∀ (b : Budget) (ι : Initial 3 b) (π : Policy 3 b) (n : ℕ),
    D.expect wip ι n (fun h _ => totalSlack χ h) ≤ D.expect π ι n (fun h _ => totalSlack χ h)

def NecessityGoal : Prop := ∀ lam χ : ℝ, parameters lam χ →
  let D := arm lam χ
  ∀ z w : ℝ, 0 < w → w < z →
    let x := highDiff z
    let u := splitChange z w
    x ∈ tangent 3 ∧ u ∈ cut.actions 0 x ∧
    cut.f D 0 x = highDiff (-lam*z) ∧ (cut.f D 0)^[2] x = highDiff (a*lam*z) ∧
    cut.DW D 0 x = lam*z/(1-a*lam) ∧
    dot (cut.cost D 0) u + cut.DW D 0 (cut.drift D x u) - cut.DW D 0 x =
      χ*w - d0 lam * w / (1-a*lam) ∧
    (χ < (lam-a)/(1-a*lam) → cut.Improving D (1/2) x u)

end Boundary
/-- Prefix check (6.7). Use an explicit two-sided inverse. The unnormalized
Poisson solution and both sides of the advantage identity share the same bias. -/
def PrefixGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d), D.Stochastic → D.Recurrent → ∀ k : ℕ, k ≤ d →
    let f : Rule d := fun i => decide (i.val < k)
    let H := vec (fun i => bit (f i))
    let r := vec (fun i => D.r (f i) i)
    let P := D.transition f
    let L := 1 - P + Matrix.of (fun _ _ => (1:ℝ))
    ∃ Z : Mat d, L * Z = 1 ∧ Z * L = 1 ∧
      let p := linear Z.transpose (vec fun _ => 1)
      simplex p ∧ linear P.transpose p = p ∧
      ∀ ν : ℝ, let h := linear Z (r - ν • H)
        ∀ i, let b := D.row i true - D.row i false
          dot p (r - ν • H) + h i = D.charged ν h i (f i) ∧
          D.charged ν h i true - D.charged ν h i false =
            (D.r true i - D.r false i + dot b (linear Z r)) -
              ν * (1 + dot b (linear Z H))

namespace Boundary
open Family

def futureSlack (lam χ : ℝ) (f : ℕ → ℝ) (m l : Counts 3) : ℝ :=
  ((m 0 - l 0 : ℕ) : ℝ) + χ * l 2 +
    ∑ y : Draws m l, (arm lam χ).drawWeight y * f (destinations y 0)

def beforeSplit (lam χ : ℝ) (b : Budget) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (b.N-n+1),
    let m : Counts 3 := ![n,k,b.N-n-k]
    ((b.N-n).choose k : ℝ) * (1/4)^k * (3/4)^(b.N-n-k) *
      futureSlack lam χ f m (wCounts b m)

def differences (lower upper : ℝ) (b : Budget) (f : ℕ → ℝ) : Prop :=
  ∀ n < b.N, f (n+1) - f n ∈ Set.Icc lower upper

/-- The first comparison is averaged over the next split. The action
comparison holds separately for every observed split, including the first. -/
def FiniteHorizonStepGoal : Prop :=
  ∀ lam χ : ℝ, parameters lam χ → χ ≥ (lam-a)/(1-a*lam) →
    let plus := (1 + a*χ)/(1-a^2)
    let minus := (χ + a)/(1-a^2)
    splitGivenHigh (arm lam χ) 0 1 (1/4) ∧
    ∀ (b : Budget) f, differences (-minus) plus b f →
      differences (-minus) plus b (beforeSplit lam χ b f) ∧
      ∀ m l, Feasible b m l →
        futureSlack lam χ f m (wCounts b m) ≤ futureSlack lam χ f m l
end Boundary

end Support

end Whittle
