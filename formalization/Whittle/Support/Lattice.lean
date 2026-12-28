/-
Whittle singular equilibrium • Lean statement candidate
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Whittle.Support.Correction
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! # Open obligations for inversion before projection (Appendix B) -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace Whittle

namespace Support.Lattice
variable {d k : ℕ} (C : Cut d) (D : Arm d)

/-- The undirected output graph uses only threshold rows. -/
def adjacent (i j : State d) : Prop :=
  ∃ l, 0 < D.P (C.high l) l i ∧ 0 < D.P (C.high l) l j

structure Roots (d k : ℕ) where
  root : State d → State d
  vertex : State k → State d

namespace Roots
variable (R : Roots d k)

def coordinates (x : V d) : V k := vec fun j => x (R.vertex j)
def lift (z : V k) : V d :=
  ∑ j, z j • (e (R.vertex j) - e (R.root (R.vertex j)))

def Valid : Prop :=
  (∀ i, R.root (R.root i) = R.root i) ∧
  (∀ i j, R.root i = R.root j ↔ Relation.EqvGen (adjacent C D) i j) ∧
  Function.Injective R.vertex ∧ Set.range R.vertex = {i | R.root i ≠ i}

def density (φ : V k → ℝ) : Prop :=
  (∀ z, 0 < φ z) ∧ ContDiff ℝ ∞ φ ∧ Integrable φ ∧
  (C.noise D).map R.coordinates = volume.withDensity (fun z => ENNReal.ofReal (φ z))

def shift (b : Budget) (m l : Counts d) : V k :=
  -b.t • ∑ i, (groupSize m l i (C.high i) : ℝ) • R.coordinates (D.row i (C.high i))

def nodes (b : Budget) (m l : Counts d) : Set (V k) :=
  Set.range (fun n : State k → ℤ => R.shift C D b m l + b.t • vec (fun j => (n j : ℝ)))

end Roots

def CoordinatesGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D →
  ∃ k : ℕ, 0 < k ∧ ∃ R : Roots d k, R.Valid C D ∧
    (∀ z, R.coordinates (R.lift z) = z) ∧
    (∀ x, x ∈ LinearMap.range (linear (C.cov D)) ↔ R.lift (R.coordinates x) = x) ∧
    (∃ φ, R.density C D φ) ∧
    ∀ (b : Budget) m l, Feasible b m l →
      ∀ᵐ y ∂partLaw C D b m l false, R.lift (R.coordinates y) = y ∧
        R.coordinates y ∈ R.nodes C D b m l

def minus (x u : V d) : Mat d :=
  ∑ i, (x i - u i) • C.baseCov D i
def plus (u : V d) : Mat d :=
  ∑ i, u i • catCov (D.row i (!C.high i))

/-- Pull the coordinate density back to the ambient space before contracting
with the original tensors. The odd derivative has a minus sign here. -/
def firstDensity (R : Roots d k) (φ : V k → ℝ) (x u : V d) (z : V k) : ℝ :=
  let g := φ ∘ R.coordinates
  contract2 (minus C D x u) g (R.lift z) / 2 - contract3 (C.third D) g (R.lift z) / 6

abbrev Coefficients (k : ℕ) := (j : Fin 7) → (Fin j.val → State k) → ℝ
def secondDensity (φ : V k → ℝ) (a : Coefficients k) (z : V k) : ℝ :=
  ∑ j, ∑ w, a j w * iteratedFDeriv ℝ j.val φ z (fun l => e (w l))

/-- (B.1) is uniform in the translated node. There is one coefficient array
per allocation, chosen before ranging over all nodes, including impossible ones. -/
def InversionGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d), D.Standard → C.Singular D → C.Rank D →
    ∀ (k : ℕ) (R : Roots d k), R.Valid C D → ∀ φ, R.density C D φ →
    ∃ (ε M : ℝ) (s : ℕ), 0 < ε ∧ 0 < M ∧ ∀ (b : Budget) m l, Feasible b m l →
      let x := C.X b m
      let u := C.U b m l
      let Λ := size x u
      let ρ := (partLaw C D b m l false).map R.coordinates
      b.t * Λ ≤ ε → ∃ a : Coefficients k,
        (∀ j w, |a j w| ≤ M * Λ^s) ∧ ∀ z ∈ R.nodes C D b m l,
        |ρ.real {z} / b.t^k - φ z - b.t * firstDensity C D R φ x u z -
          b.t^2 * secondDensity φ a z| ≤ M * b.t^3 * Λ^s

/-- (B.2) uses an actual bounded-variation representative of the derivative. -/
def MidpointGoal : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ f g : ℝ → ℝ,
    (∀ a b, AbsolutelyContinuousOnInterval f a b) → Integrable f →
    (∀ᵐ x, HasDerivAt f (g x) x) → BoundedVariationOn g Set.univ →
    ∀ a t : ℝ, 0 < t → Summable (fun j : ℤ => f (a + t*j)) ∧
      |t * (∑' j : ℤ, f (a + t*j)) - ∫ x, f x| ≤ M * t^2 * (eVariationOn g Set.univ).toReal

def keptTerm (h : V d → ℝ) (x u m : V d) : ℝ :=
  let g := C.projectedSmooth D h
  contract2 (minus C D x u) g m / 2 + contract3 (C.third D) g m / 6

/-- The sign on the cubic term changes when differentiating in the shift.
The changed part is integrated only after smoothing the unchanged part. -/
def AddChangesGoal : Prop :=
  ∀ (d : ℕ) (D : Arm d) (C : Cut d) ν i, BranchData C D ν i →
    ∀ R : ℝ, 0 < R → ∃ (ε M : ℝ) (s : ℕ), 0 < ε ∧ 0 < M ∧
    ∀ (b : Budget), window C.q R b → ∀ m l, Feasible b m l →
      let x := C.X b m
      let u := C.U b m l
      let Λ := size x u
      let h := C.bias D ν (b.beta C.q) i
      let g := C.projectedSmooth D h
      let t := b.t
      let y := C.drift D x u
      let ρ := partLaw C D b m l true
      t * Λ ≤ ε →
        C.dotCov D x u = minus C D x u + plus C D u ∧
        (∀ a ∈ tangent d,
          |(∫ z, h (a + z) ∂partLaw C D b m l false) - g a - t * keptTerm C D h x u a| ≤
            M * t^2 * (1 + ‖a‖) * Λ^s) ∧
        (∀ j k l, |∫ z, z j * z k * z l ∂ρ| ≤ M * t^2 * Λ) ∧
        |(∫ z, g (y + z) ∂ρ) - g y - t * contract2 (plus C D u) g y / 2| ≤ M * t^2 * Λ^s ∧
        |(∫ z, keptTerm C D h x u (y + z) ∂ρ) - keptTerm C D h x u y| ≤ M * t * Λ^s

end Support.Lattice

end Whittle
