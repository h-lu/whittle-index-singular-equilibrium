/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.LatticeInversion
public import Solutions.Proofs.Midpoint
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # Cells and nodes on an arbitrary translate of the count lattice -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support.Lattice.Grid
variable {k : ℕ} {a z w : V k} {t : ℝ}

abbrev Index (k : ℕ) := State k → ℤ

def node (a : V k) (t : ℝ) (n : Index k) := a+t • integerVec n

theorem node_apply (a : V k) (t : ℝ) (n : Index k) (i) : node a t n i = a i+t*n i := by
  simp [node,integerVec]

theorem node_add (a : V k) (t : ℝ) (n m : Index k) :
    node a t (n+m) = node a t n + t • integerVec m := by
  ext i
  simp [node,integerVec,mul_add,add_assoc]

theorem node_neg (a : V k) (t : ℝ) (n : Index k) : node (-a) t (-n) = -node a t n := by
  ext i
  simp [node_apply,add_comm]

theorem node_inj (a : V k) (ht : 0 < t) : Function.Injective (node a t) := by
  intro n m h
  funext i
  have he := congrArg (fun z : V k => z i) h
  simp only [node_apply,add_right_inj,mul_right_inj' ht.ne'] at he
  exact_mod_cast he

def cell (z : V k) (t : ℝ) : Set (V k) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Set.Ioc (z i-t/2) (z i+t/2))

theorem cell_mem : w ∈ cell z t ↔ ∀ i, z i-t/2 < w i ∧ w i ≤ z i+t/2 := by
  simp [cell,Set.mem_pi,Set.mem_Ioc]

theorem cell_shift : z+w ∈ cell z t ↔ w ∈ cell 0 t := by
  rw [cell_mem,cell_mem]
  simp only [PiLp.add_apply,PiLp.zero_apply]
  exact forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith

theorem cell_meas (z : V k) (t : ℝ) : MeasurableSet (cell z t) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)).preimage (PiLp.continuous_ofLp 2 _).measurable

theorem cell_vol (z : V k) (t : ℝ) : volume (cell z t) = ENNReal.ofReal t ^ k := by
  rw [cell,(PiLp.volume_preserving_ofLp (State k)).measure_preimage
    (MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)).nullMeasurableSet]
  rw [show (volume : Measure (State k → ℝ)) = Measure.pi (fun _ => volume) from rfl,Measure.pi_pi]
  simp only [Real.volume_Ioc,show ∀ x : ℝ, x+t/2-(x-t/2) = t by intro; ring,
    prod_const,card_univ,Fintype.card_fin]

theorem cell_finite (z : V k) (t : ℝ) : IsFiniteMeasure (volume.restrict (cell z t)) := by
  constructor
  rw [Measure.restrict_apply_univ,cell_vol]
  finiteness

theorem cell_real (z : V k) (ht : 0 < t) : volume.real (cell z t) = t^k := by
  rw [Measure.real,cell_vol,ENNReal.toReal_pow,ENNReal.toReal_ofReal ht.le]

theorem cell_coord (hw : w ∈ cell 0 t) (i) : |w i| ≤ t := by
  have hi := cell_mem.mp hw i
  rw [PiLp.zero_apply] at hi
  rw [abs_le]
  constructor <;> linarith

theorem cell_norm (hw : w ∈ cell 0 t) : ‖w‖ ≤ k*t := by
  conv_lhs => rw [← coord_synthesis w]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => t) fun i _ => ?_).trans_eq ?_)
  · rw [norm_smul,norm_e,mul_one,Real.norm_eq_abs]
    exact cell_coord hw i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end Support.Lattice.Grid
end Whittle
