/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FullNoise
public import Solutions.Proofs.Projection
public import Solutions.Proofs.BoundedLift

/-! # A square-root bound for positive increments in the normal source -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open MatrixOrder Support Whittle.Fourier
variable {d : ℕ} {S : Mat d}

theorem linear_one (x : V d) : linear (1 : Mat d) x = x := by
  ext i
  simp [linear_apply,Matrix.one_apply,ite_mul]

theorem sqrt_psd (S : Mat d) : (CFC.sqrt S).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)

theorem linear_sqrt_sq (hs : S.PosSemidef) (z : V d) :
    linear (CFC.sqrt S) (linear (CFC.sqrt S) z) = linear S z := by
  rw [← linear_mul,CFC.sqrt_mul_sqrt_self _ hs.nonneg]

theorem quad_root (hs : S.PosSemidef) (z : V d) :
    dot (linear (CFC.sqrt S) z) (linear (CFC.sqrt S) z) = quad S z := by
  rw [psd_symm (sqrt_psd _),linear_sqrt_sq hs,quad]

theorem positive_update (hs : S.PosSemidef) (z : V d) :
    ‖linear (CFC.sqrt (1+S)) z - z‖ ≤ ‖linear S z‖ := by
  let T := linear (CFC.sqrt (1+S))
  let y := T z - z
  have ht : T y + y = linear S z := by
    unfold y T
    rw [map_sub,linear_sqrt_sq (Matrix.PosSemidef.one.add hs),linear_add,linear_one]
    abel
  have hp : 0 ≤ ⟪T y,y⟫ := by
    rw [real_inner_comm,← dot_inner]
    exact psd_quad (sqrt_psd _) y
  change ‖y‖ ≤ _
  rw [← ht,← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0),
    norm_add_sq_real]
  linarith [sq_nonneg ‖T y‖]

namespace Trial
variable {C : Cut d} {D : Arm d}

def root (C : Cut d) (D : Arm d) := linear (CFC.sqrt (C.cov D))

theorem shifted_law (C : Cut d) (D : Arm d) {T A : Mat d}
    (ht : T.PosSemidef) (ha : A.PosSemidef)
    (he : ∀ x, quad T (root C D (C.proj D x)) = quad A (C.proj D x)) :
    (stdGaussian (V d)).map (fun z => C.proj D (root C D (linear (CFC.sqrt T) z))) =
      (multivariateGaussian 0 A).map (C.proj D) := by
  let r := root C D
  have hm := r.continuous_of_finiteDimensional.measurable
  have hp := (C.proj D).continuous.measurable
  rw [show (fun z => C.proj D (root C D (linear (CFC.sqrt T) z))) =
    ((C.proj D) ∘ r) ∘ linear (CFC.sqrt T) from rfl,
    ← Measure.map_map (hp.comp hm) (linear _).continuous_of_finiteDimensional.measurable,
    ← gaussian_map]
  apply Measure.ext_of_charFun
  funext x
  rw [cf_map (hp.comp hm),cf_map hp]
  have hi (y : V d) : phase x (C.proj D (r y)) = phase (r (C.proj D x)) y := by
    unfold r root
    rw [phase,phase,← C.proj_dot D,psd_symm (sqrt_psd _) (C.proj D x)]
  have hj (y : V d) : phase x (C.proj D y) = phase (C.proj D x) y := by
    rw [phase,phase,C.proj_dot]
  simp only [Function.comp_apply,hi,hj]
  rw [← cf,← cf,gaussian_cf ht,gaussian_cf ha,he]

end Trial
end Whittle
