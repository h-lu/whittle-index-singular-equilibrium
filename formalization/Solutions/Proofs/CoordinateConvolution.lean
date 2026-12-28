/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ShiftedDerivatives

/-! # Directional derivatives of the Gaussian convolution on the actual noise range -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Support.Lattice.Roots.Valid
variable {d k : ℕ} {C : Cut d} {D : Arm d} {ν β B : ℝ} {i : Branch} {a : V d}
    {S : Roots d k} {φ : V k → ℝ}
    (hS : S.Valid C D) (H : BranchData C D ν i) (hφ : S.density C D φ)
include hS H hφ

theorem convolve (ha : a ∈ tangent d) (β : ℝ) :
    C.projectedSmooth D (C.bias D ν β i) a =
      ∫ z, φ z * shifted S (C.bias D ν β i) a z := by
  let g := shifted S (C.bias D ν β i) a
  have hg : Continuous g := shifted_cont S ha H β
  have he : C.projectedSmooth D (C.bias D ν β i) a =
      ∫ z, g z ∂(C.noise D).map S.coordinates := by
    rw [(H.bias_factor β).projected_eq H.2.1 H.1.1 ha,Cut.smooth,
      integral_map S.read_meas.aemeasurable hg.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [H.2.1.noise_range H.1.1] with y hy
    dsimp only [g,shifted]
    rw [write_apply,(hS.in_range H.1 H.2.1 y).mp hy]
  rw [he,hφ.2.2.2,integral_withDensity_eq_integral_toReal_smul
    hφ.2.1.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _]
  exact integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [ENNReal.toReal_ofReal (hφ.1 z).le]; rfl)

theorem convolve_line (ha : a ∈ tangent d) (β : ℝ) (w : V k) (t : ℝ) :
    C.projectedSmooth D (C.bias D ν β i) (a+t • S.writeMap w) =
      ∫ z, φ (z+t • (-w))*shifted S (C.bias D ν β i) a z := by
  rw [hS.convolve H hφ ((tangent d).add_mem ha ((tangent d).smul_mem t (S.write_tangent w))),
    ← integral_add_right_eq_self
      (fun z => φ (z+t • (-w))*shifted S (C.bias D ν β i) a z) (t • w)]
  apply integral_congr_ae
  filter_upwards with z
  rw [smul_neg,← sub_eq_add_neg,add_sub_cancel_right,shifted,shifted,map_add,map_smul,
    add_comm (S.writeMap z),add_assoc]

theorem convolve_deriv (ha : a ∈ tangent d) (hg : Test (shifted S (C.bias D ν β i) a) B)
    (n : ℕ) (w : V k) :
    (∫ z, diagonal n φ z w * shifted S (C.bias D ν β i) a z) =
      (-1:ℝ)^n * diagonal n (C.projectedSmooth D (C.bias D ν β i)) a (S.writeMap w) := by
  have he := hg.line_jet (hS.rapid H.1 H.2.1 hφ) w n 0
  have hx (t : ℝ) : C.projectedSmooth D (C.bias D ν β i) (a+t • S.writeMap (-w)) =
      ∫ z, φ (z+t • w)*shifted S (C.bias D ν β i) a z := by
    simpa only [neg_neg] using hS.convolve_line H hφ ha β (-w) t
  rw [← funext hx,derivative_line (H.bias_smooth β),map_neg,
    show -S.writeMap w = (-1:ℝ) • S.writeMap w by simp,diagonal_smul] at he
  simpa only [zero_smul,add_zero] using he.symm

end Support.Lattice.Roots.Valid
end Whittle
