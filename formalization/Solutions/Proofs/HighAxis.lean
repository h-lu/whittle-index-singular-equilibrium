/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.HighConvex

/-! # Restriction of the smoothed bias to the visible high direction -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Coins
open scoped ContDiff
namespace Variance
variable {ν : ℝ} {x : V 4}

def axis : V 4 := cut.proj arm (sectionPoint 1 0)

theorem axis_visible : axis ∈ cut.visible arm := cut.proj_mem arm _
theorem axis_tangent : axis ∈ tangent 4 := Cut.visible_mem axis_visible
theorem axis_one : axis 0 = 1 := high_proj (section_mem 1 0)
theorem axis_ne : axis ≠ 0 := by
  intro he
  have h := axis_one
  rw [he] at h
  exact zero_ne_one h

theorem axis_eta : dot eta axis = 0 := (eta_proj (section_mem 1 0)).trans (section_eta 1 0)

theorem proj_axis (hx : x ∈ tangent 4) (hy : dot eta x = 0) :
    cut.proj arm x = x 0 • axis := by
  have hi : x - x 0 • axis ∈ cut.invisible arm := by
    rw [invisible ((tangent 4).sub_mem hx ((tangent 4).smul_mem _ axis_tangent))]
    simp [coord,dot_sub,dot_smul,hy,axis_eta,axis_one]
  have he := Cut.proj_zero hi
  rw [map_sub,map_smul,Cut.proj_self axis_visible] at he
  exact sub_eq_zero.mp he

theorem data (hν : ν ∈ Set.Ioo (0:ℝ) 1) :
    BranchData cut arm ν .optimum := ⟨standard,singular,rank,strict ν hν⟩

abbrev projected (ν β : ℝ) := cut.projectedSmooth arm (cut.v arm ν β)

theorem projected_diff (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) :
    ContDiff ℝ ∞ (projected ν β) := (data hν).bias_smooth β

theorem projected_axis (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β m : ℝ) :
    projected ν β (m • axis) = smoothHigh β m - ν*m - potential ν β 0 := by
  have ht := (tangent 4).smul_mem m axis_tangent
  have hy : dot eta (m • axis) = 0 := by rw [dot_smul,axis_eta,mul_zero]
  have he : projected ν β (m • axis) = cut.smooth arm (cut.v arm ν β) (m • axis) :=
    ((data hν).smooth_info β _ ht).2.1
  rw [he,mean_high hν β ht,smooth_potential hy,PiLp.smul_apply,smul_eq_mul,axis_one,mul_one]

theorem high_diff (β : ℝ) : ContDiff ℝ ∞ (smoothHigh β) := by
  have he : smoothHigh β = fun m => projected (1/2) β (m • axis) +
      potential (1/2) β 0 + (1/2)*m := by
    ext m
    rw [projected_axis half_price,sub_add_cancel,sub_add_cancel]
  rw [he]
  have hd := projected_diff half_price β
  fun_prop

theorem axis_deriv (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β : ℝ) :
    deriv (fun m : ℝ => projected ν β (m • axis)) =
      fun m => deriv (smoothHigh β) m - ν := by
  simp_rw [projected_axis hν]
  ext m
  rw [deriv_sub_const]
  have hh := ((high_diff β).differentiable (by simp) m).hasDerivAt
  simpa only [mul_one,Pi.sub_def] using (hh.sub ((hasDerivAt_id' m).const_mul ν)).deriv

theorem axis_second (hν : ν ∈ Set.Ioo (0:ℝ) 1) (β m : ℝ) :
    diagonal 2 (projected ν β) (m • axis) axis = deriv (deriv (smoothHigh β)) m := by
  have he := derivative_line (projected_diff hν β) 0 axis 2 m
  simp only [zero_add,show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ (n := 1),iteratedDeriv_one,
    axis_deriv hν,deriv_sub_const] at he
  exact he.symm

end Variance
end Whittle
