/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Recession
public import Whittle.Support.Projected

/-! # Detecting nontrivial quota directions by midpoint gaps -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {d : ℕ} {g : V d → ℝ} {v x : V d}

def midGap (g : V d → ℝ) (v x : V d) := g (x+v) + g (x-v) - 2*g x

theorem midGap_cont (hg : Continuous g) (v : V d) : Continuous (midGap g v) := by
  unfold midGap
  fun_prop

theorem midGap_nonneg (hc : ConvexOn ℝ (tangent d : Set (V d)) g)
    (hv : v ∈ tangent d) (hx : x ∈ tangent d) : 0 ≤ midGap g v x := by
  have ht := hc.2 ((tangent d).add_mem hx hv) ((tangent d).sub_mem hx hv)
    (show 0 ≤ (1:ℝ)/2 by norm_num) (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)
  rw [show (1/2:ℝ) • (x+v)+(1/2:ℝ) • (x-v) = x by module,smul_eq_mul,smul_eq_mul] at ht
  unfold midGap
  linarith

theorem midGap_linear (hz : g 0 = 0) (hv : v ∈ tangent d)
    (hh : ∀ x ∈ tangent d, midGap g v x = 0) (n : ℕ) : g ((n:ℝ) • v) = n * g v := by
  have hp (j : ℕ) : g ((j:ℝ) • v + v) = g ((j:ℝ) • v) + g v := by
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      have h := hh _ ((tangent d).smul_mem ((j:ℝ)+1) hv)
      rw [midGap,add_smul,one_smul,add_sub_cancel_right] at h
      rw [Nat.cast_succ,add_smul,one_smul]
      linarith
  induction n with
  | zero => simp [hz]
  | succ n ih => rw [Nat.cast_succ,add_smul,one_smul,hp,ih,add_mul,one_mul]

namespace Cut
variable {C : Cut d} {D : Arm d} {ν β K J : ℝ}

theorem Factors.midGap (hg : C.Factors D g) (hv : v ∈ tangent d) :
    C.Factors D (midGap g v) := by
  intro x hx
  have hy := C.proj_tangent D x
  unfold Whittle.midGap
  rw [hg.eq ((tangent d).add_mem hx hv) ((tangent d).add_mem hy hv)
        (by rw [map_add,map_add,proj_proj]),
      hg.eq ((tangent d).sub_mem hx hv) ((tangent d).sub_mem hy hv)
        (by rw [map_sub,map_sub,proj_proj]),hg x hx]

theorem Candidate.nonflat (H : C.Candidate D ν β K J g)
    (hS : D.Standard) (hs : C.Strict D ν) (hv : v ∈ tangent d)
    (hh : ∀ x ∈ tangent d, midGap g v x = 0) : C.proj D v = 0 := by
  apply proj_zero
  refine H.slope_invisible hS hs hv ((H.ray_lower ((tangent d).neg_mem hv)).mono ?_)
  intro n
  have hh' (x) (hx : x ∈ tangent d) : midGap g (-v) x = 0 := by
    rw [midGap,sub_neg_eq_add,← sub_eq_add_neg,add_comm (g _)]
    exact hh x hx
  have hz := hh 0 (tangent d).zero_mem
  rw [midGap,zero_add,zero_sub,H.normal.zero,mul_zero,sub_zero] at hz
  rw [midGap_linear H.normal.zero hv hh,midGap_linear H.normal.zero ((tangent d).neg_mem hv) hh']
  linarith [congrArg ((n:ℝ)*·) hz]

theorem Singular.of_noise_zero (h : C.Singular D) (hD : D.Stochastic) (hr : C.Rank D)
    (hg : Continuous g) (hf : C.Factors D g) (hx : x ∈ tangent d)
    (ha : ∀ᵐ z ∂C.noise D, g (x+z) = 0) (y : V d) (hy : y ∈ tangent d) : g y = 0 := by
  obtain ⟨u,hu⟩ := hr _ (C.proj_mem D (y-x))
  let z := linear (C.cov D) u
  have he : g y = g (x+z) :=
    hf.eq hy ((tangent d).add_mem hx (C.cov_mem hD u))
      (by rw [map_add,show C.proj D z = _ from hu,map_sub]; abel)
  rw [he]
  by_contra hn
  have ho : IsOpen {a | g (x+a) ≠ 0} :=
    isOpen_ne_fun (hg.comp (continuous_const.add continuous_id)) continuous_const
  obtain ⟨r,hr',hb⟩ := Metric.isOpen_iff.mp ho z hn
  have hp : 0 < C.noise D (Metric.ball z r) :=
    gaussian_ball (h.cov_psd hD) z ⟨u,rfl⟩ r hr'
  exact hp.ne' (measure_mono_null hb (ae_iff.mp ha))

end Cut
end Whittle
