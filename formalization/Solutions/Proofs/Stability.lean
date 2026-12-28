/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.VectorBounds

/-! # Compact-simplex uniform attraction, convergence and Lyapunov stability -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

namespace Dynamics
variable {d : ℕ} {F : V d → V d} {p : V d}

def UniformTo (F : V d → V d) (p : V d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m, simplex m → ‖F^[n] m - p‖ < ε
def StableAt (F : V d → V d) (p : V d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m, simplex m → ‖m - p‖ < δ →
    ∀ n : ℕ, ‖F^[n] m - p‖ < ε
def HalfStep (F : V d → V d) (p : V d) : Prop :=
  ∃ h : ℕ, 0 < h ∧ ∀ m, simplex m → ‖F^[h] m - p‖ ≤ ‖m - p‖ / 2

theorem simplex_compact (d : ℕ) : IsCompact {x : V d | simplex x} := by
  apply (isCompact_closedBall (0 : V d) 1).of_isClosed_subset
  · simp only [simplex,Set.ofPred_and,Set.ofPred_forall]
    exact IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (coord_continuous i))
      (isClosed_eq (continuous_finsetSum _ (fun i _ => coord_continuous i)) continuous_const)
  · intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact simplex.norm_le hx

theorem iterate_simplex (h : ∀ x, simplex x → simplex (F x)) (n : ℕ) {x} (hx : simplex x) :
    simplex (F^[n] x) :=
  Set.MapsTo.iterate (s := {x | simplex x}) (show Set.MapsTo F _ _ from fun _ => h _) n hx

theorem UniformTo.stable (hu : UniformTo F p) (hp : simplex p) (he : F p = p)
    (hc : ContinuousOn F {m | simplex m}) (hs : ∀ m, simplex m → simplex (F m)) :
    StableAt F p := by
  intro ε hε
  obtain ⟨n₀,h₀⟩ := hu ε hε
  have hh : ∀ᶠ m in 𝓝[{m | simplex m}] p, ∀ n ∈ Set.Iio n₀, ‖F^[n] m - p‖ < ε := by
    refine (eventually_all_finite (Set.finite_Iio n₀)).mpr fun n _ => ?_
    have ht := (hc.iterate (fun _ => hs _) n).continuousWithinAt (x := p) hp
    rw [ContinuousWithinAt, Function.iterate_fixed he] at ht
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp ht ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hh)
  refine ⟨δ,hδ,fun m hm hd n => ?_⟩
  rcases lt_or_ge n n₀ with h|h
  · exact hh (by rwa [dist_eq_norm]) hm n h
  · exact h₀ n h m hm

theorem UniformTo.pointwise (hu : UniformTo F p) (m) (hm : simplex m) :
    Tendsto (fun n : ℕ => F^[n] m) atTop (𝓝 p) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n₀,h₀⟩ := hu ε hε
  filter_upwards [eventually_ge_atTop n₀] with n hn
  rw [dist_eq_norm]
  exact h₀ n hn m hm

theorem StableAt.uniform (hs : StableAt F p) (hc : Continuous F)
    (hm : ∀ m, simplex m → simplex (F m))
    (ht : ∀ m, simplex m → Tendsto (fun n : ℕ => F^[n] m) atTop (𝓝 p)) :
    UniformTo F p := by
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := hs ε hε
  by_contra! hn
  choose k hk x hx hbad using hn
  obtain ⟨y,hy,φ,hφ,hlim⟩ := (simplex_compact d).tendsto_subseq (x := x) hx
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (ht y hy) δ hδ).exists
  rw [dist_eq_norm] at hn
  have hu := (((hc.iterate n).continuousAt.tendsto.comp hlim).sub_const p).norm
  obtain ⟨j,hj,hl⟩ := ((hu.eventually_lt_const hn).and
    (hφ.tendsto_atTop.eventually (eventually_ge_atTop n))).exists
  have hkn := hl.trans (hk (φ j))
  have hh := hb _ (iterate_simplex hm n (hx (φ j))) hj (k (φ j)-n)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel hkn] at hh
  exact (hbad (φ j)).not_gt hh

end Dynamics
end Whittle
