/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.MinimumSelection
public import Solutions.Proofs.ControlActions

/-! # Attainment, convexity and Borel decisions for Gaussian Bellman equations -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Metric
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {x y u v : V d}
    {ν β θ a b K L : ℝ} {g f : V d → ℝ}

theorem bell_minimum (h : C.Singular D) (hD : D.Stochastic)
    (hs : C.Strict D ν) (β : ℝ) (hθ : 0 ≤ θ)
    (hg : ValueLip g K) (hp : ∀ y ∈ tangent d, 0 ≤ g y) (hx : x ∈ tangent d) :
    ∃ m, IsLeast (C.bell D ν θ g x '' C.actions β x) m := by
  let F := C.bell D ν θ g x
  obtain ⟨a,ha,he⟩ := hs.coercive
  let r := F (C.w β x) / a
  have hr (u) (hu : u ∈ C.actions β x) (hle : F u ≤ F (C.w β x)) :
      u ∈ closedBall (0 : V d) r := by
    rw [mem_closedBall,dist_zero_right,show r = F (C.w β x) / a from rfl,
      le_div_iff₀ ha,mul_comm]
    exact ((he _ _ _ hu).1.trans (he _ _ _ hu).2).trans
      ((bell_lower h hD hθ hp hx ν u).trans hle)
  have hw := h.w_mem β x
  have hc := (isCompact_closedBall (0 : V d) r).inter_left (C.actions_closed β x)
  obtain ⟨u,hu,hmin⟩ := hc.exists_isMinOn ⟨_,hw,hr _ hw le_rfl⟩
    (C.bell_point D ν θ hg x).continuousOn
  refine ⟨_,⟨_,hu.1,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  rcases le_total (F v) (F (C.w β x)) with hle|hle
  · exact hmin ⟨hv,hr v hv hle⟩
  · exact (hmin ⟨hw,hr _ hw le_rfl⟩).trans hle

namespace Equation
variable (H : C.Equation D ν β θ g f)
include H

theorem le (hx : x ∈ tangent d) (hu : u ∈ C.actions β x) :
    f x ≤ C.bell D ν θ g x u := (H x hx).2 (Set.mem_image_of_mem _ hu)

theorem attained (hx : x ∈ tangent d) :
    ∃ u ∈ C.actions β x, C.bell D ν θ g x u = f x := (H x hx).1

theorem convex (h : C.Singular D) (hD : D.Stochastic) (hθ : 0 ≤ θ)
    (hg : ValueLip g K) (hc : ConvexOn ℝ (tangent d : Set (V d)) g) :
    ConvexOn ℝ (tangent d : Set (V d)) f := by
  refine ⟨hc.1,?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨u,hu,he⟩ := H.attained hx
  obtain ⟨v,hv,he'⟩ := H.attained hy
  rw [← he,← he']
  exact (H.le (hc.1 hx hy ha hb hab) (combine hu hv ha hb hab)).trans
    (bell_combine h hD hθ hg hc hx hy ha hb hab ν u v)

theorem selector (h : C.Singular D) (hD : D.Stochastic) (hθ : 0 ≤ θ)
    (hg : ValueLip g K) (hc : ConvexOn ℝ (tangent d : Set (V d)) g) (hf : ValueLip f L) :
    ∃ σ : Selector d, Measurable σ ∧ ∀ x ∈ tangent d,
      σ x ∈ C.actions β x ∧ C.bell D ν θ g x (σ x) = f x := by
  let s := {p : V d × V d | p.2 ∈ C.actions β p.1 ∧ C.bell D ν θ g p.1 p.2 = f p.1}
  have hs : IsClosed s := (C.closed_actions β).inter
    (isClosed_eq (C.bell_cont D ν θ hg) (hf.cont.comp continuous_fst))
  refine Decision.select_closed hs ?_ (fun _ hx => H.attained hx)
  intro x hx u hu v hv a b ha hb hab
  have hw := C.actions_convex β x hu.1 hv.1 ha hb hab
  refine ⟨hw,le_antisymm ?_ (H.le hx hw)⟩
  have he := bell_combine h hD hθ hg hc hx hx ha hb hab ν u v
  rw [← add_smul,hab,one_smul,hu.2,hv.2,← add_mul,hab,one_mul] at he
  exact he

end Equation

theorem Factors.smooth (hg : C.Factors D g) (h : C.Singular D) (hD : D.Stochastic)
    (hx : x ∈ tangent d) (hy : y ∈ tangent d) (hp : C.proj D x = C.proj D y) :
    C.smooth D g x = C.smooth D g y := by
  apply integral_congr_ae
  filter_upwards [(h.centered hD).2.1] with z hz
  exact hg.eq ((tangent d).add_mem hx hz) ((tangent d).add_mem hy hz) (by rw [map_add,map_add,hp])

def update (C : Cut d) (D : Arm d) (ν β θ : ℝ) (g : V d → ℝ) (x : V d) :=
  sInf (C.bell D ν θ g (C.proj D x) '' C.actions β (C.proj D x))

theorem update_eq (h : C.Singular D) (hD : D.Stochastic)
    (hs : C.Strict D ν) (β : ℝ) (hθ : 0 ≤ θ)
    (hg : ValueLip g K) (hp : ∀ y ∈ tangent d, 0 ≤ g y) (hf : C.Factors D g) :
    C.Equation D ν β θ g (C.update D ν β θ g) := by
  intro x hx
  obtain ⟨m,hm⟩ := bell_minimum h hD hs β hθ hg hp hx
  have he : C.bell D ν θ g (C.proj D x) = C.bell D ν θ g x := by
    funext u
    rw [bell,bell,hf.smooth h hD (C.drift_mem hD hx u)
      (C.drift_mem hD (C.proj_tangent D x) u) (C.proj_drift hD hx u)]
  rw [update,he,← C.actions_proj D hx β,hm.csInf_eq]
  exact hm

end Cut
end Whittle
