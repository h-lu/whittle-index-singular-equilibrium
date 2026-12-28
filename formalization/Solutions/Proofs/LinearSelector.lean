/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.SecondProfile

/-! # A Borel minimizer of the linear correction, constant along invisible directions -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {ν : ℝ}

theorem Support.BranchData.linear_selector (H : BranchData C D ν .optimum) (β : ℝ) :
    ∃ σ, C.LinearSelects D ν β σ := by
  obtain ⟨T⟩ := H.2.1.trackingData H.1 ν
  have G := T.optimal H.2.1 H.1 H.2.2.2 β
  let S := {p : V d × V d |
    p.2 ∈ C.minimizers D ν β (C.proj D p.1) ∧
    C.d0 D ν β .optimum (C.proj D p.1) p.2 = C.minRow D ν β .optimum (C.proj D p.1)}
  have hs : IsClosed S := by
    have hp : Continuous (fun p : V d × V d => (C.proj D p.1,p.2)) :=
      ((C.proj D).continuous.comp continuous_fst).prodMk continuous_snd
    have hc : IsClosed {p : V d × V d | p.2 ∈ C.minimizers D ν β p.1} := by
      simp only [mem_minimizers,Set.ofPred_and]
      exact (C.closed_actions β).inter (isClosed_eq (C.bell_cont D ν 1 G.normal.lip)
        (continuous_const.add (G.normal.lip.cont.comp continuous_fst)))
    exact (hc.preimage hp).inter (isClosed_eq
      (H.d0_rows.joint.comp (continuous_const.prodMk continuous_id))
      (H.min_cont.comp (continuous_const.prodMk continuous_fst)))
  have hn (x) (_ : x ∈ tangent d) : ∃ u, (x,u) ∈ S := (H.least β (C.proj_mem D x)).1
  have hv (x) (_ : x ∈ tangent d) : Convex ℝ {u | (x,u) ∈ S} := by
    intro u hu v hv a b ha hb hab
    have hx := C.proj_mem D x
    refine ⟨(H.face_info β hx).2.2 hu.1 hv.1 ha hb hab,?_⟩
    obtain ⟨L,he⟩ := H.d0_rows.linear β _ hx
    have hu' : L u = C.minRow D ν β .optimum (C.proj D x) := (congrFun he u).symm.trans hu.2
    have hv' : L v = C.minRow D ν β .optimum (C.proj D x) := (congrFun he v).symm.trans hv.2
    change C.d0 D ν β .optimum (C.proj D x) (a • u + b • v) = _
    rw [he,map_add,map_smul,map_smul,hu',hv',← add_smul,hab,one_smul]
  obtain ⟨f,hf,hs'⟩ := Decision.select_closed hs hv hn
  have hh (x : V d) :
      f (C.proj D x) ∈ C.minimizers D ν β (C.proj D x) ∧
      C.d0 D ν β .optimum (C.proj D x) (f (C.proj D x)) = C.minRow D ν β .optimum (C.proj D x) := by
    have ht := hs' _ (C.proj_tangent D x)
    simpa only [S,Set.mem_ofPred_eq,proj_proj] using ht
  refine ⟨fun x => f (C.proj D x),⟨hf.comp (C.proj D).continuous.measurable,?_⟩,?_⟩
  · intro x hx
    rw [G.minima_projection H.2.1 H.1.1 hx]
    exact (hh x).1
  intro x _
  dsimp only
  rw [proj_proj,(hh x).2]
  exact ⟨rfl,H.least β (C.proj_mem D x)⟩

end Whittle
