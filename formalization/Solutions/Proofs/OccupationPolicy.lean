/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Disintegrate
public import Solutions.Proofs.StationaryTests

/-! # Realizing a balanced occupation with a count rule and a matching start -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset
namespace Support
variable {d : ℕ} {b : Budget} {D : Arm d} {ρ : PMF (Pair d)}

def actionSet (d : ℕ) (b : Budget) := (pairSet d b).image Prod.snd

theorem pair_subset (d : ℕ) (b : Budget) : pairSet d b ⊆ countSet d b ×ˢ actionSet d b :=
  fun _ hz => mem_product.mpr
    ⟨mem_countSet.mpr (mem_pairSet.mp hz).1, mem_image_of_mem Prod.snd hz⟩

theorem action_law (hρ : OnSet ρ (pairSet d b)) :
    ∃ κ : Counts d → PMF (Counts d),
      (∀ m ∈ countSet d b, OnSet (κ m) (actionSet d b) ∧
        ∀ l ∈ (κ m).support, Feasible b m l) ∧
      ∀ f : Pair d → ℝ,
        (∑ m ∈ countSet d b, (ρ.map Prod.fst m).toReal *
           ∑ l ∈ actionSet d b, (κ m l).toReal * f (m,l)) =
        ∑ z ∈ pairSet d b, (ρ z).toReal * f z := by
  have hs : OnSet ρ (countSet d b ×ˢ actionSet d b) := fun z hz => pair_subset d b (hρ hz)
  obtain ⟨κ,hκ,he⟩ := split_law ρ hs (Feasible b) (fun _ hz => mem_pairSet.mp (hρ hz))
    (wCounts b) (fun m hm => by
      have hf := (mem_countSet.mp hm).wip_feasible
      exact ⟨mem_image_of_mem Prod.snd ((mem_pairSet (z := (m,wCounts b m))).mpr hf),hf⟩)
  refine ⟨κ,hκ,fun f => ?_⟩
  rw [← hρ.tsum, hs.tsum, sum_product]
  simp only [he, mul_sum, mul_assoc]

theorem start_law (hD : D.Stochastic) (hρ : OnSet ρ (pairSet d b)) :
    ∃ ι : Initial d b, ∀ g : Counts d → ℝ, ∑ x, (ι x).toReal * g (counts x) =
      ∑ m ∈ countSet d b, (ρ.map Prod.fst m).toReal * g m := by
  classical
  let x : Counts d → Pop d b := fun m =>
    if h : ValidCounts b m then Classical.choose h.lift else fun _ => ⟨0,hD.1⟩
  have hx (m) (h : ValidCounts b m) : counts (x m) = m := by
    simp only [x, dite_eq_left h]; exact Classical.choose_spec h.lift
  have hm : OnSet (ρ.map Prod.fst) (countSet d b) :=
    pmf_map_on (fun z hz => mem_countSet.mpr (mem_pairSet.mp (hρ hz)).1)
  refine ⟨(ρ.map Prod.fst).map x, fun g => ?_⟩
  rw [hm.map_sum x (fun y => g (counts y))]
  exact sum_congr rfl fun m h => by rw [hx m (mem_countSet.mp h)]

theorem lift_kernel (κ : Counts d → PMF (Counts d))
    (hκ : ∀ m ∈ countSet d b, OnSet (κ m) (actionSet d b) ∧
      ∀ l ∈ (κ m).support, Feasible b m l) :
    ∃ σ : Pop d b → PMF (Move b),
      (∀ x, (σ x).map (activeCounts x) = κ (counts x)) ∧
      ∀ x (g : Counts d → ℝ), (∑ a, (σ x a).toReal * g (activeCounts x a)) =
        ∑ l ∈ actionSet d b, (κ (counts x) l).toReal * g l := by
  classical
  let u := fun (x : Pop d b) (l : Counts d) =>
    if h : Feasible b (counts x) l then Classical.choose h.lift else topK Fin.val x
  have hu (x : Pop d b) l (hl : l ∈ (κ (counts x)).support) :
      activeCounts x (u x l) = l := by
    have hf := (hκ (counts x) (mem_countSet.mpr (counts_valid x))).2 l hl
    rw [show u x l = Classical.choose hf.lift by simp [u,hf]]
    exact Classical.choose_spec hf.lift
  refine ⟨fun x => (κ (counts x)).map (u x), fun x => pmf_map_identity _ (hu x), fun x g => ?_⟩
  have hm := (hκ _ (mem_countSet.mpr (counts_valid x))).1
  rw [hm.map_sum (u x) (fun a => g (activeCounts x a))]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : l ∈ (κ (counts x)).support
  · rw [hu x l h]
  · simp [not_ne_iff.mp (mt ((κ (counts x)).mem_support_iff l).mpr h)]

theorem occupation_init (hD : D.Stochastic) (hρ : OnSet ρ (pairSet d b)) :
    ∃ (κ : Counts d → PMF (Counts d)) (π : Policy d b) (ι : Initial d b),
      (∀ h h' x, π h x = π h' x) ∧
      (∀ h x, (π h x).map (activeCounts x) = κ (counts x)) ∧
      (∀ g : Counts d → ℝ, ∑ x, (ι x).toReal * g (counts x) =
        ∑ m ∈ countSet d b, (ρ.map Prod.fst m).toReal * g m) ∧
      ∀ n : ℕ, (∀ g, observe D π ι g n =
        ∑ m ∈ countSet d b, (ρ.map Prod.fst m).toReal * g m) →
        ∀ f, pairMean D π ι n f = ∑ z ∈ pairSet d b, (ρ z).toReal * f z := by
  obtain ⟨κ,hκ,ha⟩ := action_law hρ
  obtain ⟨σ,hσ,hs⟩ := lift_kernel κ hκ
  obtain ⟨ι,hi⟩ := start_law hD hρ
  refine ⟨κ,fun _ => σ,ι,fun _ _ _ => rfl,fun _ => hσ,hi,fun n ho f => ?_⟩
  rw [← ha]
  let g := fun m => ∑ l ∈ actionSet d b, (κ m l).toReal * f (m,l)
  refine Eq.trans ?_ (ho g)
  unfold pairMean observe
  congr 1
  funext u x
  exact hs x (fun l => f (counts x,l))

end Support
open Support

theorem Proofs.realizeOccupation : Support.RealizeOccupationGoal := by
  intro d D hD b ρ hρ
  obtain ⟨κ,π,ι,hπ,hκ,hi,hf⟩ := occupation_init hD hρ.onSet
  have hs (n : ℕ) : ∀ f, pairMean D π ι n f =
      ∑ z ∈ pairSet d b, (ρ z).toReal * f z := by
    induction n with
    | zero => exact hf 0 hi
    | succ n ih =>
      refine hf (n+1) (fun g => ?_)
      rw [← mean_next, ih, ← hρ.test]
      obtain ⟨κ',hk,ha⟩ := action_law hρ.onSet
      rw [← ha (fun z => g z.1)]
      refine sum_congr rfl fun m hm => ?_
      dsimp only
      rw [← sum_mul, (hk m hm).1.total, one_mul]
  refine ⟨κ,π,ι,hπ,hκ,fun n g => ?_⟩
  rw [hρ.onSet.real]
  exact hs n (fun z => g z.1 z.2)

end Whittle
