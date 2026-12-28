/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Priority

/-! # Lifting valid counts and identifying the state-action fibers -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Finset Support

variable {d : ℕ} {b : Budget} {m l : Counts d}

theorem ValidCounts.lift (h : ValidCounts b m) : ∃ x : Pop d b, counts x = m := by
  let e : (Σ i, Fin (m i)) ≃ Fin b.N :=
    Fintype.equivFinOfCardEq (by simpa [Fintype.card_sigma, ValidCounts] using h)
  refine ⟨fun j => (e.symm j).1, ?_⟩
  funext i
  unfold counts
  rw [card_filter, ← e.sum_comp, Fintype.sum_sigma]
  simp

theorem Feasible.lift {x : Pop d b} (h : Feasible b (counts x) l) :
    ∃ a : Move b, activeCounts x a = l := by
  choose s hs hc using fun i => exists_subset_card_eq (h.2.1 i)
  have hm : ∀ i, ∀ j ∈ s i, x j = i :=
    fun i j hj => (mem_filter.mp (hs i hj)).2
  have hd : (↑(univ : Finset (State d)) : Set (State d)).PairwiseDisjoint s := by
    intro i _ k _ hne
    exact disjoint_left.mpr fun j hj hk => hne ((hm i j hj).symm.trans (hm k j hk))
  let t := univ.biUnion s
  have ht : t.card = b.K := by
    unfold t
    rw [card_biUnion hd]
    simp_rw [hc]
    exact h.2.2
  refine ⟨⟨t, ht⟩, ?_⟩
  funext i
  have he : t.filter (x · = i) = s i := by
    ext j
    simp only [t, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨k,hk⟩, he⟩
      rwa [← he, hm k j hk]
    · exact fun hj => ⟨⟨i,hj⟩,hm i j hj⟩
  change (t.filter (x · = i)).card = _
  rw [he, hc]

theorem Feasible.joint_lift (h : Feasible b m l) :
    ∃ (x : Pop d b) (a : Move b), counts x = m ∧ activeCounts x a = l := by
  obtain ⟨x,rfl⟩ := h.1.lift
  obtain ⟨a,ha⟩ := h.lift
  exact ⟨x,a,rfl,ha⟩

theorem ValidCounts.byRank_feasible (h : ValidCounts b m)
    {rank : State d → ℕ} (hr : Function.Injective rank) :
    Feasible b m (byRank b rank m) := by
  obtain ⟨x,rfl⟩ := h.lift
  rw [← topK_counts rank hr]
  exact move_feasible _ _

theorem ValidCounts.wip_feasible (h : ValidCounts b m) :
    Feasible b m (wCounts b m) := h.byRank_feasible Fin.val_injective

theorem ValidCounts.cell (h : ValidCounts b m) (i : State d) : m i ≤ b.N :=
  (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq h

theorem ValidCounts.simplex (h : ValidCounts b m) : Whittle.simplex (proportions b m) := by
  refine ⟨fun i => div_nonneg (by exact Nat.cast_nonneg (m i)) b.N_real.le, ?_⟩
  change ∑ i, (m i : ℝ) / b.N = 1
  rw [← sum_div, ← Nat.cast_sum, show ∑ i, m i = b.N from h, div_self b.N_real.ne']

namespace Grouped

def label (x : Pop d b) (a : Move b) (j : Fin b.N) := (x j, act a j)

theorem fiber (x : Pop d b) (a : Move b) (ia : State d × Bool) :
    Fintype.card {j // label x a j = ia} = groupSize (counts x) (activeCounts x a) ia.1 ia.2 := by
  rcases ia with ⟨i,u⟩
  rw [Fintype.card_subtype]
  have ht : univ.filter (fun j => label x a j = (i,true)) = a.val.filter (x · = i) := by
    ext j
    simp [label, act, and_comm]
  cases u
  · have hf : univ.filter (fun j => label x a j = (i,false)) =
        (univ.filter (x · = i)).filter (· ∉ a.val) := by
      ext j
      simp [label, act]
    rw [hf]
    change _ = (univ.filter (x · = i)).card - (a.val.filter (x · = i)).card
    have h := card_filter_add_card_filter_not (s := univ.filter (x · = i)) (· ∈ a.val)
    rw [show (univ.filter (x · = i)).filter (· ∈ a.val) = a.val.filter (x · = i)
        by ext j; simp [and_comm]] at h
    omega
  · exact congrArg Finset.card ht

abbrev Slots (m l : Counts d) := Σ ia : State d × Bool, Fin (groupSize m l ia.1 ia.2)

/-- Assign one distinct original label to every independent trial. -/
def slot (x : Pop d b) (a : Move b) :
    Slots (counts x) (activeCounts x a) ≃ Fin b.N :=
  (Equiv.sigmaCongrRight fun ia => (Fintype.equivFinOfCardEq (fiber x a ia)).symm).trans
    (Equiv.sigmaFiberEquiv (label x a))

theorem slot_label (x : Pop d b) (a : Move b) (j : Slots (counts x) (activeCounts x a)) :
    label x a (slot x a j) = j.1 :=
  ((Fintype.equivFinOfCardEq (fiber x a j.1)).symm j.2).property

def regroup (x : Pop d b) (a : Move b) :
    Pop d b ≃ Draws (counts x) (activeCounts x a) where
  toFun y i u r := y (slot x a ⟨(i,u),r⟩)
  invFun z j :=
    let k := (slot x a).symm j
    z k.1.1 k.1.2 k.2
  left_inv y := by
    funext j
    exact congrArg y ((slot x a).apply_symm_apply j)
  right_inv z := by
    funext i u r
    exact congrArg (fun k : Slots (counts x) (activeCounts x a) =>
      z k.1.1 k.1.2 k.2) ((slot x a).symm_apply_apply ⟨(i,u),r⟩)

theorem destinations_eq (x : Pop d b) (a : Move b) (y : Pop d b) :
    counts y = destinations (regroup x a y) := by
  funext k
  simp only [counts, destinations, card_filter]
  rw [← (slot x a).sum_comp, Fintype.sum_sigma, Fintype.sum_prod_type]
  rfl

theorem weight_eq (D : Arm d) (x : Pop d b) (a : Move b) (y : Pop d b) :
    D.step x a y = D.drawWeight (regroup x a y) := by
  rw [Arm.step, ← (slot x a).prod_comp, Fintype.prod_sigma, Fintype.prod_prod_type]
  unfold Arm.drawWeight
  refine prod_congr rfl fun i _ => prod_congr rfl fun u _ => prod_congr rfl fun r _ => ?_
  have he := slot_label x a ⟨(i,u),r⟩
  rw [show act a (slot x a ⟨(i,u),r⟩) = u from congrArg Prod.snd he,
    show x (slot x a ⟨(i,u),r⟩) = i from congrArg Prod.fst he]
  rfl

theorem group_sum {M : Type*} [AddCommMonoid M] (x : Pop d b) (a : Move b)
    (g : State d → Bool → M) :
    ∑ j, g (x j) (act a j) =
    ∑ i, ∑ u, groupSize (counts x) (activeCounts x a) i u • g i u := by
  rw [← (slot x a).sum_comp, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  convert sum_const (s := univ) (g i u) using 1
  · refine sum_congr rfl fun r _ => ?_
    have he := slot_label x a ⟨(i,u),r⟩
    exact congrArg (fun j => g j.1 j.2) he
  · simp

theorem reward_eq (D : Arm d) (x : Pop d b) (a : Move b) :
    D.reward x a = countReward D b (counts x) (activeCounts x a) := by
  rw [Arm.reward, group_sum x a (fun i u => D.r u i), countReward]
  simp only [nsmul_eq_mul]

end Grouped
end Whittle
