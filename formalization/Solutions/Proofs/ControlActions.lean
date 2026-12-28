/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.ValueLip

/-! # Closed action constraints, cost coercivity and convex one-step objectives -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Finset
namespace Cut
variable {d : ℕ} {C : Cut d} {D : Arm d} {x y u v : V d}
    {ν β θ a b K : ℝ} {g : V d → ℝ}

theorem closed_actions (C : Cut d) (β : ℝ) :
    IsClosed {p : V d × V d | p.2 ∈ C.actions β p.1} := by
  change IsClosed {p : V d × V d | (∀ i, 0 ≤ p.2 i) ∧ dot C.s p.2 = β - dot C.H p.1}
  rw [Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_le continuous_const
    ((coord_continuous i).comp continuous_snd)).inter
      (isClosed_eq ((dot_continuous _).comp continuous_snd)
        (continuous_const.sub ((dot_continuous _).comp continuous_fst)))

theorem actions_closed (C : Cut d) (β : ℝ) (x : V d) : IsClosed (C.actions β x) :=
  (C.closed_actions β).preimage (continuous_const.prodMk continuous_id)

theorem combine (hu : u ∈ C.actions β x) (hv : v ∈ C.actions β y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a • u + b • v ∈ C.actions β (a • x + b • y) := by
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)),?_⟩
  rw [dot_add,dot_add,dot_smul,dot_smul,dot_smul,dot_smul,hu.2,hv.2]
  linarith [congrArg (· * β) hab]

theorem actions_convex (C : Cut d) (β : ℝ) (x : V d) : Convex ℝ (C.actions β x) := by
  intro u hu v hv a b ha hb hab
  simpa only [← add_smul,hab,one_smul] using combine hu hv ha hb hab

theorem cost_lower (hu : u ∈ C.actions β x) (hm : ∀ i, a ≤ C.cost D ν i) :
    a*l1 u ≤ dot (C.cost D ν) u := by
  rw [l1,dot,mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_of_nonneg (hu.1 i)]
  exact mul_le_mul_of_nonneg_right (hm i) (hu.1 i)

theorem Strict.cost_nonneg (hs : C.Strict D ν) (hu : u ∈ C.actions β x) :
    0 ≤ dot (C.cost D ν) u := by
  simpa only [zero_mul] using cost_lower hu (fun i => (hs.2 i).le)

theorem Strict.coercive (hs : C.Strict D ν) :
    ∃ a : ℝ, 0 < a ∧ ∀ β x u, u ∈ C.actions β x →
      a*‖u‖ ≤ a*l1 u ∧ a*l1 u ≤ dot (C.cost D ν) u := by
  obtain ⟨a,ha,he⟩ := hs.minimum
  exact ⟨a,ha,fun _ _ _ hu => ⟨mul_le_mul_of_nonneg_left (norm_le_l1 _) ha.le,
    cost_lower hu he⟩⟩

def bell (C : Cut d) (D : Arm d) (ν θ : ℝ) (g : V d → ℝ) (x u : V d) : ℝ :=
  dot (C.cost D ν) u + θ*C.smooth D g (C.drift D x u)

def Equation (C : Cut d) (D : Arm d) (ν β θ : ℝ) (g F : V d → ℝ) :=
  ∀ x ∈ tangent d, IsLeast (C.bell D ν θ g x '' C.actions β x) (F x)

theorem bell_cont (C : Cut d) (D : Arm d) (ν θ : ℝ) (hg : ValueLip g K) :
    Continuous (fun p : V d × V d => C.bell D ν θ g p.1 p.2) :=
  ((dot_continuous _).comp continuous_snd).add
    (continuous_const.mul ((hg.smooth C D).cont.comp (C.drift_cont D)))

theorem bell_point (C : Cut d) (D : Arm d) (ν θ : ℝ) (hg : ValueLip g K) (x : V d) :
    Continuous (C.bell D ν θ g x) :=
  (C.bell_cont D ν θ hg).comp (continuous_const.prodMk continuous_id)

theorem bell_lower (h : C.Singular D) (hD : D.Stochastic) (hθ : 0 ≤ θ)
    (hp : ∀ y ∈ tangent d, 0 ≤ g y) (hx : x ∈ tangent d) (ν : ℝ) (u : V d) :
    dot (C.cost D ν) u ≤ C.bell D ν θ g x u :=
  le_add_of_nonneg_right (mul_nonneg hθ (integral_nonneg_of_ae
    ((h.centered hD).2.1.mono fun _ hz => hp _ ((tangent d).add_mem (C.drift_mem hD hx _) hz))))

theorem bell_combine (h : C.Singular D) (hD : D.Stochastic) (hθ : 0 ≤ θ)
    (hg : ValueLip g K) (hc : ConvexOn ℝ (tangent d : Set (V d)) g)
    (hx : x ∈ tangent d) (hy : y ∈ tangent d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (ν : ℝ) (u v : V d) :
    C.bell D ν θ g (a • x + b • y) (a • u + b • v) ≤
      a*C.bell D ν θ g x u + b*C.bell D ν θ g y v := by
  have he := (hg.smooth_convex h hD hc).2 (C.drift_mem hD hx u) (C.drift_mem hD hy v) ha hb hab
  have hz : C.drift D (a • x + b • y) (a • u + b • v) =
      a • C.drift D x u + b • C.drift D y v := by
    simp only [drift,map_add,map_smul,smul_add]
    abel
  rw [bell,bell,bell,dot_add,dot_smul,dot_smul,hz]
  simp only [smul_eq_mul] at he
  linarith only [mul_le_mul_of_nonneg_left he hθ]

end Cut
end Whittle
