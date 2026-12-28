/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.MassDiameter
public import Solutions.Proofs.PriorityPieces

/-! # From branch diameters to a global contraction by continuous induction along a segment -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Dynamics
namespace Arm
variable {d : ℕ} {D : Arm d} {x y p : V d} {α L : ℝ}

theorem branch_difference (D : Arm d) (hx : simplex x) (hy : simplex y)
    {i : State d} (ha : Straddles α x i) (hb : Straddles α y i) :
    D.fluid α x - D.fluid α y = D.branch i (x-y) := by
  rw [D.fluid_piece hx ha,D.fluid_piece hy hb,map_sub,branch_apply,branch_apply,
    sub_smul,sub_smul]
  abel

theorem branches_local (α : ℝ) (p : V d) :
    ∀ᶠ y in 𝓝 p, ∀ i, Straddles α y i → Straddles α p i := by
  apply eventually_all.mpr
  intro i
  by_cases hi : Straddles α p i
  · exact Eventually.of_forall fun _ _ => hi
  have hc : IsClosed {x | Straddles α x i} := by
    simp only [Straddles.iff_bounds,Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (dot_continuous _) continuous_const
  exact (hc.isOpen_compl.eventually_mem (show p ∈ {x | Straddles α x i}ᶜ from hi)).mono
    fun _ hn h => (hn h).elim

theorem fluid_contract (ha : α ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ k i j, l1 (D.branch k (e i) - D.branch k (e j)) ≤ 2*L)
    (hx : simplex x) (hp : simplex p) :
    l1 (D.fluid α x - D.fluid α p) ≤ L * l1 (x-p) := by
  let s := {t : ℝ | l1 (D.fluid α (ray p x t) - D.fluid α p) ≤ t*L*l1 (x-p)}
  have hr : Continuous (ray p x) := by unfold ray; fun_prop
  have hs : IsClosed s := isClosed_le ((continuous_l1 d).comp
    (((D.fluid_continuous α).comp hr).sub continuous_const)) (by fun_prop)
  have h₀ : (0 : ℝ) ∈ s := by simp [s,ray,l1]
  have hh : Set.Icc (0 : ℝ) 1 ⊆ s := by
    apply (hs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h₀
    rintro r ⟨h,hr',hr₁⟩
    have hn := (hr.tendsto r).eventually (branches_local α (ray p x r))
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      (gt_mem_nhds hr₁ : ∀ᶠ t in 𝓝 r, t < 1).filter_mono nhdsWithin_le_nhds] with t ht ht' ht₁
    have hrt : r < t := ht'
    have hy := ray_simplex hp hx (show t ∈ Set.Icc (0:ℝ) 1 from ⟨hr'.trans hrt.le,ht₁.le⟩)
    have hz := ray_simplex hp hx (show r ∈ Set.Icc (0:ℝ) 1 from ⟨hr',hr₁.le⟩)
    obtain ⟨k,hk⟩ := straddles_exists hy ha.1 ha.2
    have hq := l1_diameter _ (hb k) (hy.tangent_sub hz)
    rw [← D.branch_difference hy hz hk (ht k hk)] at hq
    have he : ray p x t - ray p x r = (t-r) • (x-p) := by
      rw [ray,ray,add_sub_add_left_eq_sub,sub_smul]
    rw [he,l1_smul,abs_of_pos (sub_pos.mpr hrt)] at hq
    have hh := (l1_triangle (D.fluid α (ray p x t) - D.fluid α (ray p x r))
      (D.fluid α (ray p x r) - D.fluid α p)).trans (add_le_add hq h)
    rw [sub_add_sub_cancel] at hh
    exact hh.trans_eq (by ring)
  have ht : (1 : ℝ) ∈ s := hh ⟨zero_le_one,le_rfl⟩
  simpa [s,ray] using ht

theorem contract_uniform (hD : D.Stochastic) (hf : D.Fixed α p) (hl : 0 ≤ L) (hl' : L < 1)
    (hh : ∀ x y, simplex x → simplex y → l1 (D.fluid α x - D.fluid α y) ≤ L*l1 (x-y)) :
    D.Uniform α p := by
  intro ε he
  have ha : Tendsto (fun n : ℕ => L^n * (d*2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hl hl').mul_const (d*2 : ℝ)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ha.eventually (gt_mem_nhds he))
  refine ⟨n,fun m hm x hx => ?_⟩
  have hi (k : ℕ) : l1 ((D.fluid α)^[k] x-p) ≤ L^k * (d*2 : ℝ) := by
    induction k with
    | zero =>
      rw [pow_zero,one_mul,Function.iterate_zero_apply]
      exact (taxicab_bound _).trans (mul_le_mul_of_nonneg_left (hx.dist hf.simplex) (by positivity))
    | succ k ih =>
      have h := hh _ _ (iterate_simplex (fun _ h => fluid_simplex hD α h) k hx) hf.simplex
      rw [hf.2.2.2] at h
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left ih hl)
  exact ((norm_le_l1 _).trans (hi _)).trans_lt (hn m hm)

end Arm
end Whittle
