/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.FamilyFluid
public import Solutions.Proofs.Stability

/-! # Alternating signs and a strict two-step contraction after the first split -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support Support.Boundary
namespace Family
variable {lam χ : ℝ} {m : V 3}

theorem overfull (lam χ : ℝ) (hm : simplex m) (hs : split m) (hz : shortage m ≤ 0) :
    shortage (fluid lam χ m) = -a * shortage m ∧
    0 ≤ shortage (fluid lam χ m) := by
  rw [shortage_step _ _ hm hs,max_eq_right hz,min_eq_left (hm.1 _),mul_zero,sub_zero]
  exact ⟨rfl,mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr a_pos.le) hz⟩

theorem shortage_bound (hm : simplex m) : |shortage m| ≤ 1 := by
  rw [shortage,abs_le]
  have hq : cut.q = 3/7 := rfl
  constructor <;> linarith [hm.1 0,hm.coord_le 0]

theorem distance (hm : simplex m) (hs : split m) : ‖m-cut.p‖ ≤ 2*|shortage m| := by
  rw [split_vector hm hs]
  apply (norm_le_l1 _).trans_eq
  norm_num [Fin.sum_univ_three,highDiff,abs_mul,abs_div]
  ring

namespace parameters
variable (h : parameters lam χ)
include h

theorem short (hm : simplex m) (hs : split m) (hz : 0 ≤ shortage m) :
    -lam * shortage m ≤ shortage (fluid lam χ m) ∧ shortage (fluid lam χ m) ≤ 0 := by
  rw [shortage_step _ _ hm hs,max_eq_left hz]
  have ht := mul_le_mul_of_nonneg_left (min_le_left (shortage m) (m 1)) h.d_pos.le
  have hu := mul_nonneg h.d_pos.le (le_min hz (hm.1 1))
  unfold d0 at *
  constructor <;> linarith only [ht,hu,mul_nonneg a_pos.le hz]

theorem two_step (hm : simplex m) (hs : split m) :
    |shortage (fluid lam χ (fluid lam χ m))| ≤ a*lam * |shortage m| := by
  have hm' := h.simplex_step hm
  have hs' := split_step lam χ hm
  rcases le_total (shortage m) 0 with hz|hz
  · obtain ⟨he,hp⟩ := overfull lam χ hm hs hz
    obtain ⟨hl,hu⟩ := h.short hm' hs' hp
    rw [he] at hl
    rw [abs_of_nonpos hu,abs_of_nonpos hz]
    linarith only [hl]
  · obtain ⟨hl,hu⟩ := h.short hm hs hz
    obtain ⟨he,hp⟩ := overfull lam χ hm' hs' hu
    rw [abs_of_nonneg hp,abs_of_nonneg hz,he]
    linarith only [mul_le_mul_of_nonneg_left hl a_pos.le]

theorem iterate (hm : simplex m) (n : ℕ) : simplex ((fluid lam χ)^[n] m) :=
  Dynamics.iterate_simplex (fun _ => h.simplex_step) n hm

theorem uniform : (arm lam χ).Uniform cut.q cut.p := by
  intro ε he
  have hp := mul_pos a_pos h.lam_pos
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le h.two_step_lt).eventually
    (gt_mem_nhds (half_pos he))).exists
  let F := fluid lam χ
  have hh (m : V 3) (hm : simplex m) (j : ℕ) :
      split (F^[2*j+1] m) ∧ |shortage (F^[2*j+1] m)| ≤ (a*lam)^j := by
    induction j with
    | zero =>
      simp only [mul_zero,zero_add,Function.iterate_one,pow_zero]
      exact ⟨split_step _ _ hm,shortage_bound (h.simplex_step hm)⟩
    | succ j ih =>
      rw [show 2*(j+1)+1 = (2*j+1)+1+1 by omega,Function.iterate_succ_apply',
        Function.iterate_succ_apply' F (2*j+1),pow_succ']
      have hv := h.iterate hm (2*j+1)
      exact ⟨split_step _ _ (h.simplex_step hv),
        (h.two_step hv ih.1).trans (mul_le_mul_of_nonneg_left ih.2 hp.le)⟩
  refine ⟨2*k+1,?_⟩
  intro n hn m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Function.iterate_add_apply]
  obtain ⟨hs,hb⟩ := hh _ (h.iterate hm j) k
  apply lt_of_le_of_lt (distance (h.iterate (h.iterate hm j) (2*k+1)) hs)
  linarith only [hb,hk]

end parameters
end Family

open Family

theorem Proofs.familyData : FamilyDataGoal := by
  intro lam χ h D z F
  refine ⟨h.advantage_anti,h.advantage_zero,fun ν => base_advantage lam χ ν,h.two_step_lt,?_⟩
  intro m hm
  have hs := split_step lam χ hm
  exact ⟨hs,shortage_step _ _ (h.simplex_step hm) hs,h.two_step (h.simplex_step hm) hs⟩

end Whittle
