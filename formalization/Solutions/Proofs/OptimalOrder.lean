/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.OptimalBounds

/-! # Uniform asymptotics and strict order on every compact quota window -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

variable {d : ℕ} {q : ℝ} {L : Quantity d} {a : ℝ → ℝ}

theorem FirstOrder.onWindows (H : FirstOrder q L a) (ha : Continuous a) (hp : ∀ β, 0 < a β) :
    OnWindows q Budget.t L := by
  intro R hR
  have hs : (Set.Icc (-R) R).Nonempty := ⟨0,neg_nonpos.mpr hR.le,hR.le⟩
  obtain ⟨u,_,hu⟩ := isCompact_Icc.exists_isMinOn hs ha.continuousOn
  obtain ⟨v,_,hv⟩ := isCompact_Icc.exists_isMaxOn hs ha.continuousOn
  have he := half_pos (hp u)
  obtain ⟨n,hn⟩ := H R hR (a u/2) he
  refine ⟨a u/2,a v + a u/2,he,add_pos (hp v) he,n,?_⟩
  intro b hb hw ι
  have hm : b.beta q ∈ Set.Icc (-R) R := abs_le.mp hw
  have hl : a u ≤ a (b.beta q) := hu hm
  have hh : a (b.beta q) ≤ a v := hv hm
  have ht := abs_le.mp (hn b hb hw ι)
  exact ⟨by linarith only [ht.1,mul_le_mul_of_nonneg_left hl b.t_pos.le],
    by linarith only [ht.2,mul_le_mul_of_nonneg_left hh b.t_pos.le]⟩

namespace Cut
variable {D : Arm d} {C : Cut d} {ν : ℝ}

theorem finiteRate_upper (C : Cut d) (D : Arm d) (b : Budget) :
    C.finiteRate D b ≤ Real.sqrt b.t := by
  by_cases hr : C.Rank D
  · rw [ranked_rate hr]
    exact Real.le_sqrt_of_sq_le (by nlinarith [b.t_pos,b.t_le_one])
  · exact (unranked_rate hr _).le

theorem Singular.opt_order (H : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∃ n₀ : ℕ, ∀ b : Budget, n₀ ≤ b.N → window C.q R b → ∀ ι,
      |D.lossOpt b ι - b.t*C.leadOpt D ν (b.beta C.q)| ≤ M * b.t * C.finiteRate D b := by
  obtain ⟨Q⟩ := H.trackingData hS ν
  obtain ⟨M,_,hM,_,_,n,_,he⟩ := Q.bounds H hS hs R hR
  refine ⟨M,hM,n,?_⟩
  intro b hn hw ι
  obtain ⟨ha,hb⟩ := (he b hn hw).1 ι
  apply abs_le.mpr
  constructor
  · have ht := mul_le_mul_of_nonneg_left (C.finiteRate_lower D b) (mul_pos hM b.t_pos).le
    linarith only [ha,ht]
  · rw [mul_assoc,C.finiteRate_mul]; exact hb

theorem Singular.opt_quadratic (H : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν)
    (hr : C.Rank D) : Quadratic C.q D.lossOpt (C.leadOpt D ν) := by
  intro R hR
  obtain ⟨M,hM,n,he⟩ := H.opt_order hS hs hR
  refine ⟨M,hM,n,?_⟩
  intro b hn hw ι
  simpa only [ranked_rate hr,sq,mul_assoc] using he b hn hw ι

theorem Singular.opt_first (H : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν) :
    FirstOrder C.q D.lossOpt (C.leadOpt D ν) := by
  intro R hR ε hε
  obtain ⟨M,hM,n,he⟩ := H.opt_order hS hs hR
  obtain ⟨j,hj⟩ := Budget.small_t (show 0 < (ε/M)^2 by positivity)
  refine ⟨max n j,?_⟩
  intro b hb hw ι
  have hl : C.finiteRate D b ≤ ε/M := (C.finiteRate_upper D b).trans
    ((Real.sqrt_le_iff).mpr ⟨by positivity,hj _ (le_trans (le_max_right _ _) hb)⟩)
  refine (he b (le_trans (le_max_left _ _) hb) hw ι).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hM).mp hl) b.t_pos.le

theorem Singular.opt_windows (H : C.Singular D) (hS : D.Standard) (hs : C.Strict D ν) :
    OnWindows C.q Budget.t D.lossOpt :=
  (H.opt_first hS hs).onWindows (H.opt_cont hS hs) (H.opt_positive hS hs)

end Cut
end Whittle
