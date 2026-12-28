/-
Whittle singular equilibrium • Lean proofs
After Haibo Lu, Attraction and optimality gaps for Whittle's index policy at a singular
equilibrium, revision 5f54c98f69d21a9e8963306265e0e30af2c55c02.
Prepared with OpenAI Codex assistance, December 2026. See NOTICE for scope and rights.
-/
module

public import Solutions.Proofs.Feedback

/-! # Recursion of the observation and decision laws -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology RealInnerProductSpace

namespace Whittle

open Support
variable {d n : ℕ} {C : Cut d} {D : Arm d} {β : ℝ} {x : V d} {ρ : ControlLaw d}

theorem Cut.drift_cont (C : Cut d) (D : Arm d) :
    Continuous (fun z : V d × V d => C.drift D z.1 z.2) :=
  ((C.A D).continuous_of_finiteDimensional.comp continuous_fst).add
    ((C.B D).continuous_of_finiteDimensional.comp continuous_snd)

theorem Cut.innovation_measurable (C : Cut d) (D : Arm d) (n : ℕ) :
    Measurable (C.innovation D n) :=
  (measurable_pi_apply _).fst.sub ((C.drift_cont D).measurable.comp (measurable_pi_apply _))

namespace Decision
abbrev Tape (d n : ℕ) := Fin n → V d × V d
abbrev joint (n : ℕ) (ω : Path d) := (obs n ω,(ω n).2)

theorem joint_measurable (n : ℕ) : Measurable (joint (d := d) n) :=
  (obs_measurable n).prodMk (measurable_pi_apply _).snd

theorem past_measurable (n : ℕ) : Measurable (pastThrough (d := d) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

def attach (n : ℕ) (a : Observation d n × V d) : Tape d (n+1) :=
  Fin.snoc (α := fun _ => V d × V d) a.1.1 (a.1.2,a.2)

theorem attach_measurable (n : ℕ) : Measurable (attach (d := d) n) := by
  apply Measurable.of_eval
  intro i
  induction i using Fin.lastCases with
  | last => simp only [attach,Fin.snoc_last]; fun_prop
  | cast i =>
    simp only [attach,Fin.snoc_castSucc]
    exact (measurable_pi_apply _).comp measurable_fst.fst

theorem past_attach (n : ℕ) (ρ : ControlLaw d) :
    ρ.map (pastThrough n) = (ρ.map (joint n)).map (attach n) := by
  rw [Measure.map_map (attach_measurable n) (joint_measurable n)]
  apply congrArg (fun f => ρ.map f)
  funext ω i
  induction i using Fin.lastCases with
  | last => rw [Function.comp_apply,attach,Fin.snoc_last]; rfl
  | cast i => rw [Function.comp_apply,attach,Fin.snoc_castSucc]; rfl

def shift (C : Cut d) (D : Arm d) (n : ℕ) (h : Tape d (n+1)) :=
  C.drift D (h (Fin.last n)).1 (h (Fin.last n)).2

def advance (C : Cut d) (D : Arm d) (n : ℕ) (a : Observation d (n+1)) :=
  (a.1,shift C D n a.1 + a.2)

def undo (C : Cut d) (D : Arm d) (n : ℕ) (a : Observation d (n+1)) :=
  (a.1,a.2 - shift C D n a.1)

theorem shift_measurable (C : Cut d) (D : Arm d) (n : ℕ) : Measurable (shift C D n) :=
  (C.drift_cont D).measurable.comp (measurable_pi_apply (Fin.last n))

theorem advance_measurable (C : Cut d) (D : Arm d) (n : ℕ) : Measurable (advance C D n) :=
  measurable_fst.prodMk (((shift_measurable C D n).comp measurable_fst).add measurable_snd)

theorem undo_measurable (C : Cut d) (D : Arm d) (n : ℕ) : Measurable (undo C D n) :=
  measurable_fst.prodMk (measurable_snd.sub ((shift_measurable C D n).comp measurable_fst))

def Decisions (κ : Feedback d) (ρ : ControlLaw d) :=
  ∀ n, ρ.map (joint n) = ρ.map (obs n) ⊗ₘ κ n

def Transitions (C : Cut d) (D : Arm d) (ρ : ControlLaw d) :=
  ∀ n, ρ.map (obs (n+1)) = ((ρ.map (pastThrough n)).prod (C.noise D)).map (advance C D n)

variable {κ : Feedback d}

theorem decisions_iff [IsProbabilityMeasure ρ] (hκ : Allowed C β κ) :
    Decisions κ ρ ↔ Uses κ ρ := by
  have hM (n : ℕ) := (hκ n).1
  simp only [Decisions,Uses,bind_kernel]

theorem transitions (h : C.Admissible D β x ρ) : Transitions C D ρ := by
  intro n
  rw [← (h.2.2 n).2,Measure.map_map (advance_measurable C D n)
    ((past_measurable n).prodMk (C.innovation_measurable D n))]
  apply congrArg (fun f => ρ.map f)
  funext ω
  change (_, (ω (n+1)).1) = (pastThrough n ω,C.drift D (ω n).1 (ω n).2 +
    ((ω (n+1)).1 - C.drift D (ω n).1 (ω n).2))
  rw [add_sub_cancel]
  rfl

theorem Transitions.noise (H : Transitions C D ρ) (n : ℕ) :
    ρ.map (fun ω => (pastThrough n ω,C.innovation D n ω)) =
      (ρ.map (pastThrough n)).prod (C.noise D) := by
  change ρ.map (undo C D n ∘ obs (n+1)) = _
  rw [← Measure.map_map (undo_measurable C D n) (obs_measurable _),H n,
    Measure.map_map (undo_measurable C D n) (advance_measurable C D n)]
  have hd : undo C D n ∘ advance C D n = id := by
    ext1 a
    simp only [Function.comp_apply,undo,advance,add_sub_cancel_left,id_eq]
  rw [hd,Measure.map_id]

def empty (x : V d) : Observation d 0 := (Fin.elim0,x)

theorem initial [IsProbabilityMeasure ρ] (he : ∀ᵐ ω ∂ρ, (ω 0).1 = x) :
    ρ.map (obs 0) = Measure.dirac (empty x) := by
  have hc : obs 0 =ᵐ[ρ] fun _ => empty x := by
    filter_upwards [he] with ω hω
    exact Prod.ext (funext fun i => Fin.elim0 i) hω
  rw [Measure.map_congr hc,Measure.map_const,measure_univ,one_smul]

theorem unique {ρ' : ControlLaw d} (H : C.Admissible D β x ρ)
    (H' : C.Admissible D β x ρ') (hκ : Allowed C β κ) (hu : Uses κ ρ)
    (hu' : Uses κ ρ') : ρ = ρ' := by
  have := H.1
  have := H'.1
  have he := (decisions_iff hκ).mpr hu
  have he' := (decisions_iff hκ).mpr hu'
  have hp (n : ℕ) : ρ.map (pastThrough n) = ρ'.map (pastThrough n) := by
    induction n with
    | zero =>
      rw [past_attach,past_attach _ ρ',he,he',initial H.2.1,initial H'.2.1]
    | succ n ih =>
      rw [past_attach,past_attach _ ρ',he,he',transitions H n,transitions H' n,ih]
  apply Trajectory.unique
  intro n
  let f := fun (u : Tape d (n+1)) (i : ↥(Finset.Iic n)) =>
    u ⟨i.val,Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩
  have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have ha := congrArg (fun P => Measure.map f P) (hp n)
  rw [Measure.map_map hf (past_measurable n),Measure.map_map hf (past_measurable n)] at ha
  exact ha

end Decision
end Whittle
