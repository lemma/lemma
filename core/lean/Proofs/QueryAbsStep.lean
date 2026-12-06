module

public import Proofs.QueryDecide
public import Proofs.Stability

/-! Part B2a of proof plan q5 (design B.2, L.1, L.4): the witnesses of the abstract step and the
strict fold, against the world.

- `Mode`, `witnesses`: the witnesses of a rep by how a rule reads its place (`push_witnesses` of
  `astep.rs`): at `top` a violation with a `present` source (and `true` and `false` for a
  condition), at `plain true` a violation whose source is final (not for the values of a fold), the
  rigid value of `single`, and the values of the parts.
- `WCov`: the class of an outcome that a witness stands for: itself, a `present` witness for a
  violation, a rigid value or a list of a `Top` place, or a final witness for a violation with no
  `present` source.
- `witness_cover`: every outcome of a place with an exact record has a witness of its class.
- `witness_real`: every witness stands for an outcome of the place.
- `strict_*`: the rules of the strict makers `prim`, `range`, `lower`, `upper`, `member` and
  `violate` read their operands and apply `strict` (`strictAt_*`); over operands with exact
  records the fold of `strict_fold` in `astep.rs` is exact: no outcome when an operand has none,
  a `present` source exactly when an operand may have one, a violation with no `present` source
  from an operand exactly when an operand may have one, and, when no operand is `Top`, the values
  are those of the memos of values witnesses (`fold_values`). -/

@[expose] public section

namespace Lemma.Ir

namespace AbsStep

open Classical
open QueryDepthW Family Decide

variable {w : World}

/-! ## Witnesses -/

/-- How a rule reads a place (`Mode` of `astep.rs`). -/
inductive Mode where
  /-- Passed on, an instance looked into, or a strict operand. -/
  | pass
  /-- A condition of `choose`, an operand of `and` or `or`. -/
  | cond
  /-- The values only: an operand of a folded strict maker. -/
  | values
  deriving DecidableEq

/-- The values of the parts of a set, as outcomes: its instances, lists and other values
(`push_values`). -/
def partOuts (p : AParts) : List Outcome :=
  p.insts.map (fun j => Outcome.val (.inst j)) ++ p.lists.map Outcome.val ++ p.other.map Outcome.val

/-- A violation with a `present` source, raised in the frame of a place (`present_witness`). -/
noncomputable def presentWitness (c : Ctx) (ρ : Place) : Outcome := c.raise ρ.frame .present

/-- A violation whose source is final, raised in the frame of a place (`final_witness`). -/
noncomputable def finalWitness (c : Ctx) (ρ : Place) : Outcome := c.raise ρ.frame .listNotEmpty

/-- The witnesses of a rep of a place read in a mode (`push_witnesses`). The fold reads no `Top`
operand in the mode `values` (the Rust panics there); the model gives the values of the parts. -/
noncomputable def witnesses (c : Ctx) (ρ : Place) : ARep → Mode → List Outcome
  | .top p, .pass => presentWitness c ρ :: partOuts p
  | .top p, .cond => presentWitness c ρ :: .val (.bool true) :: .val (.bool false) :: partOuts p
  | .top p, .values => partOuts p
  | .single r, _ => [.val r]
  | .plain _ p, .values => partOuts p
  | .plain f p, .pass => (if f then [finalWitness c ρ] else []) ++ partOuts p
  | .plain f p, .cond => (if f then [finalWitness c ρ] else []) ++ partOuts p

theorem presentWitness_hasPresent (c : Ctx) (ρ : Place) : (presentWitness c ρ).HasPresent :=
  ⟨_, List.mem_singleton_self _, rfl⟩

theorem finalWitness_noValue (c : Ctx) (ρ : Place) : (finalWitness c ρ).NoValue := by
  intro v h
  simp [finalWitness, Ctx.raise] at h

theorem finalWitness_notPresent (c : Ctx) (ρ : Place) : ¬ (finalWitness c ρ).HasPresent := by
  rintro ⟨s, hs, hp⟩
  simp only [finalWitness, Ctx.raise, Outcome.sources, List.mem_singleton] at hs
  subst hs
  cases hp

theorem inst_mem {p : AParts} {j : Instance} (h : j ∈ p.insts) : Outcome.val (.inst j) ∈ partOuts p := by
  simp [partOuts, h]

theorem list_mem {p : AParts} {v : Value} (h : v ∈ p.lists) : Outcome.val v ∈ partOuts p := by
  simp [partOuts, h]

theorem other_mem {p : AParts} {v : Value} (h : v ∈ p.other) : Outcome.val v ∈ partOuts p := by
  simp [partOuts, h]

theorem partOuts_cases {p : AParts} {o : Outcome} (h : o ∈ partOuts p) :
    ∃ v, o = .val v ∧ ((∃ j, v = .inst j ∧ j ∈ p.insts) ∨ v ∈ p.lists ∨ v ∈ p.other) := by
  simp only [partOuts, List.mem_append, List.mem_map] at h
  rcases h with (⟨j, hj, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
  · exact ⟨_, rfl, Or.inl ⟨j, rfl, hj⟩⟩
  · exact ⟨_, rfl, Or.inr (Or.inl hv)⟩
  · exact ⟨_, rfl, Or.inr (Or.inr hv)⟩

theorem parts_mem {c : Ctx} {ρ : Place} {a : ARep} {m : Mode} {o : Outcome}
    (h : o ∈ partOuts a.parts) : o ∈ witnesses c ρ a m := by
  cases a with
  | top p => cases m <;> simp_all [witnesses, ARep.parts]
  | single r => simp [ARep.parts, AParts.empty, partOuts] at h
  | plain f p => cases m <;> simp_all [witnesses, ARep.parts]

theorem present_mem {c : Ctx} {ρ : Place} {p : AParts} {m : Mode} (hm : m ≠ .values) :
    presentWitness c ρ ∈ witnesses c ρ (.top p) m := by
  cases m <;> simp_all [witnesses]

theorem final_mem {c : Ctx} {ρ : Place} {p : AParts} {m : Mode} (hm : m ≠ .values) :
    finalWitness c ρ ∈ witnesses c ρ (.plain true p) m := by
  cases m <;> simp_all [witnesses]

theorem bool_mem {c : Ctx} {ρ : Place} {p : AParts} (b : Bool) :
    Outcome.val (.bool b) ∈ witnesses c ρ (.top p) .cond := by
  cases b <;> simp [witnesses]

/-- The class of an outcome `x` that a witness `o` stands for: itself; a `present` witness for a
violation, a rigid value or a list; a violation with no `present` source for another such. -/
inductive WCov : Outcome → Outcome → Prop where
  | same {o : Outcome} : WCov o o
  | present {x o : Outcome} (hx : x.NoValue ∨ ∃ v, x = .val v ∧ (v.Rigid ∨ v.IsListLike))
      (hp : o.HasPresent) : WCov x o
  | final {x o : Outcome} (hx : x.NoValue) (hxp : ¬ x.HasPresent) (ho : o.NoValue)
      (hop : ¬ o.HasPresent) : WCov x o

theorem bool_not_listLike (b : Bool) : ¬ (Value.bool b).IsListLike := by
  rintro ⟨ts, h⟩
  simp [Value.asList?] at h

/-- **Witnesses cover**: every outcome of a place with an exact record has a witness of its class
in the mode it is read in; a condition keeps its boolean. The mode `values` is for values of
places that are not `Top`. -/
theorem witness_cover {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a) {x : Outcome}
    (hx : MayOut w ρ x) (m : Mode) (hm : m = .values → (∃ v, x = .val v) ∧ ∀ p, a.rep ≠ .top p)
    (c : Ctx) :
    ∃ o ∈ witnesses c ρ a.rep m, WCov x o ∧ (m = .cond → ∀ b, x = .val (.bool b) → o = x) := by
  have same : ∀ o, o ∈ partOuts a.rep.parts → o = x →
      ∃ o ∈ witnesses c ρ a.rep m, WCov x o ∧ (m = .cond → ∀ b, x = .val (.bool b) → o = x) :=
    fun o ho he => ⟨o, parts_mem ho, he ▸ WCov.same, fun _ _ _ => he⟩
  have topm : ∀ p, a.rep = .top p → m ≠ .values := fun p hp hmv => (hm hmv).2 p hp
  cases x with
  | val v =>
    by_cases hj : ∃ j, v = .inst j
    · obtain ⟨j, rfl⟩ := hj
      exact same _ (inst_mem ((h.insts j).mp hx)) rfl
    by_cases hl : v.IsListLike
    · have hL := (h.lists v hl).mp hx
      rcases hrep : a.rep with p | r | ⟨f, p⟩
      · refine ⟨presentWitness c ρ, present_mem (topm p hrep), WCov.present (Or.inr ⟨v, rfl, Or.inr hl⟩)
          (presentWitness_hasPresent c ρ), ?_⟩
        rintro - b hb
        cases hb
        exact absurd hl (bool_not_listLike b)
      · rw [hrep] at hL
        exact hL.elim
      · rw [hrep] at hL
        have := same _ (by rw [hrep]; exact list_mem hL) rfl
        rw [hrep] at this
        exact this
    by_cases hr : v.Rigid
    · rcases hrep : a.rep with p | r | ⟨f, p⟩
      · by_cases hb : m = .cond ∧ ∃ b, v = .bool b
        · obtain ⟨rfl, b, rfl⟩ := hb
          exact ⟨_, bool_mem b, WCov.same, fun _ _ _ => rfl⟩
        · refine ⟨presentWitness c ρ, present_mem (topm p hrep),
            WCov.present (Or.inr ⟨v, rfl, Or.inl hr⟩) (presentWitness_hasPresent c ρ), ?_⟩
          rintro hc b hb'
          cases hb'
          exact absurd ⟨hc, b, rfl⟩ hb
      · have := ((h.single r hrep).2 _).mp hx
        refine ⟨.val r, by simp [witnesses], ?_, fun _ _ _ => this.symm⟩
        rw [this]
        exact WCov.same
      · exact absurd hx ((h.plain f p hrep).1 v hr)
    · have ho := (h.other v hr hl (fun j hj' => hj ⟨j, hj'⟩)).mp hx
      exact same _ (other_mem ho) rfl
  | violation S hS =>
    have hnv : (Outcome.violation S hS).NoValue := fun v h => by cases h
    have hmv : m ≠ .values := by
      intro hmv
      obtain ⟨v, hv⟩ := (hm hmv).1
      cases hv
    have hnb : m = .cond → ∀ b, Outcome.violation S hS = .val (.bool b) → False :=
      fun _ _ h => by cases h
    rcases hrep : a.rep with p | r | ⟨f, p⟩
    · exact ⟨presentWitness c ρ, present_mem hmv, WCov.present (Or.inl hnv)
        (presentWitness_hasPresent c ρ), fun hc b hb => (hnb hc b hb).elim⟩
    · have := ((h.single r hrep).2 _).mp hx
      cases this
    · have hf := ((h.plain f p hrep).2).mp ⟨_, hx, hnv⟩
      subst hf
      have hnp : ¬ (Outcome.violation S hS).HasPresent := by
        intro hp
        obtain ⟨q, hq⟩ := h.top.mpr ⟨_, hx, hp⟩
        rw [hrep] at hq
        cases hq
      exact ⟨finalWitness c ρ, final_mem hmv, WCov.final hnv hnp (finalWitness_noValue c ρ)
        (finalWitness_notPresent c ρ), fun hc b hb => (hnb hc b hb).elim⟩

/-- **Witnesses are real**: every witness of a place with an exact record stands for an outcome of
the place of its class, and a witness that is a value is an outcome of the place. -/
theorem witness_real {ρ : Place} {a : ARec} (h : ARec.Rep w ρ a) (c : Ctx) (m : Mode)
    {o : Outcome}
    (ho : o ∈ witnesses c ρ a.rep m) :
    ∃ x, MayOut w ρ x ∧ WCov x o ∧ ∀ v, o = .val v → x = o := by
  have parts : ∀ o, o ∈ partOuts a.rep.parts → ∃ x, MayOut w ρ x ∧ WCov x o ∧
      ∀ v, o = .val v → x = o := by
    intro o ho
    obtain ⟨v, rfl, hv⟩ := partOuts_cases ho
    refine ⟨.val v, ?_, WCov.same, fun _ _ => rfl⟩
    rcases hv with ⟨j, rfl, hj⟩ | hv | hv
    · exact (h.insts j).mpr hj
    · have hl := h.listsLike v hv
      refine (h.lists v hl).mpr ?_
      rcases hrep : a.rep with p | r | ⟨f, p⟩
      · rw [hrep] at hv
        simp [ARep.parts, h.topLists p hrep] at hv
      · rw [hrep] at hv
        simp [ARep.parts, AParts.empty] at hv
      · rw [hrep] at hv
        exact hv
    · obtain ⟨hr, hl, hi⟩ := h.otherKind v hv
      exact (h.other v hr hl hi).mpr hv
  have presentCase : ∀ p, a.rep = .top p → ∃ x, MayOut w ρ x ∧ WCov x (presentWitness c ρ) ∧
      ∀ v, presentWitness c ρ = .val v → x = presentWitness c ρ := by
    intro p hp
    obtain ⟨x, hx, hxp⟩ := h.top.mp ⟨p, hp⟩
    exact ⟨x, hx, WCov.present (Or.inl (present_noValue hxp)) (presentWitness_hasPresent c ρ),
      fun v hv => by simp [presentWitness, Ctx.raise] at hv⟩
  rcases hrep : a.rep with p | r | ⟨f, p⟩
  · have hpp : ∀ o, o ∈ partOuts p → ∃ x, MayOut w ρ x ∧ WCov x o ∧ ∀ v, o = .val v → x = o :=
      fun o ho => parts o (by rw [hrep]; exact ho)
    rw [hrep] at ho
    cases m with
    | pass =>
      simp only [witnesses, List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact presentCase p hrep
      · exact hpp o ho
    | cond =>
      simp only [witnesses, List.mem_cons] at ho
      rcases ho with rfl | rfl | rfl | ho
      · exact presentCase p hrep
      · obtain ⟨x, hx, hxp⟩ := h.top.mp ⟨p, hrep⟩
        exact ⟨_, MayOut.free hx hxp (fun v hv => by cases hv; exact rigid_bool true), WCov.same,
          fun _ _ => rfl⟩
      · obtain ⟨x, hx, hxp⟩ := h.top.mp ⟨p, hrep⟩
        exact ⟨_, MayOut.free hx hxp (fun v hv => by cases hv; exact rigid_bool false), WCov.same,
          fun _ _ => rfl⟩
      · exact hpp o ho
    | values => exact hpp o ho
  · rw [hrep] at ho
    have ho' : o = .val r := by cases m <;> simpa [witnesses] using ho
    subst ho'
    exact ⟨_, ((h.single r hrep).2 _).mpr rfl, WCov.same, fun _ _ => rfl⟩
  · have hpp : ∀ o, o ∈ partOuts p → ∃ x, MayOut w ρ x ∧ WCov x o ∧ ∀ v, o = .val v → x = o :=
      fun o ho => parts o (by rw [hrep]; exact ho)
    have finalCase : f = true → ∃ x, MayOut w ρ x ∧ WCov x (finalWitness c ρ) ∧
        ∀ v, finalWitness c ρ = .val v → x = finalWitness c ρ := by
      intro hf
      obtain ⟨x, hx, hxn⟩ := ((h.plain f p hrep).2).mpr hf
      have hnp : ¬ x.HasPresent := by
        intro hp
        obtain ⟨q, hq⟩ := h.top.mpr ⟨_, hx, hp⟩
        rw [hrep] at hq
        cases hq
      exact ⟨x, hx, WCov.final hxn hnp (finalWitness_noValue c ρ) (finalWitness_notPresent c ρ),
        fun v hv => absurd hv (finalWitness_noValue c ρ v)⟩
    rw [hrep] at ho
    cases m with
    | values => exact hpp o ho
    | pass =>
      simp only [witnesses, List.mem_append] at ho
      rcases ho with ho | ho
      · cases f with
        | false => simp at ho
        | true =>
          simp only [↓reduceIte, List.mem_singleton] at ho
          subst ho
          exact finalCase rfl
      · exact hpp o ho
    | cond =>
      simp only [witnesses, List.mem_append] at ho
      rcases ho with ho | ho
      · cases f with
        | false => simp at ho
        | true =>
          simp only [↓reduceIte, List.mem_singleton] at ho
          subst ho
          exact finalCase rfl
      · exact hpp o ho

/-! ## The strict fold -/

/-- A rule that reads its operands `ps`, all of them, and applies `op` to their outcomes: what
`AStep` gives at the place, within the depth limit. -/
def OpRule (w : World) (π : Place) (ps : List Place) (op : List Outcome → Option Outcome) : Prop :=
  ∀ M rs o, AStep w M π rs o ↔
    rs = ps ∧ (∃ os, Gets M ps os ∧ op os = some o) ∧ o.DepthLE w.depthLimit

/-- An operation on outcomes that is strict: the violation of the operands when one is not a value
(with a `present` source exactly when an operand has one), and `f` on the values. -/
structure StrictLike (ps : List Place) (op : List Outcome → Option Outcome)
    (f : List Value → Option Outcome) : Prop where
  viol : ∀ os, os.length = ps.length → ¬ os.all Outcome.IsVal = true →
    ∃ o, op os = some o ∧ o.NoValue ∧ (o.HasPresent ↔ ∃ x ∈ os, x.HasPresent)
  vals : ∀ vs, op (vs.map .val) = f vs

/-- The outcomes of a rule over operands that may have them: one memo of outcomes of the operands. -/
def Out (w : World) (ps : List Place) (op : List Outcome → Option Outcome) (o : Outcome) : Prop :=
  ∃ M, (∃ os, Gets M ps os ∧ op os = some o) ∧ Valid w M ps

/-- The outcomes of the operation on values of the operands. -/
def ValOut (w : World) (ps : List Place) (f : List Value → Option Outcome) (o : Outcome) : Prop :=
  ∃ (M : Memo) (vs : List Value), Gets M ps (vs.map .val) ∧ Valid w M ps ∧ f vs = some o

theorem gets_mem_left {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os)
    {ρ : Place} (hρ : ρ ∈ ps) : ∃ x, M ρ = some x := by
  obtain ⟨x, hx⟩ := f2_left (gets_iff.mp h) ρ hρ
  exact ⟨x, hx⟩

theorem gets_mem_right {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os)
    {x : Outcome} (hx : x ∈ os) : ∃ ρ ∈ ps, M ρ = some x := by
  have key : ∀ {ps : List Place} {os : List Outcome},
      List.Forall₂ (fun p o => M p = some o) ps os → x ∈ os → ∃ ρ ∈ ps, M ρ = some x := by
    intro ps os h
    induction h with
    | nil => intro hx; cases hx
    | cons hh _ ih =>
      intro hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, List.mem_cons_self, hh⟩
      · obtain ⟨ρ, hρ, hM⟩ := ih hx
        exact ⟨ρ, List.mem_cons_of_mem _ hρ, hM⟩
  exact key (gets_iff.mp h) hx

theorem gets_len {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    os.length = ps.length :=
  (gets_iff.mp h).length_eq.symm

theorem gets_fun (ch : Place → Outcome) : ∀ ps : List Place,
    Gets (fun r => some (ch r)) ps (ps.map ch)
  | [] => Gets.nil
  | _ :: ps => Gets.cons rfl (gets_fun ch ps)

theorem valid_fun {ch : Place → Outcome} {ps : List Place} (h : ∀ ρ ∈ ps, MayOut w ρ (ch ρ)) :
    Valid w (fun r => some (ch r)) ps := by
  intro r hr o hM
  cases hM
  exact h r hr

theorem all_val : ∀ {os : List Outcome}, (∀ x ∈ os, ∃ v, x = .val v) → ∃ vs : List Value, os = vs.map .val
  | [], _ => ⟨[], rfl⟩
  | x :: os, h => by
    obtain ⟨v, rfl⟩ := h x List.mem_cons_self
    obtain ⟨vs, rfl⟩ := all_val (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨v :: vs, rfl⟩

theorem not_all_val {os : List Outcome} (h : ¬ os.all Outcome.IsVal = true) :
    ∃ x ∈ os, x.NoValue := by
  simp only [List.all_eq_true, not_forall] at h
  obtain ⟨x, hx, hv⟩ := h
  refine ⟨x, hx, fun v he => ?_⟩
  subst he
  simp [Outcome.IsVal] at hv

theorem all_val_isVal (vs : List Value) : (vs.map Outcome.val).all Outcome.IsVal = true := by
  simp [Outcome.IsVal]

theorem combined_some {os : List Outcome} (h : ¬ os.all Outcome.IsVal = true) :
    ∃ o, Outcome.combined os = some o ∧ o.NoValue ∧ (o.HasPresent ↔ ∃ x ∈ os, x.HasPresent) := by
  obtain ⟨x, hx, hxn⟩ := not_all_val h
  have hne : os.flatMap Outcome.sources ≠ [] := by
    cases x with
    | val v => exact absurd rfl (hxn v)
    | violation S hS =>
      intro hnil
      have := List.flatMap_eq_nil_iff.mp hnil _ hx
      simp only [Outcome.sources] at this
      exact hS this
  have h1 : Sources.dedup (os.flatMap Outcome.sources) ≠ [] := by
    intro hd
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    have := (Sources.mem_dedup (ss := os.flatMap Outcome.sources) (x := s)).mpr hs
    rw [hd] at this
    simp at this
  have hc : Outcome.combined os = some (.violation _ h1) := by
    unfold Outcome.combined violationOf
    rw [dite_eq_right_of_eq_false (eq_false h1)]
  refine ⟨_, hc, (fun v hv => by cases hv), ?_⟩
  constructor
  · rintro ⟨s, hs, hp⟩
    obtain ⟨y, hy, hsy⟩ := (combined_src hc).mp hs
    exact ⟨y, hy, s, hsy, hp⟩
  · rintro ⟨y, hy, s, hsy, hp⟩
    exact ⟨s, (combined_src hc).mpr ⟨y, hy, hsy⟩, hp⟩

/-- `strict` is strict. -/
theorem strictLike_strict (ps : List Place) (f : List Value → Option Outcome) :
    StrictLike ps (fun os => strict os f) f where
  viol os _ h := by
    obtain ⟨o, hc, hn, hp⟩ := combined_some h
    refine ⟨o, ?_, hn, hp⟩
    unfold strict
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact hc
  vals vs := by
    unfold strict
    rw [ite_eq_left_of_eq_true _ _ (eq_true (all_val_isVal vs)), Decide.mapM_value.mpr rfl]
    rfl

/-- A size, from the outcome of its row (`Step.sizeOf`), as an operation on one outcome. -/
noncomputable def sizeOp (c : Ctx) (Φ : Frame) (m u : Nat) : List Outcome → Option Outcome
  | [x] => sizeOut c Φ m u x
  | _ => none

/-- A size from the value of its row. -/
noncomputable def sizeVal (c : Ctx) (Φ : Frame) (m u : Nat) : List Value → Option Outcome
  | [v] => sizeOut c Φ m u (.val v)
  | _ => none

/-- `sizeOut` passes a violation on: strict over its one operand. -/
theorem strictLike_size (c : Ctx) (Φ : Frame) (m u : Nat) (ρ : Place) :
    StrictLike [ρ] (sizeOp c Φ m u) (sizeVal c Φ m u) where
  viol os hl h := by
    match os, hl with
    | [x], _ =>
      obtain ⟨y, hy, hyn⟩ := not_all_val h
      simp only [List.mem_singleton] at hy
      subst hy
      cases y with
      | val v => exact absurd rfl (hyn v)
      | violation S hS =>
        refine ⟨_, rfl, hyn, ?_⟩
        constructor
        · intro hp
          exact ⟨_, List.mem_singleton_self _, hp⟩
        · rintro ⟨x, hx, hp⟩
          simp only [List.mem_singleton] at hx
          subst hx
          exact hp
  vals vs := by
    match vs with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => rfl

/-! ### The rules of the strict makers -/

theorem no_bodyOp {Φ : Frame} {x : Expr} (h : x.bodyOp? = none) :
    ∀ l b, (⟨Φ, x⟩ : Place).expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨(⟨Φ, x⟩ : Place).frame, l⟩ := by
  intro l b hb
  simp only at hb
  rw [h] at hb
  cases hb

theorem opRule_prim (Φ : Frame) (op : Op) (es : List Expr) :
    OpRule w ⟨Φ, .prim op es⟩ (es.map fun e => ⟨Φ, e⟩) (fun os => strict os (primOut w.ctx Φ op)) := by
  intro M rs o
  constructor
  · intro hA
    cases hA with
    | step h _ _ hd =>
      cases h with
      | prim hg ho => exact ⟨rfl, ⟨_, hg, ho⟩, hd⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · rintro ⟨rfl, ⟨os, hg, ho⟩, hd⟩
    exact AStep.step (Step.prim hg ho) (not_element_of (fun k h => by cases h))
      (no_bodyOp rfl) hd

theorem opRule_range (Φ : Frame) (lo hi : Expr) :
    OpRule w ⟨Φ, .range lo hi⟩ [⟨Φ, lo⟩, ⟨Φ, hi⟩] (fun os => strict os rangeOut) := by
  intro M rs o
  constructor
  · intro hA
    cases hA with
    | step h _ _ hd =>
      cases h with
      | range hg ho => exact ⟨rfl, ⟨_, hg, ho⟩, hd⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · rintro ⟨rfl, ⟨os, hg, ho⟩, hd⟩
    exact AStep.step (Step.range hg ho) (not_element_of (fun k h => by cases h))
      (no_bodyOp rfl) hd

theorem opRule_lower (Φ : Frame) (e : Expr) :
    OpRule w ⟨Φ, .lower e⟩ [⟨Φ, e⟩] (fun os => strict os (endOut false)) := by
  intro M rs o
  constructor
  · intro hA
    cases hA with
    | step h _ _ hd =>
      cases h with
      | lower hg ho => exact ⟨rfl, ⟨_, hg, ho⟩, hd⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · rintro ⟨rfl, ⟨os, hg, ho⟩, hd⟩
    exact AStep.step (Step.lower hg ho) (not_element_of (fun k h => by cases h))
      (no_bodyOp rfl) hd

theorem opRule_upper (Φ : Frame) (e : Expr) :
    OpRule w ⟨Φ, .upper e⟩ [⟨Φ, e⟩] (fun os => strict os (endOut true)) := by
  intro M rs o
  constructor
  · intro hA
    cases hA with
    | step h _ _ hd =>
      cases h with
      | upper hg ho => exact ⟨rfl, ⟨_, hg, ho⟩, hd⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · rintro ⟨rfl, ⟨os, hg, ho⟩, hd⟩
    exact AStep.step (Step.upper hg ho) (not_element_of (fun k h => by cases h))
      (no_bodyOp rfl) hd

theorem opRule_member (Φ : Frame) (x r : Expr) :
    OpRule w ⟨Φ, .member x r⟩ [⟨Φ, x⟩, ⟨Φ, r⟩] (fun os => strict os memberOut) := by
  intro M rs o
  constructor
  · intro hA
    cases hA with
    | step h _ _ hd =>
      cases h with
      | member hg ho => exact ⟨rfl, ⟨_, hg, ho⟩, hd⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · rintro ⟨rfl, ⟨os, hg, ho⟩, hd⟩
    exact AStep.step (Step.member hg ho) (not_element_of (fun k h => by cases h))
      (no_bodyOp rfl) hd

theorem opRule_violate (Φ : Frame) (g : Nat) (es : List Expr) (ty : Ty) :
    OpRule w ⟨Φ, .violate g es ty⟩ (es.map fun e => ⟨Φ, e⟩)
      (fun os => strict os (fun vs => some (w.ctx.raise Φ (.stated g vs)))) := by
  intro M rs o
  constructor
  · intro hA
    cases hA with
    | step h _ _ hd =>
      cases h with
      | violate hg ho => exact ⟨rfl, ⟨_, hg, ho⟩, hd⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · rintro ⟨rfl, ⟨os, hg, ho⟩, hd⟩
    exact AStep.step (Step.violate hg ho) (not_element_of (fun k h => by cases h))
      (no_bodyOp rfl) hd

theorem opRule_sizeOf {Φ : Frame} {m u : Nat} {D : Definition} {e : Expr}
    (hΦ : Φ = Φ.instance.sizeFrame) (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D)
    (he : D.size m u = some e) :
    OpRule w ⟨Φ, .sizeOf m u⟩ [⟨Φ, e⟩] (sizeOp w.ctx Φ m u) := by
  intro M rs o
  constructor
  · intro hA
    cases hA with
    | step h _ _ hd =>
      cases h with
      | sizeOf _ hD' he' hM ho =>
        rw [hD] at hD'
        cases hD'
        rw [he] at he'
        cases he'
        exact ⟨rfl, ⟨_, Gets.cons hM Gets.nil, ho⟩, hd⟩
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · rintro ⟨rfl, ⟨os, hg, ho⟩, hd⟩
    cases hg with
    | cons hM hr =>
      cases hr
      exact AStep.step (Step.sizeOf hΦ hD he hM ho) (not_element_of (fun k h => by cases h))
        (no_bodyOp rfl) hd

/-! ### The fold over operands -/

/-- What the rule gives and reads, from `Out`: the outcomes within the depth limit, and the
operands whenever it gives one. -/
theorem out_iff {π : Place} {ps : List Place} {op : List Outcome → Option Outcome}
    (hR : OpRule w π ps op) (o : Outcome) :
    (∃ M rs, AStep w M π rs o ∧ Valid w M rs) ↔ Out w ps op o ∧ o.DepthLE w.depthLimit := by
  constructor
  · rintro ⟨M, rs, hA, hV⟩
    obtain ⟨rfl, hg, hd⟩ := (hR M rs o).mp hA
    exact ⟨⟨M, hg, hV⟩, hd⟩
  · rintro ⟨⟨M, hg, hV⟩, hd⟩
    exact ⟨M, ps, (hR M ps o).mpr ⟨rfl, hg, hd⟩, hV⟩

theorem reads_iff {π : Place} {ps : List Place} {op : List Outcome → Option Outcome}
    (hR : OpRule w π ps op) (ρ : Place) :
    (∃ M rs o, AStep w M π rs o ∧ Valid w M rs ∧ ρ ∈ rs) ↔
      (∃ o, Out w ps op o ∧ o.DepthLE w.depthLimit) ∧ ρ ∈ ps := by
  constructor
  · rintro ⟨M, rs, o, hA, hV, hρ⟩
    obtain ⟨rfl, hg, hd⟩ := (hR M rs o).mp hA
    exact ⟨⟨o, ⟨M, hg, hV⟩, hd⟩, hρ⟩
  · rintro ⟨⟨o, ⟨M, hg, hV⟩, hd⟩, hρ⟩
    exact ⟨M, ps, o, (hR M ps o).mpr ⟨rfl, hg, hd⟩, hV, hρ⟩

/-- **Empty**: an operand with no outcome gives none (`any_empty`). -/
theorem fold_empty {ps : List Place} {op : List Outcome → Option Outcome} {ρ : Place}
    (hρ : ρ ∈ ps) (he : ∀ x, ¬ MayOut w ρ x) (o : Outcome) : ¬ Out w ps op o := by
  rintro ⟨M, ⟨os, hg, -⟩, hV⟩
  obtain ⟨x, hx⟩ := gets_mem_left hg hρ
  exact he x (hV ρ hρ x hx)

/-- **Top**: over operands that all have outcomes, an operand that may have a `present` source
gives an outcome with one (`any_top`). -/
theorem fold_top {ps : List Place} {op : List Outcome → Option Outcome}
    {f : List Value → Option Outcome} (hS : StrictLike ps op f)
    (hne : ∀ ρ ∈ ps, ∃ x, MayOut w ρ x) {ρ₀ : Place} (hρ₀ : ρ₀ ∈ ps) (hp : MayBePresent w ρ₀) :
    ∃ o, Out w ps op o ∧ o.HasPresent ∧ o.DepthLE w.depthLimit := by
  obtain ⟨p, hpo, hpp⟩ := hp
  let ch : Place → Outcome := fun r =>
    if r = ρ₀ then p else if h : ∃ x, MayOut w r x then h.choose else p
  have hch : ∀ ρ ∈ ps, MayOut w ρ (ch ρ) := by
    intro ρ hρ
    by_cases h0 : ρ = ρ₀
    · subst h0
      simp [ch, hpo]
    · have h1 : ∃ x, MayOut w ρ x := hne ρ hρ
      simp only [ch, h0, ↓reduceIte, h1, ↓reduceDIte]
      exact h1.choose_spec
  have hmem : p ∈ ps.map ch := List.mem_map.mpr ⟨ρ₀, hρ₀, by simp [ch]⟩
  have hnv : ¬ (ps.map ch).all Outcome.IsVal = true := by
    intro h
    have := List.all_eq_true.mp h _ hmem
    cases p with
    | val v => exact present_noValue hpp v rfl
    | violation => simp [Outcome.IsVal] at this
  obtain ⟨o, ho, hon, hop⟩ := hS.viol _ (by simp) hnv
  refine ⟨o, ⟨_, ⟨_, gets_fun ch ps, ho⟩, valid_fun hch⟩, hop.mpr ⟨p, hmem, hpp⟩, ?_⟩
  exact depth_noValue hon _

/-- **No `present` source but from an operand**: an outcome with a `present` source comes from an
operand that may have one, when the operation on values gives none. -/
theorem fold_present {ps : List Place} {op : List Outcome → Option Outcome}
    {f : List Value → Option Outcome} (hS : StrictLike ps op f)
    (hf : ∀ vs o, f vs = some o → ¬ o.HasPresent) {o : Outcome} (ho : Out w ps op o)
    (hp : o.HasPresent) : ∃ ρ ∈ ps, MayBePresent w ρ := by
  obtain ⟨M, ⟨os, hg, hop⟩, hV⟩ := ho
  by_cases hall : os.all Outcome.IsVal = true
  · obtain ⟨vs, rfl⟩ := all_val (fun x hx => by
      have := List.all_eq_true.mp hall x hx
      cases x with
      | val v => exact ⟨v, rfl⟩
      | violation => simp [Outcome.IsVal] at this)
    rw [hS.vals] at hop
    exact absurd hp (hf vs o hop)
  · obtain ⟨o', ho', -, hpres⟩ := hS.viol os (gets_len hg) hall
    rw [hop] at ho'
    cases ho'
    obtain ⟨x, hx, hxp⟩ := hpres.mp hp
    obtain ⟨ρ, hρ, hM⟩ := gets_mem_right hg hx
    exact ⟨ρ, hρ, x, hV ρ hρ x hM, hxp⟩

/-- **The outcomes**: every outcome comes from the values of the operands, or is a violation from an
operand that may have one. -/
theorem fold_cases {ps : List Place} {op : List Outcome → Option Outcome}
    {f : List Value → Option Outcome} (hS : StrictLike ps op f) {o : Outcome}
    (ho : Out w ps op o) :
    ValOut w ps f o ∨ (o.NoValue ∧ ∃ ρ ∈ ps, ∃ x, MayOut w ρ x ∧ x.NoValue) := by
  obtain ⟨M, ⟨os, hg, hop⟩, hV⟩ := ho
  by_cases hall : os.all Outcome.IsVal = true
  · obtain ⟨vs, rfl⟩ := all_val (fun x hx => by
      have := List.all_eq_true.mp hall x hx
      cases x with
      | val v => exact ⟨v, rfl⟩
      | violation => simp [Outcome.IsVal] at this)
    rw [hS.vals] at hop
    exact Or.inl ⟨M, vs, hg, hV, hop⟩
  · obtain ⟨o', ho', hon, -⟩ := hS.viol os (gets_len hg) hall
    rw [hop] at ho'
    cases ho'
    obtain ⟨x, hx, hxn⟩ := not_all_val hall
    obtain ⟨ρ, hρ, hM⟩ := gets_mem_right hg hx
    exact Or.inr ⟨hon, ρ, hρ, x, hV ρ hρ x hM, hxn⟩

/-- **Violations**: over operands that all have outcomes, a violation of an operand gives a
violation (`any_final`), and the values may give one. -/
theorem fold_violation {ps : List Place} {op : List Outcome → Option Outcome}
    {f : List Value → Option Outcome} (hS : StrictLike ps op f)
    (hne : ∀ ρ ∈ ps, ∃ x, MayOut w ρ x) :
    (∃ o, Out w ps op o ∧ o.NoValue) ↔
      (∃ ρ ∈ ps, ∃ x, MayOut w ρ x ∧ x.NoValue) ∨ ∃ o, ValOut w ps f o ∧ o.NoValue := by
  constructor
  · rintro ⟨o, ho, hon⟩
    rcases fold_cases hS ho with hv | ⟨-, h⟩
    · exact Or.inr ⟨o, hv, hon⟩
    · exact Or.inl h
  · rintro (⟨ρ₀, hρ₀, x₀, hx₀, hxn⟩ | ⟨o, ⟨M, vs, hg, hV, hf⟩, hon⟩)
    · let ch : Place → Outcome := fun r =>
        if r = ρ₀ then x₀ else if h : ∃ x, MayOut w r x then h.choose else x₀
      have hch : ∀ ρ ∈ ps, MayOut w ρ (ch ρ) := by
        intro ρ hρ
        by_cases h0 : ρ = ρ₀
        · subst h0
          simp [ch, hx₀]
        · have h1 : ∃ x, MayOut w ρ x := hne ρ hρ
          simp only [ch, h0, ↓reduceIte, h1, ↓reduceDIte]
          exact h1.choose_spec
      have hmem : x₀ ∈ ps.map ch := List.mem_map.mpr ⟨ρ₀, hρ₀, by simp [ch]⟩
      have hnv : ¬ (ps.map ch).all Outcome.IsVal = true := by
        intro h
        have := List.all_eq_true.mp h _ hmem
        cases x₀ with
        | val v => exact hxn v rfl
        | violation => simp [Outcome.IsVal] at this
      obtain ⟨o, ho, hon, -⟩ := hS.viol _ (by simp) hnv
      exact ⟨o, ⟨_, ⟨_, gets_fun ch ps, ho⟩, valid_fun hch⟩, hon⟩
    · exact ⟨o, ⟨M, ⟨_, hg, by rw [hS.vals]; exact hf⟩, hV⟩, hon⟩

theorem values_wit {c : Ctx} {ρ : Place} {a : ARep} {o : Outcome}
    (h : o ∈ witnesses c ρ a .values) : ∃ v, o = .val v := by
  cases a with
  | top p =>
    obtain ⟨v, rfl, -⟩ := partOuts_cases (by simpa [witnesses] using h)
    exact ⟨v, rfl⟩
  | single r =>
    simp only [witnesses, List.mem_singleton] at h
    exact ⟨r, h⟩
  | plain f p =>
    obtain ⟨v, rfl, -⟩ := partOuts_cases (by simpa [witnesses] using h)
    exact ⟨v, rfl⟩

/-- **Values**: over operands that are not `Top` with exact records, the outcomes of the operation
on values are those of the memos of values witnesses (`search` in the mode `values`). -/
theorem fold_values {ps : List Place} {op : List Outcome → Option Outcome}
    {f : List Value → Option Outcome} (hS : StrictLike ps op f) (c : Ctx) {A : Place → ARec}
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (A ρ)) (hnt : ∀ ρ ∈ ps, ∀ p, (A ρ).rep ≠ .top p) (o : Outcome) :
    ValOut w ps f o ↔
      ∃ M, (∀ ρ ∈ ps, ∃ x, M ρ = some x ∧ x ∈ witnesses c ρ (A ρ).rep .values) ∧
        ∃ os, Gets M ps os ∧ op os = some o := by
  constructor
  · rintro ⟨M, vs, hg, hV, hf⟩
    refine ⟨M, fun ρ hρ => ?_, _, hg, by rw [hS.vals]; exact hf⟩
    obtain ⟨v, hv⟩ := f2_left (List.forall₂_map_right_iff.mp (gets_iff.mp hg)) ρ hρ
    have hmo := hV ρ hρ _ hv
    obtain ⟨o', ho', hc, -⟩ := witness_cover (hA ρ hρ) hmo .values
      (fun _ => ⟨⟨v, rfl⟩, hnt ρ hρ⟩) c
    obtain ⟨v', rfl⟩ := values_wit ho'
    refine ⟨_, hv, ?_⟩
    cases hc with
    | same => exact ho'
    | present _ hp => exact absurd rfl (present_noValue hp v')
    | final hx => exact absurd rfl (hx v)
  · rintro ⟨M, hW, os, hg, hop⟩
    have hvals : ∀ x ∈ os, ∃ v, x = .val v := by
      intro x hx
      obtain ⟨ρ, hρ, hM⟩ := gets_mem_right hg hx
      obtain ⟨x', hx', hw⟩ := hW ρ hρ
      rw [hM] at hx'
      cases hx'
      exact values_wit hw
    obtain ⟨vs, rfl⟩ := all_val hvals
    refine ⟨M, vs, hg, ?_, by rw [← hS.vals]; exact hop⟩
    intro r hr o' hM
    obtain ⟨x, hx, hw⟩ := hW r hr
    rw [hM] at hx
    cases hx
    obtain ⟨x', hx', -, he⟩ := witness_real (hA r hr) c .values hw
    obtain ⟨v, rfl⟩ := values_wit hw
    rw [← he v rfl]
    exact hx'

/-! ### The operations on values give no `present` source -/

theorem raise_notPresent {c : Ctx} {Φ : Frame} {r : Requirement} (hr : r ≠ .present) :
    ¬ (c.raise Φ r).HasPresent := by
  rintro ⟨s, hs, hp⟩
  simp only [Ctx.raise, Outcome.sources, List.mem_singleton] at hs
  subst hs
  exact hr hp

theorem val_notPresent (v : Value) : ¬ (Outcome.val v).HasPresent := by
  rintro ⟨s, hs, -⟩
  simp [Outcome.sources] at hs

theorem primOut_notPresent (c : Ctx) (Φ : Frame) (op : Op) (vs : List Value) (o : Outcome)
    (h : primOut c Φ op vs = some o) : ¬ o.HasPresent := by
  unfold primOut at h
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | ok v => exact val_notPresent v
  | error cause =>
    refine raise_notPresent ?_
    cases cause <;> simp [Cause.requirement]

theorem rangeOut_notPresent (vs : List Value) (o : Outcome) (h : rangeOut vs = some o) :
    ¬ o.HasPresent := by
  match vs, h with
  | [_, _], h =>
    cases h
    exact val_notPresent _

theorem endOut_notPresent (upper : Bool) (vs : List Value) (o : Outcome)
    (h : endOut upper vs = some o) : ¬ o.HasPresent := by
  match vs, h with
  | [.range _ _], h =>
    cases h
    exact val_notPresent _

theorem memberOut_notPresent (vs : List Value) (o : Outcome) (h : memberOut vs = some o) :
    ¬ o.HasPresent := by
  match vs, h with
  | [x, .range lo hi], h =>
    simp only [memberOut] at h
    split at h
    · cases h
      exact val_notPresent _
    · cases h

theorem stated_notPresent (c : Ctx) (Φ : Frame) (g : Nat) (vs : List Value) (o : Outcome)
    (h : some (c.raise Φ (.stated g vs)) = some o) : ¬ o.HasPresent := by
  cases h
  exact raise_notPresent (by simp)

theorem sizeVal_notPresent (c : Ctx) (Φ : Frame) (m u : Nat) (vs : List Value) (o : Outcome)
    (h : sizeVal c Φ m u vs = some o) : ¬ o.HasPresent := by
  match vs, h with
  | [v], h =>
    simp only [sizeVal, sizeOut] at h
    split at h
    · split at h
      · cases h
        exact raise_notPresent (by simp)
      · cases h
        exact val_notPresent _
    · cases h

/-! ### The values of the strict makers are rigid

The Rust fold gives `Top(empty parts)` when an operand is `Top`: the maker may then have every
violation and rigid value, and no instance, list or other value. Its values are rigid: `prim` by the
primitives, `member` a boolean, `violate` none, `sizeOf` a number, and `range`, `lower`, `upper` by
the typing of the world (TS) at a good place. -/

theorem prim_rigid {Φ : Frame} {op : Op} {es : List Expr} {M : Memo} {rs : List Place} {v : Value}
    (hA : AStep w M ⟨Φ, .prim op es⟩ rs (.val v)) : v.Rigid := by
  obtain ⟨-, ⟨os, -, ho⟩, -⟩ := (opRule_prim Φ op es M rs _).mp hA
  obtain ⟨vs, -, hf⟩ := strict_val_of ho
  exact TS.GivenP.primOut_rigid hf

theorem member_rigid {Φ : Frame} {x r : Expr} {M : Memo} {rs : List Place} {v : Value}
    (hA : AStep w M ⟨Φ, .member x r⟩ rs (.val v)) : v.Rigid := by
  obtain ⟨-, ⟨os, -, ho⟩, -⟩ := (opRule_member Φ x r M rs _).mp hA
  obtain ⟨vs, -, hf⟩ := strict_val_of ho
  match vs, hf with
  | [_, .range lo hi], hf =>
    simp only [memberOut] at hf
    split at hf
    · simp only [Option.some.injEq, Outcome.val.injEq] at hf
      subst hf
      exact rigid_bool _
    · cases hf

theorem violate_noValue {Φ : Frame} {g : Nat} {es : List Expr} {ty : Ty} {M : Memo}
    {rs : List Place} {v : Value} (hA : AStep w M ⟨Φ, .violate g es ty⟩ rs (.val v)) : False := by
  obtain ⟨-, ⟨os, -, ho⟩, -⟩ := (opRule_violate Φ g es ty M rs _).mp hA
  obtain ⟨vs, -, hf⟩ := strict_val_of ho
  simp [Ctx.raise] at hf

theorem sizeOf_rigid {Φ : Frame} {m u : Nat} {M : Memo} {rs : List Place} {v : Value}
    (hA : AStep w M ⟨Φ, .sizeOf m u⟩ rs (.val v)) : v.Rigid := by
  cases hA with
  | step h _ _ _ =>
    cases h with
    | sizeOf _ _ _ _ ho => exact QuerySimGiven.sizeOut_val ho
  | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h

theorem range_rigid {A : Annotations} {L : Limits} (H : TS.Hyp w A L) {Φ : Frame} {lo hi : Expr}
    (hg : GoodP w A ⟨Φ, .range lo hi⟩) {M : Memo} {rs : List Place} {v : Value}
    (hA : AStep w M ⟨Φ, .range lo hi⟩ rs (.val v)) (hV : Valid w M rs) : v.Rigid := by
  by_contra hnr
  have hm : MayOut w ⟨Φ, .range lo hi⟩ (.val v) := MayOut.step hA hV
  obtain ⟨d, Γ, ns, a, hP⟩ := good_placeTyW hg
  obtain ⟨T, hT⟩ := occTyped w.ctx A L d Γ ns _ a H.setup hP.1 (by simp [Expr.IsSizeOf])
  obtain ⟨T0, -, hP0⟩ := Typed.principal hT
  cases hP0 with
  | range hlo hhi =>
    have hv := TS.mayOut_ok H hm v rfl hnr d Γ ns a hP _ (Typed.range hlo hhi)
    exact hnr (TS.GivenP.rigid_of_scalar hv rfl)

theorem lower_rigid {A : Annotations} {L : Limits} (H : TS.Hyp w A L) {Φ : Frame} {e : Expr}
    (hg : GoodP w A ⟨Φ, .lower e⟩) {M : Memo} {rs : List Place} {v : Value}
    (hA : AStep w M ⟨Φ, .lower e⟩ rs (.val v)) (hV : Valid w M rs) : v.Rigid := by
  by_contra hnr
  have hm : MayOut w ⟨Φ, .lower e⟩ (.val v) := MayOut.step hA hV
  obtain ⟨d, Γ, ns, a, hP⟩ := good_placeTyW hg
  obtain ⟨T, hT⟩ := occTyped w.ctx A L d Γ ns _ a H.setup hP.1 (by simp [Expr.IsSizeOf])
  obtain ⟨T0, -, hP0⟩ := Typed.principal hT
  cases hP0 with
  | lower hx =>
    have hv := TS.mayOut_ok H hm v rfl hnr d Γ ns a hP _ (Typed.lower hx)
    exact hnr (TS.GivenP.rigid_of_scalar hv (TS.GivenP.rangeOf_instDefs _))

theorem upper_rigid {A : Annotations} {L : Limits} (H : TS.Hyp w A L) {Φ : Frame} {e : Expr}
    (hg : GoodP w A ⟨Φ, .upper e⟩) {M : Memo} {rs : List Place} {v : Value}
    (hA : AStep w M ⟨Φ, .upper e⟩ rs (.val v)) (hV : Valid w M rs) : v.Rigid := by
  by_contra hnr
  have hm : MayOut w ⟨Φ, .upper e⟩ (.val v) := MayOut.step hA hV
  obtain ⟨d, Γ, ns, a, hP⟩ := good_placeTyW hg
  obtain ⟨T, hT⟩ := occTyped w.ctx A L d Γ ns _ a H.setup hP.1 (by simp [Expr.IsSizeOf])
  obtain ⟨T0, -, hP0⟩ := Typed.principal hT
  cases hP0 with
  | upper hx =>
    have hv := TS.mayOut_ok H hm v rfl hnr d Γ ns a hP _ (Typed.upper hx)
    exact hnr (TS.GivenP.rigid_of_scalar hv (TS.GivenP.rangeOf_instDefs _))

end AbsStep

end Lemma.Ir
