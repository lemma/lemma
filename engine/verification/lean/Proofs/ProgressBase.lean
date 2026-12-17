module
public import Proofs.StructuralSetup
public import Proofs.OccurrenceShape
public import Proofs.ProgressSpec
public import Proofs.ReadsSupExists

/-! Progress (theorem 2): the environment of a step and what every case uses of it.

`PEnvB` bundles what the existence of the step of a framed place has: the plan and the request, the
facts about the order (`ReadsLowerSpec`), a memo of typed outcomes of framed places that is none
outside the places below the place and has an outcome for every framed place below it. `PEnv` adds
that the outcomes of the memo obey the rule, of which only the walk to the instance at a path uses a
part (`givenSupplied`, `WalkRules` of `Proofs/ProgressGiven.lean`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- The environment of a step without the rules of the memo: every case but the supplied value of a
`given` needs no more. -/
structure PEnvB (c : Ctx) (A : Annotations) (Lower : Place → Place → Prop) (Fr : Place → Prop) (Inv : Memo → Place → Prop)
    (π : Place) (M : Memo) : Prop where
  setup : StructuralSetup c A
  spec : ReadsLowerSpec c A Lower Fr Inv
  inv : Inv M π
  minv : ∀ π' o, M π' = some o → Inv M π'
  memo : MemoOk c A Lower π M
  defd : ∀ π', FramedGFor .structural c A π' → Fr π' → Lower π' π → ∃ o, M π' = some o
  memoFr : ∀ π' o, M π' = some o → Fr π'

/-- The environment of a step: `PEnvB`, and every outcome of the memo obeys the rule of its place. -/
structure PEnv (c : Ctx) (A : Annotations) (Lower : Place → Place → Prop) (Fr : Place → Prop) (Inv : Memo → Place → Prop)
    (π : Place) (M : Memo) : Prop extends PEnvB c A Lower Fr Inv π M where
  rules : ∀ π' o, M π' = some o → ∃ rs, Step c M π' rs o

variable {c : Ctx} {A : Annotations} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

/-- The outcome of a framed place below the place: it has one, framed and typed. -/
theorem PEnvB.get (E : PEnvB c A Lower Fr Inv π M) {r : Place} (hg : FramedGFor .structural c A r) (hf : Fr r) (hl : Lower r π) :
    ∃ o, M r = some o ∧ OkO c A r o := by
  obtain ⟨o, ho⟩ := E.defd r hg hf hl
  exact ⟨o, ho, (E.memo.2 r o ho).2⟩

/-- The outcome of a place is typed by every typing of its expression. -/
def OutTy (c : Ctx) (A : Annotations) (Φ : Frame) (d : Nat) (Γ : Scope) (ns : List Nat) (p : Expr)
    (o : Outcome) : Prop :=
  ∀ (pa : Ann) (T : Ty), Occ c.prog A d Γ ns p pa → Typed c.prog Γ p T →
    OutcomeTyFor .structural c.prog A Φ T pa.length o

theorem zip_mem' {α β : Type} {x : α} {l : List α} {l' : List β} (hx : x ∈ l)
    (hl : l.length = l'.length) : ∃ y, (x, y) ∈ l.zip l' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine ⟨l'[i]'(by omega), List.mem_iff_getElem.2 ⟨i, ?_, ?_⟩⟩
  · simp [List.length_zip]; omega
  · simp

/-- A part of a typed expression that has no body and is no `given` is a typed place in the same
frame and scope. -/
theorem part_at {Φ : Frame} {e p : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty}
    (hS : StructuralSetup c A) (h : At c A Φ e d Γ ns a T) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    (hp : p ∈ e.parts) : ∃ (pa : Ann) (Tp : Ty), At c A Φ p d Γ ns pa Tp := by
  obtain ⟨hF, hocc, ht⟩ := h
  have hlen := hocc.arity hS.shaped
  obtain ⟨pa, hpa⟩ := zip_mem' hp hlen.symm
  obtain ⟨T', -, hP⟩ := Typed.principal ht
  obtain ⟨Tp, hTp⟩ := parts_typed hP hn hg hp
  exact ⟨pa, Tp, hF, Occ.part hocc hpa hn hg, hTp⟩

/-- The operand of an operator with a body is a typed place in the same frame and scope. -/
theorem operand_at {Φ : Frame} {e l b : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    {T : Ty} (hS : StructuralSetup c A) (h : At c A Φ e d Γ ns a T) (hb : e.bodyOp? = some (l, b)) :
    ∃ (al ab : Ann) (E : Elem), a.parts = [al, ab] ∧ At c A Φ l d Γ ns al (.list E) := by
  obtain ⟨hF, hocc, ht⟩ := h
  have hlen := hocc.arity hS.shaped
  have hparts := Expr.parts_of_bodyOp hb
  rw [hparts] at hlen
  obtain ⟨al, ab, hpa⟩ : ∃ al ab, a.parts = [al, ab] := by
    match hh : a.parts, hlen with
    | [al, ab], _ => exact ⟨al, ab, rfl⟩
  obtain ⟨T', -, hP⟩ := Typed.principal ht
  obtain ⟨E0, T0, hl, -⟩ := bodyOp_typed hP hb
  exact ⟨al, ab, E0, hpa, hF, Occ.operand hocc hb hpa, hl⟩

/-- The outcome of a part: it is typed by every typing of the part. -/
theorem PEnvB.part_get (E : PEnvB c A Lower Fr Inv π M) {Φ : Frame} {e p : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (hna : ∀ f n args, e ≠ .apply f n args)
    (hp : p ∈ e.parts) :
    ∃ o, M ⟨Φ, p⟩ = some o ∧ OutTy c A Φ d Γ ns p o := by
  obtain ⟨pa, Tp, hat⟩ := part_at E.setup h hn hg hp
  have hl : Lower ⟨Φ, p⟩ π ∧ Fr ⟨Φ, p⟩ := by subst hπ; exact E.spec.part Φ e p d Γ ns a T M E.inv E.minv h hn hg hna hp
  obtain ⟨o, ho, hok⟩ := E.get (FramedG.of_typed ⟨d, Γ, pa, ns, hat.1, hat.2.1, Tp, hat.2.2⟩) hl.2 hl.1
  exact ⟨o, ho, fun pa' T' hocc' ht' => hok.1 d Γ pa' ns T' hat.1 hocc' ht'⟩

/-- The outcomes of the parts, as a function. -/
theorem PEnvB.parts_out (E : PEnvB c A Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (hna : ∀ f n args, e ≠ .apply f n args) :
    ∃ out : Expr → Outcome, ∀ p ∈ e.parts, M ⟨Φ, p⟩ = some (out p) ∧ OutTy c A Φ d Γ ns p (out p) := by
  have : Nonempty Outcome := ⟨.val (.bool true)⟩
  have key : ∀ p, ∃ o, p ∈ e.parts → M ⟨Φ, p⟩ = some o ∧ OutTy c A Φ d Γ ns p o := by
    intro p
    by_cases hp : p ∈ e.parts
    · obtain ⟨o, ho, hty⟩ := E.part_get hπ h hn hg hna hp
      exact ⟨o, fun _ => ⟨ho, hty⟩⟩
    · exact ⟨.val (.bool true), fun h' => absurd h' hp⟩
  choose out hout using key
  exact ⟨out, hout⟩

/-- A list of places each with an outcome in the memo are read. -/
theorem gets_map {Φ : Frame} {es : List Expr} {out : Expr → Outcome}
    (h : ∀ p ∈ es, M ⟨Φ, p⟩ = some (out p)) :
    Gets M (es.map fun e => (⟨Φ, e⟩ : Place)) (es.map out) := by
  induction es with
  | nil => exact Gets.nil
  | cons p es ih =>
    exact Gets.cons (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- A value of an outcome typed at an element type is of it, when the type is not one of an instance. -/
theorem ValTy.ofElem {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {E : Elem} {n : Nat}
    (h : ValTyFor .structural P A Φ v (.elem E) n) (hE : (∀ s, E ≠ .inst s) ∧ ∀ d, E ≠ .row d) : v.OfElem E := by
  cases h with
  | scalar h => exact h
  | inst => exact absurd rfl (hE.1 _)
  | row => exact absurd rfl (hE.2 _)

/-! ## What the step of a place reads

The proof of the step of each family is stated once, over what it reads (`StepReads`): a predicate
`Rd` that every place read obeys, an outcome in the memo at each place it may read, and the shapes of
the values of its parts and bodies (`VSh`). Progress (`step_exists`) gives it with `Rd` "lower and
framed" from `PEnvB` (`PEnvB.reads`); the search of the query (`Proofs/Query/RustSearchTotalBase.lean`)
gives it with `Rd` true from a total memo typed in the world. -/

/-- What the steps use of a value of a type: a value of an element type that holds no instance is of
it, a value of the type of the instances of some definitions is an instance of one of them, and a value
of a list type is a list, and a value of a table type is a table. `ValTy` and `ValTyW` both give
it. -/
def VSh (v : Value) : Ty → Prop
  | .elem E => (E.NoInstance → v.OfElem E) ∧ ∀ S, E = .inst S → ∃ j, v = .inst j ∧ j.definition ∈ S
  | .list _ => ∃ ts, v.asList? = some ts
  | .keyed _ _ => ∃ rows, v = .keyed rows

theorem VSh.of_valTy {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {T : Ty} {n : Nat}
    (h : ValTyFor .structural P A Φ v T n) : VSh v T := by
  cases h with
  | scalar h =>
    refine ⟨fun _ => h, fun S hS => ?_⟩
    subst hS
    cases v <;> simp [Value.OfElem] at h
  | list => exact ⟨_, rfl⟩
  | keyed => exact ⟨_, rfl⟩
  | keyedList => exact ⟨_, rfl⟩
  | inst _ hs => exact ⟨fun h => absurd h (by simp [Elem.NoInstance]), fun S hS => by cases hS; exact ⟨_, rfl, hs⟩⟩
  | row => exact ⟨fun h => absurd h (by simp [Elem.NoInstance]), fun S hS => by cases hS⟩

theorem VSh.ofElem {v : Value} {E : Elem} (h : VSh v (.elem E)) (hE : E.NoInstance) : v.OfElem E :=
  h.1 hE

theorem VSh.bool {v : Value} (h : VSh v (.elem .boolean)) : ∃ x : Bool, v = .bool x := by
  have h' := h.ofElem (by simp [Elem.NoInstance])
  cases v <;> simp [Value.OfElem] at h'
  exact ⟨_, rfl⟩

/-- What the step of the place `⟨Φ, e⟩`, its expression typed in the scope `Γ`, reads: every place
that its rule may read obeys `Rd` and has an outcome in the memo, the values of its parts and of its
bodies have the shapes of their types, and the memo gives literals their numbers. -/
structure StepReads (c : Ctx) (M : Memo) (Rd : Place → Prop) (Φ : Frame) (e : Expr) (Γ : Scope) :
    Prop where
  typed : ∃ T, Typed c.prog Γ e T
  defn : Φ.instance.definition = Γ.definition
  blen : Φ.binders.length = Γ.binders.length
  /-- The memo gives literals their numbers, read by a primitive. -/
  lit : ∀ op es, e = .prim op es → LitMemo M
  /-- A part of an expression with no body that is no `given` and no application. -/
  part : e.bodyOp? = none → ¬ e.IsGiven → (∀ f n args, e ≠ .apply f n args) → ∀ p ∈ e.parts,
    Rd ⟨Φ, p⟩ ∧ ∃ o, M ⟨Φ, p⟩ = some o ∧ ∀ v, o = .val v → ∀ T, Typed c.prog Γ p T → VSh v T
  /-- The list operand of an operator with a body. -/
  operand : ∀ l b, e.bodyOp? = some (l, b) →
    Rd ⟨Φ, l⟩ ∧ ∃ o, M ⟨Φ, l⟩ = some o ∧ ∀ v, o = .val v → ∀ T, Typed c.prog Γ l T → VSh v T
  /-- The body of an operator at the element at the position `j + 1` of the list of its operand. -/
  body : ∀ (l b : Expr) (v : Value) (ts : List Thunk) (j : Nat) (t : Thunk) (E0 : Elem),
    e.bodyOp? = some (l, b) → M ⟨Φ, l⟩ = some (.val v) → Typed c.prog Γ l (.list E0) →
    v.asList? = some ts → ts[j]? = some t →
    Rd ⟨Φ.extend e t (j + 1), b⟩ ∧ ∃ o, M ⟨Φ.extend e t (j + 1), b⟩ = some o ∧
      ∀ u, o = .val u → ∀ T, Typed c.prog (Γ.push (.elem E0)) b T → VSh u T
  /-- The member of the instance of the frame that a name reads. -/
  name : ∀ (l : Nat) (D : Definition) (m : MemberDecl), e = .name l →
    c.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    Rd ⟨Φ.instance.frame l, m.expr⟩ ∧ ∃ o, M ⟨Φ.instance.frame l, m.expr⟩ = some o
  /-- The place of the thunk of a binder, when it is an expression. -/
  binder : ∀ (k : Nat) (e' : Expr) (Φ' : Frame), e = .binder k → k < Γ.binders.length →
    Φ.binders[k]? = some (.pending e' Φ') → Rd ⟨Φ', e'⟩ ∧ ∃ o, M ⟨Φ', e'⟩ = some o
  /-- The member of the instance that the operand of a projection has. -/
  project : ∀ (e1 : Expr) (l : Nat) (ss : Finset Nat) (ty : Ty) (j : Instance) (D : Definition)
    (m : MemberDecl), e = .project e1 l ss ty → M ⟨Φ, e1⟩ = some (.val (.inst j)) →
    c.prog.definitions[j.definition]? = some D → D.member l = some m →
    Rd ⟨j.frame l, m.expr⟩ ∧ ∃ o, M ⟨j.frame l, m.expr⟩ = some o
  /-- The place of an element of the list that `first`, `last` or `find` forces, when it is an
  expression. -/
  element : ∀ (l : Expr) (v : Value) (ts : List Thunk) (e' : Expr) (Φ' : Frame),
    (e = .first l ∨ e = .last l ∨ ∃ cond, e = .find l cond) → M ⟨Φ, l⟩ = some (.val v) →
    v.asList? = some ts → .pending e' Φ' ∈ ts → Rd ⟨Φ', e'⟩ ∧ ∃ o, M ⟨Φ', e'⟩ = some o
  /-- The place of the size of a unit in an instance that a factor of a unit has, a number greater
  than zero when a value. -/
  unitSize : ∀ (fs : List (Expr × Nat × Nat × Int)) (f : Expr × Nat × Nat × Int) (j : Instance),
    e = .unit fs → f ∈ fs → M ⟨Φ, f.1⟩ = some (.val (.inst j)) →
    (∃ (D : Definition) (e' : Expr), c.prog.definitions[j.definition]? = some D ∧
      D.size f.2.1 f.2.2.1 = some e') →
    Rd ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩ ∧ ∃ o, M ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩ = some o ∧
      ∀ v, o = .val v → ∃ x, scaleFactor v = some x

/-- The parts of a `StepReads`, as a function of outcomes. -/
theorem StepReads.parts_out {c : Ctx} {M : Memo} {Rd : Place → Prop} {Φ : Frame} {e : Expr}
    {Γ : Scope} (G : StepReads c M Rd Φ e Γ) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    (hna : ∀ f n args, e ≠ .apply f n args) :
    ∃ out : Expr → Outcome, ∀ p ∈ e.parts, Rd ⟨Φ, p⟩ ∧ M ⟨Φ, p⟩ = some (out p) ∧
      ∀ v, out p = .val v → ∀ T, Typed c.prog Γ p T → VSh v T := by
  have : Nonempty Outcome := ⟨.val (.bool true)⟩
  have key : ∀ p, ∃ o, p ∈ e.parts → Rd ⟨Φ, p⟩ ∧ M ⟨Φ, p⟩ = some o ∧
      ∀ v, o = .val v → ∀ T, Typed c.prog Γ p T → VSh v T := by
    intro p
    by_cases hp : p ∈ e.parts
    · obtain ⟨hr, o, ho, hty⟩ := G.part hn hg hna p hp
      exact ⟨o, fun _ => ⟨hr, ho, hty⟩⟩
    · exact ⟨.val (.bool true), fun h' => absurd h' hp⟩
  choose out hout using key
  exact ⟨out, hout⟩

theorem memberTy_some {P : Program} {d l : Nat} {T : Ty} (h : P.memberTy d l = some T) :
    ∃ (D : Definition) (m : MemberDecl), P.definitions[d]? = some D ∧ D.member l = some m ∧
      m.ty = T := by
  unfold Program.memberTy at h
  cases hD : P.definitions[d]? with
  | none => simp [hD] at h
  | some D =>
    cases hm : D.member l with
    | none => simp [hD, hm] at h
    | some m =>
      simp only [hD, hm, Option.bind_some, Option.map_some, Option.some.injEq] at h
      exact ⟨D, m, rfl, hm, h⟩

/-- The operand of an operator with a body: an outcome in the memo, typed, and lower. -/
theorem PEnvB.operand_get (E : PEnvB c A Lower Fr Inv π M) {Φ : Frame} {e l b : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hb : e.bodyOp? = some (l, b)) :
    ∃ o, M ⟨Φ, l⟩ = some o ∧ OutTy c A Φ d Γ ns l o ∧ (Lower ⟨Φ, l⟩ π ∧ Fr ⟨Φ, l⟩) := by
  subst hπ
  obtain ⟨al, ab, E0, hpa, hat⟩ := operand_at E.setup h hb
  have hl := E.spec.operand Φ e l b d Γ ns a T M E.inv E.minv h hb
  obtain ⟨o, ho, hok⟩ := E.get (FramedG.of_typed ⟨d, Γ, al, ns, hat.1, hat.2.1, _, hat.2.2⟩) hl.2 hl.1
  exact ⟨o, ho, fun pa' T' hocc' ht' => hok.1 d Γ pa' ns T' hat.1 hocc' ht', hl⟩

/-- The list of an operand typed by a list type: its elements are typed. -/
theorem PEnvB.list_elems {Φ : Frame} {d : Nat} {Γ : Scope} {ns : List Nat} {l : Expr} {o : Outcome}
    {El : Elem} {pa : Ann} (hocc : Occ c.prog A d Γ ns l pa) (hl : Typed c.prog Γ l (.list El))
    (hty : OutTy c A Φ d Γ ns l o) {v : Value} (hv : o = .val v) {ts : List Thunk}
    (hva : v.asList? = some ts) : ∀ t ∈ ts, ThunkTyFor .structural c.prog A Φ t (.elem El) 0 := by
  subst hv
  obtain ⟨ts', hts', -, hth⟩ := (hty pa _ hocc hl : ValTyFor .structural c.prog A Φ v (.list El) pa.length).asList
  rw [hva] at hts'
  cases hts'
  exact hth

/-- **What the step of a framed place below which the memo is defined reads**: `PEnvB` gives it, with
the places read lower and framed. -/
theorem PEnvB.reads (E : PEnvB c A Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T) :
    StepReads c M (fun r => Lower r π ∧ Fr r) Φ e Γ := by
  subst hπ
  have hh := h
  obtain ⟨hF, hocc, ht⟩ := h
  obtain ⟨hw, hi, hd, hlen, hn, hb⟩ : (∀ T ∈ Γ.binders, T.WF c.prog Γ.definition) ∧
      InstTyFor .structural c.prog A Φ.instance ∧ Φ.instance.definition = Γ.definition ∧
      Φ.binders.length = Γ.binders.length ∧ ns.length = Γ.binders.length ∧
      ∀ p ∈ Φ.binders.zip (Γ.binders.zip ns), ThunkTyFor .structural c.prog A Φ p.1 p.2.1 p.2.2 := by
    cases hF with
    | mk hw hi hd hl hn hb => exact ⟨hw, hi, hd, hl, hn, hb⟩
  have hsnd : SoundInFor .structural c A M := OkO.sound fun π' o ho => (E.memo.2 π' o ho).2
  refine
    { typed := ⟨T, ht⟩
      defn := hd
      blen := hlen
      lit := fun _ _ _ => OkO.lit fun π' o ho => (E.memo.2 π' o ho).2
      part := ?_
      operand := ?_
      body := ?_
      name := ?_
      binder := ?_
      project := ?_
      element := ?_
      unitSize := ?_ }
  · intro hn' hg hna p hp
    obtain ⟨o, ho, hty⟩ := E.part_get rfl hh hn' hg hna hp
    obtain ⟨pa, Tp, hat⟩ := part_at E.setup hh hn' hg hp
    refine ⟨E.spec.part Φ e p d Γ ns a T M E.inv E.minv hh hn' hg hna hp, o, ho, ?_⟩
    intro v hv T' hT'
    subst hv
    exact VSh.of_valTy (hty pa T' hat.2.1 hT')
  · intro l b hb'
    obtain ⟨o, ho, hty, hlow⟩ := E.operand_get rfl hh hb'
    obtain ⟨al, ab, E0, hpa, hat⟩ := operand_at E.setup hh hb'
    refine ⟨hlow, o, ho, ?_⟩
    intro v hv T' hT'
    subst hv
    exact VSh.of_valTy (hty al T' hat.2.1 hT')
  · intro l b v ts j t E0 hb' hl hlT hva hj
    obtain ⟨o, ho, hty, -⟩ := E.operand_get rfl hh hb'
    obtain ⟨al, ab, E1, hpa, hat⟩ := operand_at E.setup hh hb'
    rw [hl] at ho
    cases ho
    obtain ⟨T', -, hP⟩ := Typed.principal ht
    obtain ⟨E2, T2, hl2, hb2⟩ := bodyOp_typed hP hb'
    have hfrE : ∀ E3, Typed c.prog Γ l (.list E3) →
        FrameTyFor .structural c.prog A (Φ.extend e t (j + 1)) (Γ.push (.elem E3)) (0 :: ns) := by
      intro E3 hl3
      have hth := PEnvB.list_elems hat.2.1 hl3 hty rfl hva
      exact (infraFor .structural).frameExtend c.prog A Φ Γ ns e t (.elem E3) 0 (j + 1) hF
        (hth _ (List.mem_of_getElem? hj)) (E.setup.typed.expression_wf (T := .list E3) hw hl3)
    have hv : ValOk c A Φ d Γ ns l v := fun al' T' hocc' ht' => hty al' T' hocc' ht'
    have hlow := E.spec.body Φ e l b d Γ ns a T M E.inv E.minv v ts t j hh hb' E.memo hl hv hva hj
    obtain ⟨o, ho, hok⟩ := E.get (FramedG.of_typed ⟨_, _, _, _, hfrE E2 hl2,
      Occ.body hocc hb' hpa hl2 hb2, _, hb2⟩) hlow.2 hlow.1
    refine ⟨hlow, o, ho, fun u hu T3 hT3 => ?_⟩
    subst hu
    exact VSh.of_valTy (hok.1 _ _ _ _ _ (hfrE E0 hlT) (Occ.body hocc hb' hpa hlT hT3) hT3)
  · intro l D m he hD hm
    subst he
    obtain ⟨hmem, hlab⟩ := member_mem_label hm
    have hlow := E.spec.name Φ _ D m d Γ ns a T M E.inv E.minv hh hD hm
    subst hlab
    have hfr := framed_member_place (infraFor .structural) E.setup.typed hi hD hmem
    obtain ⟨o, ho, -⟩ := E.get (FramedG.of_typed (r := ⟨Φ.instance.frame m.label, m.expr⟩) hfr) hlow.2 hlow.1
    exact ⟨hlow, o, ho⟩
  · intro k e' Φ' he hk hbk
    subst he
    have hkn : k < ns.length := by rw [hn]; exact hk
    have hT : Γ.binders[k]? = some Γ.binders[k] := List.getElem?_eq_getElem hk
    have hnk : ns[k]? = some ns[k] := List.getElem?_eq_getElem hkn
    have hth : ThunkTyFor .structural c.prog A Φ (.pending e' Φ') Γ.binders[k] ns[k] :=
      hb _ (zip3_of_getElem hbk hT hnk)
    cases hth with
    | pending hf' ho' ht' hl' htr =>
      have hlow := E.spec.binder Φ k e' Φ' d Γ ns a T Γ.binders[k] ns[k] M E.inv E.minv hh hbk hT hnk
        (ThunkTy.pending hf' ho' ht' hl' htr)
      obtain ⟨o, ho, -⟩ := E.get (FramedG.of_typed ⟨_, _, _, _, hf', ho', _, ht'⟩) hlow.2 hlow.1
      exact ⟨hlow, o, ho⟩
  · intro e1 l ss ty j D mm he ho1 hD hmm
    subst he
    obtain ⟨T', -, hP⟩ := Typed.principal ht
    cases hP with
    | project he' hm' hw' =>
      have hpt : e1 ∈ (Expr.project e1 l ss ty).parts := by simp [Expr.parts]
      obtain ⟨pa, Tp, hat⟩ := part_at E.setup hh (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) hpt
      obtain ⟨o1, ho1', hty⟩ := E.part_get rfl hh (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
        (fun f n args h => by simp at h) hpt
      rw [ho1] at ho1'
      cases ho1'
      have hv := hty pa _ hat.2.1 he'
      cases hv with
      | scalar h' => exact absurd h' (by simp [Value.OfElem])
      | inst hij hs =>
        obtain ⟨hmem, hlab⟩ := member_mem_label hmm
        have hvok : ValOk c A Φ d Γ ns e1 (.inst j) := fun al T'' hocc' ht'' => hty al T'' hocc' ht''
        have hlow := E.spec.project Φ e1 l ss ty d Γ ns a T M E.inv E.minv j D mm hh E.memo ho1 hij
          hvok hD hmm
        subst hlab
        have hfr := framed_member_place (infraFor .structural) E.setup.typed hij hD hmem
        obtain ⟨o, ho, -⟩ := E.get (FramedG.of_typed (r := ⟨j.frame mm.label, mm.expr⟩) hfr) hlow.2 hlow.1
        exact ⟨hlow, o, ho⟩
  · intro l v ts e' Φ' he hl hva hmem
    obtain ⟨T', -, hP⟩ := Typed.principal ht
    have hget : ∃ El pa o, Typed c.prog Γ l (.list El) ∧ Occ c.prog A d Γ ns l pa ∧
        M ⟨Φ, l⟩ = some o ∧ OutTy c A Φ d Γ ns l o := by
      rcases he with rfl | rfl | ⟨cond, rfl⟩
      · cases hP with
        | first hlT =>
          have hp : l ∈ (Expr.first l).parts := by simp [Expr.parts]
          obtain ⟨pa, Tp, hat⟩ := part_at E.setup hh (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) hp
          obtain ⟨o, ho, hty⟩ := E.part_get rfl hh (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
            (fun f n args h => by simp at h) hp
          exact ⟨_, pa, o, hlT, hat.2.1, ho, hty⟩
      · cases hP with
        | last hlT =>
          have hp : l ∈ (Expr.last l).parts := by simp [Expr.parts]
          obtain ⟨pa, Tp, hat⟩ := part_at E.setup hh (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) hp
          obtain ⟨o, ho, hty⟩ := E.part_get rfl hh (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
            (fun f n args h => by simp at h) hp
          exact ⟨_, pa, o, hlT, hat.2.1, ho, hty⟩
      · cases hP with
        | find hlT hcT =>
          obtain ⟨o, ho, hty, -⟩ := E.operand_get rfl hh (e := .find l cond) rfl
          obtain ⟨al, ab, E1, hpa, hat⟩ := operand_at E.setup hh (e := .find l cond) rfl
          exact ⟨_, al, o, hlT, hat.2.1, ho, hty⟩
    obtain ⟨El, pa, o, hlT, hocl, ho, hty⟩ := hget
    rw [hl] at ho
    cases ho
    have hth := PEnvB.list_elems hocl hlT hty rfl hva _ hmem
    have hv : ValOk c A Φ d Γ ns l v := fun al T' hocc' ht' => hty al T' hocc' ht'
    have he' : e = .first l ∨ e = .last l ∨ e = .unique l ∨ e = .index l ∨ ∃ cond, e = .find l cond := by
      rcases he with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
    have hlow := E.spec.element Φ e l d Γ ns a T M E.inv E.minv v ts e' Φ' hh he' E.memo hl hv hva hmem
    cases hth with
    | pending hf ho' ht' _ _ =>
      obtain ⟨o, ho'', -⟩ := E.get (FramedG.of_typed ⟨_, _, _, _, hf, ho', _, ht'⟩) hlow.2 hlow.1
      exact ⟨hlow, o, ho''⟩
  · intro fs f j he hf hj hsz
    subst he
    obtain ⟨T', -, hP⟩ := Typed.principal ht
    cases hP with
    | unit hne hfs hss hi' ht' hone hd' hw' =>
      have hn' : (Expr.unit fs).bodyOp? = none := by simp [Expr.bodyOp?]
      have hg : ¬ (Expr.unit fs).IsGiven := by simp [Expr.IsGiven]
      obtain ⟨s, hs⟩ := zip_mem' hf hss.symm
      obtain ⟨pa, Tp, hat⟩ := part_at E.setup hh hn' hg (List.mem_map_of_mem hf)
      obtain ⟨o1, ho1, hty⟩ := E.part_get rfl hh hn' hg (fun f n args h => by simp at h)
        (List.mem_map_of_mem hf)
      rw [hj] at ho1
      cases ho1
      have hty1 := hty pa _ hat.2.1 (hi' _ hs)
      cases hty1 with
      | scalar h' => exact absurd h' (by simp [Value.OfElem])
      | inst hjT hjs =>
        have hvalok : ValOk c A Φ d Γ ns f.1 (.inst j) := fun al T'' ho ht'' => hty al T'' ho ht''
        have hlow := E.spec.unitSize Φ fs f d Γ ns a T M E.inv E.minv j hh E.memo hf hj hvalok hjT hsz
        obtain ⟨o, ho, hok⟩ := E.get (Or.inr ⟨f.2.1, f.2.2.1, j, rfl, hjT, hsz⟩) hlow.2 hlow.1
        exact ⟨hlow, o, ho, fun v hv => hok.2.2 j.sizeFrame _ _ v rfl hv⟩

end Lemma.Ir
