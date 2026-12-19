module
public import Proofs.QueryLateWhole

/-! The records of the query for the worlds with late reads
(`Late.World`): the relations of `Specification.Ir.QueryAbs`, over those of `Proofs.QueryLate`. -/

@[expose] public section

namespace Lemma.Ir

namespace Late

/-- The ready elements of the lists of a place: the family of a `Top` place, element by element. -/
def ReadyOf (w : World) (σ : Place) (t : Thunk) : Prop :=
  ∃ v ts x, MayOut w σ (.val v) ∧ v.asList? = some ts ∧ t = .ready x ∧ t ∈ ts

/-- The list values a rep stands for at a place: those of its parts, or at `top` the lists of the
place (its family). -/
def ARep.Lists (w : World) (π : Place) : ARep → Value → Prop
  | .top _, v => v.IsListLike ∧ MayOut w π (.val v)
  | .single _, _ => False
  | .plain _ p, v => v ∈ p.lists

/-- A `given` that no argument binds and that a request of the world may yet supply: it reads what
a value of its shape may name (`AStep.openReads`). -/
def OpenGiven (w : World) (π : Place) : Prop :=
  ∃ Φ l fb D m, π = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧ w.Supplies Φ l

/-- The places that such a `given` reads by `AStep.openReads`: the global reads. -/
def OpenRead (w : World) (π ρ : Place) : Prop :=
  ∃ Φ l fb D m rv f rs, π = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
    w.Supplies Φ l ∧ Shape w.ctx Φ.instance.definition l m.ty rv ∧ rv.Names f ∧ UnitReads w f rs ∧
    ρ ∈ rs

/-- The rule of a place in a world but `AStep.openReads`: the constructors of `AStep` but that one,
each as it is. -/
inductive AStepOwn (w : World) : Memo → Place → List Place → Outcome → Prop where
  | step {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (h : Step w.ctx M π rs o)
      (he : ¬ π.IsElement)
      (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
      (hl : ∀ x, π.expr.through? = some x → w.CutAt π.frame x →
        Short π x rs o := by simp [Expr.through?]) :
      AStepOwn w M π rs o
  | supplied {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
      {m : MemberDecl} {o : Outcome} (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hs : w.Unsettled Φ l m.ty) (ho : Supplied w Φ l m.ty o) :
      AStepOwn w M ⟨Φ, .given l fb⟩ [] o
  | member {M : Memo} {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
      {j : Instance} {D : Definition} {m : MemberDecl} {o : Outcome}
      (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (h : M ⟨j.frame l, m.expr⟩ = some o) (hl : w.CutAt Φ e → j.path ≠ rowPath) :
      AStepOwn w M ⟨Φ, .project e l ds ty⟩ [⟨Φ, e⟩, ⟨j.frame l, m.expr⟩] o
  | head {M : Memo} {Φ : Frame} {l : Expr} {v : Value} {t : Thunk} {ts : List Thunk}
      {rt : List Place} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v))
      (hv : v.asList? = some (t :: ts)) (h : Forces M t rt o) (hn : ¬ w.CutAt Φ l := by assumption) :
      AStepOwn w M ⟨Φ, .first l⟩ (⟨Φ, l⟩ :: rt) o
  | tail {M : Memo} {Φ : Frame} {l : Expr} {v : Value} {t : Thunk} {ts : List Thunk}
      {rt : List Place} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v))
      (hv : v.asList? = some ts) (ht : ts.getLast? = some t) (h : Forces M t rt o)
      (hn : ¬ w.CutAt Φ l := by assumption) :
      AStepOwn w M ⟨Φ, .last l⟩ (⟨Φ, l⟩ :: rt) o
  | found {M : Memo} {Φ : Frame} {l cond : Expr} {v : Value} {ts : List Thunk} {k : Nat}
      {t : Thunk} {rt : List Place} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v))
      (hv : v.asList? = some ts) (ht : ts[k]? = some t)
      (hf : ∀ k' t', k' < k → ts[k']? = some t' →
        MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
      (hc : MayOut w ⟨Φ.extend (.find l cond) t (k + 1), cond⟩ (.val (.bool true)))
      (h : Forces M t rt o) (hch : ¬ w.Changes ⟨Φ, l⟩) :
      AStepOwn w M ⟨Φ, .find l cond⟩
        ((⟨Φ, l⟩ :: elementPlaces (.find l cond) Φ (ts.take (k + 1)) cond) ++ rt) o
  | keys {M : Memo} {Φ : Frame} {x l : Expr} {b : Bool} {v : Value} {ts : List Thunk}
      {rs : List Place} {os : List Outcome} {o : Outcome}
      (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
      (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (h : KeysW w ts rs os)
      (ho : strict os (keyedOut w.ctx Φ b) = some o) (hn : ¬ w.CutAt Φ l := by assumption) :
      AStepOwn w M ⟨Φ, x⟩ (⟨Φ, l⟩ :: rs) o

/-- The reads of a place in a world but the global reads at its root: the constructors of `MayRead'`,
each as it is, with `step` over `AStepOwn`, so with no `AStep.openReads` at the root. -/
inductive MayReadOwn (w : World) : Place → Place → Prop where
  | step {π ρ : Place} {M : Memo} {rs : List Place} {o : Outcome} (h : AStepOwn w M π rs o)
      (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') (hρ : ρ ∈ rs) : MayReadOwn w π ρ
  | listOf {Φ : Frame} {e l b : Expr} (hb : e.bodyOp? = some (l, b)) (hc : w.Changes ⟨Φ, l⟩) :
      MayReadOwn w ⟨Φ, e⟩ ⟨Φ, l⟩
  | body {Φ : Frame} {e l b : Expr} {o₁ : Outcome} (hb : e.bodyOp? = some (l, b))
      (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) :
      MayReadOwn w ⟨Φ, e⟩ ⟨Φ.extend e (.pending l Φ) 0, b⟩
  | element {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op e : Expr} {Ψ' : Frame}
      (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) (ht : ElemFrom w ⟨Ψ, l⟩ (.pending e Ψ'))
      (hn : ¬ w.cut) : MayReadOwn w ⟨Φ, .binder k⟩ ⟨Ψ', e⟩
  | pick {Φ : Frame} {x l e : Expr} {Ψ' : Frame} {o₁ : Outcome} (hx : x.picksFrom? = some l)
      (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) (ht : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ'))
      (hn : ¬ w.cut) : MayReadOwn w ⟨Φ, x⟩ ⟨Ψ', e⟩
  | keyElem {Φ : Frame} {x l e : Expr} {Ψ' : Frame} {o₁ : Outcome}
      (hx : x = .unique l ∨ x = .index l) (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (ht : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ')) (hn : ¬ w.cut) : MayReadOwn w ⟨Φ, x⟩ ⟨Ψ', e⟩
  | keyPlace {Φ : Frame} {x l : Expr} {o₁ : Outcome} {t : Thunk} {j : Instance} {ps : List Place}
      {ρ : Place} (hx : x = .unique l ∨ x = .index l) (h₁ : MayOut w ⟨Φ, l⟩ o₁)
      (hp : o₁.HasPresent) (ht : ElemFrom w ⟨Φ, l⟩ t) (hj : ForceOut w t (.val (.inst j)))
      (hk : keyPlaces w.ctx.prog j = some ps) (hρ : ρ ∈ ps) (hn : ¬ w.cut) : MayReadOwn w ⟨Φ, x⟩ ρ
  | supplied {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
      {rv : ReqVal} {f : Key × Nat × Nat × Int} {rs : List Place} {ρ : Place}
      (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hr : w.ctx.req (Φ.keyOf l) = some rv) (hsh : Shape w.ctx Φ.instance.definition l m.ty rv)
      (hf : rv.Names f) (hu : UnitReads w f rs) (hρ : ρ ∈ rs) :
      MayReadOwn w ⟨Φ, .given l fb⟩ ρ


/-- A record is exact for a place of a world: its rep is `top` exactly when the place may have a
`present` source; `single r` exactly when its outcomes are `val r`, `r` rigid; `plain f p` when
it has no `present` source, no rigid value, and a violation exactly when `f`; its lists are those of
`ARep.Lists`, and the parts of `top` hold no list (`Parts::at_top`: the lists of a `top` place are
its family); its instances and other non-rigid values those of its parts; its elements are its
thunks and the ready elements of the lists of its `families`, which may have a `present` source;
its reads are `reads` and, when `global`, the global reads; `global` exactly when the place reads
them; every place of `reads` is read by a rule other than `AStep.openReads` (`MayReadOwn`); and
every ready element of the place is a rigid value or a value that a thunk of `elems` may force to,
so that forcing the thunks of `elems` gives every value that is not rigid of an element of the
place (`by_elements` forces only `elems`); and every place of `families` is reached from the place by
reads other than `AStep.openReads` (`MayReadOwn`), so that a renaming of the keys of a region keeps
the families of a place of the region in the region. -/
structure ARec.Rep (w : World) (π : Place) (a : ARec) : Prop where
  top : (∃ p, a.rep = .top p) ↔ MayBePresent w π
  single : ∀ r, a.rep = .single r → r.Rigid ∧ ∀ o, MayOut w π o ↔ o = .val r
  plain : ∀ f p, a.rep = .plain f p →
    (∀ v, v.Rigid → ¬ MayOut w π (.val v)) ∧ ((∃ o, MayOut w π o ∧ o.NoValue) ↔ f = true)
  lists : ∀ v, v.IsListLike → (MayOut w π (.val v) ↔ ARep.Lists w π a.rep v)
  listsLike : ∀ v ∈ a.rep.parts.lists, v.IsListLike
  topLists : ∀ p, a.rep = .top p → p.lists = []
  insts : ∀ j, MayOut w π (.val (.inst j)) ↔ j ∈ a.rep.parts.insts
  other : ∀ v, ¬ v.Rigid → ¬ v.IsListLike → (∀ j, v ≠ .inst j) →
    (MayOut w π (.val v) ↔ v ∈ a.rep.parts.other)
  otherKind : ∀ v ∈ a.rep.parts.other, ¬ v.Rigid ∧ ¬ v.IsListLike ∧ ∀ j, v ≠ .inst j
  elems : ∀ t, ElemFrom w π t ↔ t ∈ a.elems ∨ (¬ w.cut ∧ ∃ σ ∈ a.families, ReadyOf w σ t)
  families : ¬ w.cut → ∀ σ ∈ a.families, MayBePresent w σ
  reads : ∀ ρ, MayRead' w π ρ ↔ ρ ∈ a.reads ∨ (¬ w.cut ∧ a.global = true ∧ OpenRead w π ρ)
  global : a.global = true ↔ OpenGiven w π
  readsOwn : ∀ ρ ∈ a.reads, MayReadOwn w π ρ
  readyCovered : ¬ w.cut → ∀ x, ElemFrom w π (.ready x) → x.Rigid ∨ ∃ t ∈ a.elems, ForceOut w t (.val x)
  familiesRead : ¬ w.cut → ∀ σ ∈ a.families, Relation.ReflTransGen (MayReadOwn w) π σ

/-- Every record of a table is exact for its place. -/
def ATable.Rep (w : World) (t : ATable) : Prop := ∀ e ∈ t, ARec.Rep w e.1 e.2

/-! ## A world with no late read -/

section

variable (w : Ir.World)

theorem astepOwn_whole {M : Memo} {π : Place} {rs : List Place} {o : Outcome} :
    AStepOwn w.whole M π rs o ↔ Ir.AStepOwn w M π rs o := by
  constructor
  · intro h
    cases h with
    | step h he hc _ => exact .step h he hc
    | supplied hb hD hm hs ho => exact .supplied hb hD hm hs ho
    | member hj hD hm h _ => exact .member ((mayOut_whole w).mp hj) hD hm h
    | head hl hv h _ => exact .head ((mayOut_whole w).mp hl) hv h
    | tail hl hv ht h _ => exact .tail ((mayOut_whole w).mp hl) hv ht h
    | found hl hv ht hf hc h hch =>
      exact .found ((mayOut_whole w).mp hl) hv ht
        (fun k' t' hk ht' => (mayOut_whole w).mp (hf k' t' hk ht')) ((mayOut_whole w).mp hc) h hch
    | keys hx hl hv h ho _ =>
      exact .keys hx ((mayOut_whole w).mp hl) hv (h.sound (whole_sound w)) ho
  · intro h
    have hn : ∀ Φ x, ¬ w.whole.CutAt Φ x := fun _ _ h => h.1
    cases h with
    | step h he hc => exact .step h he hc fun _ _ h' => absurd h' (hn _ _)
    | supplied hb hD hm hs ho => exact .supplied hb hD hm hs ho
    | member hj hD hm h =>
      exact .member ((mayOut_whole w).mpr hj) hD hm h fun h' => absurd h' (hn _ _)
    | head hl hv h => exact .head ((mayOut_whole w).mpr hl) hv h (hn _ _)
    | tail hl hv ht h => exact .tail ((mayOut_whole w).mpr hl) hv ht h (hn _ _)
    | found hl hv ht hf hc h hch =>
      exact .found ((mayOut_whole w).mpr hl) hv ht
        (fun k' t' hk ht' => (mayOut_whole w).mpr (hf k' t' hk ht')) ((mayOut_whole w).mpr hc) h hch
    | keys hx hl hv h ho =>
      exact .keys hx ((mayOut_whole w).mpr hl) hv (KeysW.whole (w := w.whole) id h) ho (hn _ _)

theorem mayReadOwn_whole {π ρ : Place} : MayReadOwn w.whole π ρ ↔ Ir.MayReadOwn w π ρ := by
  constructor
  · intro h
    cases h with
    | step h hr hρ =>
      exact .step ((astepOwn_whole w).mp h) (fun r hr' o' hm => (mayOut_whole w).mp (hr r hr' o' hm)) hρ
    | listOf hb hc => exact .listOf hb hc
    | body hb h₁ hp => exact .body hb ((mayOut_whole w).mp h₁) hp
    | element hk ht _ => exact .element hk ((elemFrom_whole w).mp ht)
    | pick hx h₁ hp ht _ => exact .pick hx ((mayOut_whole w).mp h₁) hp ((elemFrom_whole w).mp ht)
    | keyElem hx h₁ hp ht _ =>
      exact .keyElem hx ((mayOut_whole w).mp h₁) hp ((elemFrom_whole w).mp ht)
    | keyPlace hx h₁ hp ht hj hk hρ _ =>
      exact .keyPlace hx ((mayOut_whole w).mp h₁) hp ((elemFrom_whole w).mp ht)
        ((forceOut_whole w).mp hj) hk hρ
    | supplied hb hD hm hr hsh hf hu hρ =>
      exact .supplied hb hD hm hr hsh hf ((unitReads_whole w).mp hu) hρ
  · intro h
    cases h with
    | step h hr hρ =>
      exact .step ((astepOwn_whole w).mpr h) (fun r hr' o' hm => (mayOut_whole w).mpr (hr r hr' o' hm)) hρ
    | listOf hb hc => exact .listOf hb hc
    | body hb h₁ hp => exact .body hb ((mayOut_whole w).mpr h₁) hp
    | element hk ht => exact .element hk ((elemFrom_whole w).mpr ht) id
    | pick hx h₁ hp ht => exact .pick hx ((mayOut_whole w).mpr h₁) hp ((elemFrom_whole w).mpr ht) id
    | keyElem hx h₁ hp ht =>
      exact .keyElem hx ((mayOut_whole w).mpr h₁) hp ((elemFrom_whole w).mpr ht) id
    | keyPlace hx h₁ hp ht hj hk hρ =>
      exact .keyPlace hx ((mayOut_whole w).mpr h₁) hp ((elemFrom_whole w).mpr ht)
        ((forceOut_whole w).mpr hj) hk hρ id
    | supplied hb hD hm hr hsh hf hu hρ =>
      exact .supplied hb hD hm hr hsh hf ((unitReads_whole w).mpr hu) hρ

theorem readyOf_whole {σ : Place} {t : Thunk} : ReadyOf w.whole σ t ↔ Ir.ReadyOf w σ t := by
  simp only [ReadyOf, Ir.ReadyOf, mayOut_whole]

theorem openGiven_whole {π : Place} : OpenGiven w.whole π ↔ Ir.OpenGiven w π := Iff.rfl

theorem openRead_whole {π ρ : Place} : OpenRead w.whole π ρ ↔ Ir.OpenRead w π ρ := by
  simp only [OpenRead, Ir.OpenRead, unitReads_whole]
  exact Iff.rfl

theorem lists_whole {π : Place} {r : ARep} {v : Value} :
    ARep.Lists w.whole π r v ↔ r.Lists w π v := by
  cases r <;> simp [ARep.Lists, Ir.ARep.Lists, mayOut_whole]

theorem rep_whole {π : Place} {a : ARec} : ARec.Rep w.whole π a ↔ Ir.ARec.Rep w π a := by
  have hc : ¬ w.whole.cut := id
  have hR : MayReadOwn w.whole = Ir.MayReadOwn w := by
    funext π ρ; exact propext (mayReadOwn_whole w)
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩
    simp only [mayOut_whole, mayBePresent_whole, elemFrom_whole, mayRead_whole, readyOf_whole,
      openRead_whole, openGiven_whole, lists_whole, forceOut_whole, hR, hc, not_false_iff, true_and,
      true_implies] at *
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩
    constructor <;> try simp only [mayOut_whole, mayBePresent_whole, elemFrom_whole, mayRead_whole,
      readyOf_whole, openRead_whole, openGiven_whole, lists_whole, forceOut_whole, hR, hc,
      not_false_iff, true_and, true_implies]
    all_goals assumption

end

end Late

end Lemma.Ir
