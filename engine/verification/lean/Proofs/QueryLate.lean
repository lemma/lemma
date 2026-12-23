module
public import Specification.Ir.QueryAbs

/-! The worlds of one round of the query.

In the world of the requests that a plan may accept, a row that a request may yet give may have rows of
its own definition, which are the same instance (`rowPath`). So a place below such a row may read
itself, and no order of the places puts every place read before its reader. The places that close such
a cycle are read by a projection of a place whose value may still change (the member of the instance
at `rowPath`) and through the elements of a list that may still change. Every reader of them may be
every violation and every rigid value whatever they are. So a round reads them from what the round
before found, the late outcomes and elements (`World.out`, `World.elem`); every other read is of the
round itself.

`Late.World` is a world with such a table; the relations below are those of `Specification.Ir.QueryWorld`, rule
by rule, with the late reads taken from the table. `World.cut` says whether the world has late reads. In a world that has
none (`Ir.World.whole`) they are the relations of the specification (`Proofs.QueryLateWhole`). -/

@[expose] public section

namespace Lemma.Ir

/-- The place through whose value a rule reads another place that closes a cycle when it is read in
a world with rows: the operand of a projection, the list of `first` and `last`, the list of
`unique` and `index`, and the table of `lookup`. -/
def Expr.through? : Expr → Option Expr
  | .project e _ _ _ => some e
  | .first l => some l
  | .last l => some l
  | .unique l => some l
  | .index l => some l
  | .lookup t _ => some t
  | _ => none

namespace Late

/-- A run of the rule of the place `π` that takes nothing through the value of `x` that the place
`x` does not say: it reads `x` alone (a `lookup` reads its keys too), and it gives a violation, a rigid
value, or the list of an `index`. -/
def Short (π : Place) (x : Expr) (rs : List Place) (o : Outcome) : Prop :=
  (rs = [⟨π.frame, x⟩] ∨ ∃ t ks, π.expr = .lookup t ks) ∧
    ∀ v, o = .val v → v.Rigid ∨ ∃ l, π.expr = .index l

theorem Short.none {π : Place} {x : Expr} {rs : List Place} {o : Outcome}
    (h : rs = [⟨π.frame, x⟩] ∨ ∃ t ks, π.expr = .lookup t ks) (hn : ∀ v, o ≠ .val v) :
    Short π x rs o :=
  ⟨h, fun v hv => absurd hv (hn v)⟩

/-- A world, with the outcomes and the elements that the round before found. -/
structure World extends Ir.World where
  /-- The world has late reads. -/
  cut : Prop
  /-- The late outcomes: those that the round before found. -/
  out : Place → Outcome → Prop
  /-- The late elements: those that the round before found. -/
  elem : Place → Thunk → Prop

instance : Coe World Ir.World := ⟨World.toWorld⟩

/-- What is read through the value of the expression `x` in the frame `Φ` is read late. -/
def World.CutAt (w : World) (Φ : Frame) (x : Expr) : Prop := w.cut ∧ w.Changes ⟨Φ, x⟩

mutual

/-- `AStep`, without the late reads. -/
inductive AStep (w : World) : Memo → Place → List Place → Outcome → Prop where
  | step {M : Memo} {π : Place} {rs : List Place} {o : Outcome} (h : Step w.ctx M π rs o)
      (he : ¬ π.IsElement)
      (hc : ∀ l b, π.expr.bodyOp? = some (l, b) → ¬ w.Changes ⟨π.frame, l⟩)
      (hl : ∀ x, π.expr.through? = some x → w.CutAt π.frame x →
        Short π x rs o := by simp [Expr.through?]) :
      AStep w M π rs o
  | supplied {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
      {m : MemberDecl} {o : Outcome} (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hs : w.Unsettled Φ l m.ty) (ho : Supplied w Φ l m.ty o) :
      AStep w M ⟨Φ, .given l fb⟩ [] o
  | openReads {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
      {m : MemberDecl} {rv : ReqVal} {f : Key × Nat × Nat × Int} {rs : List Place}
      (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hs : w.Supplies Φ l) (hsh : Shape w.ctx Φ.instance.definition l m.ty rv)
      (hf : rv.Names f) (hu : UnitReads w f rs) (hl : ¬ w.cut) :
      AStep w M ⟨Φ, .given l fb⟩ rs (w.ctx.raise Φ (.shape m.ty))
  | member {M : Memo} {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
      {j : Instance} {D : Definition} {m : MemberDecl} {o : Outcome}
      (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (h : M ⟨j.frame l, m.expr⟩ = some o) (hl : w.CutAt Φ e → j.path ≠ rowPath) :
      AStep w M ⟨Φ, .project e l ds ty⟩ [⟨Φ, e⟩, ⟨j.frame l, m.expr⟩] o
  | head {M : Memo} {Φ : Frame} {l : Expr} {v : Value} {t : Thunk} {ts : List Thunk}
      {rt : List Place} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v))
      (hv : v.asList? = some (t :: ts)) (h : Forces M t rt o) (hn : ¬ w.CutAt Φ l := by assumption) :
      AStep w M ⟨Φ, .first l⟩ (⟨Φ, l⟩ :: rt) o
  | tail {M : Memo} {Φ : Frame} {l : Expr} {v : Value} {t : Thunk} {ts : List Thunk}
      {rt : List Place} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v))
      (hv : v.asList? = some ts) (ht : ts.getLast? = some t) (h : Forces M t rt o)
      (hn : ¬ w.CutAt Φ l := by assumption) :
      AStep w M ⟨Φ, .last l⟩ (⟨Φ, l⟩ :: rt) o
  | found {M : Memo} {Φ : Frame} {l cond : Expr} {v : Value} {ts : List Thunk} {k : Nat}
      {t : Thunk} {rt : List Place} {o : Outcome} (hl : MayOut w ⟨Φ, l⟩ (.val v))
      (hv : v.asList? = some ts) (ht : ts[k]? = some t)
      (hf : ∀ k' t', k' < k → ts[k']? = some t' →
        MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
      (hc : MayOut w ⟨Φ.extend (.find l cond) t (k + 1), cond⟩ (.val (.bool true)))
      (h : Forces M t rt o) (hch : ¬ w.Changes ⟨Φ, l⟩) :
      AStep w M ⟨Φ, .find l cond⟩
        ((⟨Φ, l⟩ :: elementPlaces (.find l cond) Φ (ts.take (k + 1)) cond) ++ rt) o
  | keys {M : Memo} {Φ : Frame} {x l : Expr} {b : Bool} {v : Value} {ts : List Thunk}
      {rs : List Place} {os : List Outcome} {o : Outcome}
      (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
      (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (h : KeysW w ts rs os)
      (ho : strict os (keyedOut w.ctx Φ b) = some o) (hn : ¬ w.CutAt Φ l := by assumption) :
      AStep w M ⟨Φ, x⟩ (⟨Φ, l⟩ :: rs) o

/-- `KeysW`. -/
inductive KeysW (w : World) : List Thunk → List Place → List Outcome → Prop where
  | nil : KeysW w [] [] []
  | cons {t : Thunk} {rest : List Thunk} {j : Instance} {ps rr : List Place}
      {oks os : List Outcome} (h : ForceOut w t (.val (.inst j)))
      (hp : keyPlaces w.ctx.prog j = some ps) (hl : oks.length = ps.length)
      (hk : ∀ (n : Nat) p x, ps[n]? = some p → oks[n]? = some x → MayOut w p x)
      (hr : KeysW w rest rr os) :
      KeysW w (t :: rest) (t.reads ++ ps ++ rr) (.val (.inst j) :: (oks ++ os))
  | none {t : Thunk} {rest : List Thunk} {o : Outcome} {rr : List Place} {os : List Outcome}
      (h : ForceOut w t o) (hn : o.NoValue) (hr : KeysW w rest rr os) :
      KeysW w (t :: rest) (t.reads ++ rr) (o :: os)

/-- `AInstanceAt`. -/
inductive AInstanceAt (w : World) : Key → Instance → List Place → Prop where
  | root : AInstanceAt w [] (.mk w.ctx.prog.root [] []) []
  | app {p : Key} {i j : Instance} {n : Nat} {l : Option Nat} {e : Expr} {rs : List Place}
      (hi : AInstanceAt w p i rs) (he : w.ctx.evidence.application i.definition n = some (l, e))
      (h : MayOut w ⟨i.frameOf l, e⟩ (.val (.inst j))) (hp : j.path = p ++ [.application n]) :
      AInstanceAt w (p ++ [.application n]) j (rs ++ [⟨i.frameOf l, e⟩])
  | row {p : Key} {i r : Instance} {l k : Nat} {D : Definition} {m : MemberDecl} {t : Thunk}
      {rs : List Place} (hi : AInstanceAt w p i rs)
      (hD : w.ctx.prog.definitions[i.definition]? = some D) (hmm : D.member l = some m)
      (hr : w.RowsRead i l m)
      (ht : ElemFrom w ⟨i.frame l, m.expr⟩ t) (h : ForceOut w t (.val (.inst r)))
      (hp : r.path = p ++ [.label l, .position k]) :
      AInstanceAt w (p ++ [.label l, .position k]) r (rs ++ [⟨i.frame l, m.expr⟩] ++ t.reads)

/-- `UnitReads`. -/
inductive UnitReads (w : World) : (Key × Nat × Nat × Int) → List Place → Prop where
  | size {f : Key × Nat × Nat × Int} {κ : Key} {i : Instance} {rs : List Place}
      (hκ : Key.Matches κ f.1)
      (hi : AInstanceAt w κ i rs) :
      UnitReads w f (rs ++ [⟨i.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩])
  | list {f : Key × Nat × Nat × Int} {κ q rest : Key} {i : Instance} {rs : List Place} {l j : Nat}
      {D : Definition} {m : MemberDecl} (hq : f.1 = q ++ [.label l, .position j] ++ rest)
      (hκ : Key.Matches κ q)
      (hi : AInstanceAt w κ i rs) (hD : w.ctx.prog.definitions[i.definition]? = some D)
      (hm : D.member l = some m) (hr : w.RowsRead i l m) :
      UnitReads w f (rs ++ [⟨i.frame l, m.expr⟩])

/-- `MayOut`, with the members that are read late (`lateMember`). -/
inductive MayOut (w : World) : Place → Outcome → Prop where
  | step {π : Place} {M : Memo} {rs : List Place} {o : Outcome} (h : AStep w M π rs o)
      (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') : MayOut w π o
  | free {π : Place} {o o₁ : Outcome} (h₁ : MayOut w π o₁) (hp : o₁.HasPresent)
      (hv : ∀ v, o = .val v → v.Rigid) : MayOut w π o
  | split {π : Place} {o o₁ o₂ : Outcome} (h₁ : MayOut w π o₁) (h₂ : MayOut w π o₂)
      (hne : o₁.Apart o₂) (hv : ∀ v, o = .val v → v.Rigid) :
      MayOut w π o
  | opened {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
      {o : Outcome} (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hs : w.Unsettled Φ l m.ty)
      (hv : ∀ v, o = .val v → v.Rigid) :
      MayOut w ⟨Φ, .given l fb⟩ o
  | unknown {π : Place} {o : Outcome} (he : π.IsElement)
      (hv : ∀ v, o = .val v → v.Rigid) : MayOut w π o
  | element {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr} {t : Thunk} {o : Outcome}
      (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) (ht : ElemFrom w ⟨Ψ, l⟩ t)
      (ho : PickOut w t o) : MayOut w ⟨Φ, .binder k⟩ o
  | pick {Φ : Frame} {x l : Expr} {o₁ o : Outcome} {t : Thunk} (hx : x.picksFrom? = some l)
      (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) (ht : ElemFrom w ⟨Φ, l⟩ t)
      (ho : PickOut w t o) : MayOut w ⟨Φ, x⟩ o
  | pickFree {Φ : Frame} {x l : Expr} {o₁ o : Outcome} (hx : x.picksFrom? = some l)
      (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (hv : ∀ v, o = .val v → v.Rigid) : MayOut w ⟨Φ, x⟩ o
  | product {Φ : Frame} {l b : Expr} {o₁ o : Outcome} (h₁ : MayOut w ⟨Φ, l⟩ o₁)
      (hp : o₁.HasPresent)
      (ho : MayOut w ⟨Φ.extend (.product l b) (.pending l Φ) 0, b⟩ o) :
      MayOut w ⟨Φ, .product l b⟩ o
  | changing {Φ : Frame} {e l b : Expr} {o : Outcome} (hb : e.bodyOp? = some (l, b))
      (hc : w.Changes ⟨Φ, l⟩) (hv : ∀ v, o = .val v → v.Rigid) : MayOut w ⟨Φ, e⟩ o
  | lateMember {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty}
      {j : Instance} {D : Definition} {m : MemberDecl} {o : Outcome}
      (hl : w.CutAt Φ e) (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j))) (hp : j.path = rowPath)
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (h : w.out ⟨j.frame l, m.expr⟩ o) : MayOut w ⟨Φ, .project e l ds ty⟩ o

/-- `ForceOut`. -/
inductive ForceOut (w : World) : Thunk → Outcome → Prop where
  | ready {v : Value} : ForceOut w (.ready v) (.val v)
  | pending {e : Expr} {Ψ : Frame} {o : Outcome} (h : MayOut w ⟨Ψ, e⟩ o) :
      ForceOut w (.pending e Ψ) o

/-- `ForceOut` of an element of a list that may still change: late in a world with late reads. -/
inductive PickOut (w : World) : Thunk → Outcome → Prop where
  | ready {v : Value} : PickOut w (.ready v) (.val v)
  | pending {e : Expr} {Ψ : Frame} {o : Outcome} (hn : ¬ w.cut) (h : MayOut w ⟨Ψ, e⟩ o) :
      PickOut w (.pending e Ψ) o
  | late {e : Expr} {Ψ : Frame} {o : Outcome} (hl : w.cut) (h : w.out ⟨Ψ, e⟩ o) :
      PickOut w (.pending e Ψ) o

/-- `ElemFrom`, with the elements of the places that are read late (`lateMember`, `lateElement`,
`latePicked`). In a world with late reads the elements of a list value that may still change are
those of the places that it comes from, and the rows that a request may yet give (`lateRows`): a ready
element of such a list that comes from no such place is what a pending element of it may be. -/
inductive ElemFrom (w : World) : Place → Thunk → Prop where
  | list {π : Place} {v : Value} {ts : List Thunk} {t : Thunk} (h : MayOut w π (.val v))
      (hv : v.asList? = some ts) (ht : t ∈ ts) (hn : w.cut → ¬ w.Changes π) : ElemFrom w π t
  | map {Φ : Frame} {l b : Expr} {o₁ : Outcome} (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) :
      ElemFrom w ⟨Φ, .map l b⟩ (.pending b (Φ.extend (.map l b) (.pending l Φ) 0))
  | pass {π ρ : Place} {t : Thunk} (hr : MayRead' w π ρ) (hf : Place.Flows π ρ)
      (ht : ElemFrom w ρ t) : ElemFrom w π t
  | member {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} {t : Thunk} (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (hr : MayRead' w ⟨Φ, .project e l ds ty⟩ ⟨j.frame l, m.expr⟩)
      (ht : ElemFrom w ⟨j.frame l, m.expr⟩ t) : ElemFrom w ⟨Φ, .project e l ds ty⟩ t
  | picked {Φ : Frame} {x l e : Expr} {Ψ : Frame} {o₁ : Outcome} {t : Thunk}
      (hx : x.picksFrom? = some l) (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (hl : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ)) (ht : ElemFrom w ⟨Ψ, e⟩ t) (hn : ¬ w.cut) :
      ElemFrom w ⟨Φ, x⟩ t
  | head {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
      {t : Thunk} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some (.pending e Ψ :: ts))
      (ho : MayOut w ⟨Ψ, e⟩ o) (ht : ElemFrom w ⟨Ψ, e⟩ t) (hn : ¬ w.CutAt Φ l := by assumption) :
      ElemFrom w ⟨Φ, .first l⟩ t
  | tail {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {o : Outcome}
      {t : Thunk} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
      (hlt : ts.getLast? = some (.pending e Ψ)) (ho : MayOut w ⟨Ψ, e⟩ o)
      (ht : ElemFrom w ⟨Ψ, e⟩ t) (hn : ¬ w.CutAt Φ l := by assumption) : ElemFrom w ⟨Φ, .last l⟩ t
  | found {Φ : Frame} {l cond e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {k : Nat}
      {o : Outcome} {t : Thunk} (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
      (hk : ts[k]? = some (.pending e Ψ))
      (hf : ∀ k' t', k' < k → ts[k']? = some t' →
        MayOut w ⟨Φ.extend (.find l cond) t' (k' + 1), cond⟩ (.val (.bool false)))
      (hc : MayOut w ⟨Φ.extend (.find l cond) (.pending e Ψ) (k + 1), cond⟩ (.val (.bool true)))
      (hch : ¬ w.Changes ⟨Φ, l⟩) (ho : MayOut w ⟨Ψ, e⟩ o) (ht : ElemFrom w ⟨Ψ, e⟩ t) :
      ElemFrom w ⟨Φ, .find l cond⟩ t
  | fallback {Φ : Frame} {l : Nat} {e : Expr} {o : Outcome} {t : Thunk}
      (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none)
      (ho : MayOut w ⟨Φ, e⟩ o) (ht : ElemFrom w ⟨Φ, e⟩ t) :
      ElemFrom w ⟨Φ, .given l (some e)⟩ t
  | lateRows {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl} {dd : Nat}
      (hl : w.cut) (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hs : w.Unsettled Φ l m.ty) (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) :
      ElemFrom w ⟨Φ, .given l fb⟩ (.ready (.inst (w.toWorld.possibleRow Φ.instance l dd)))
  | lateMember {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} {t : Thunk} (hl : w.CutAt Φ e)
      (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j))) (hp : j.path = rowPath)
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (ht : w.elem ⟨j.frame l, m.expr⟩ t) : ElemFrom w ⟨Φ, .project e l ds ty⟩ t
  | lateElement {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op e : Expr} {Ψ' : Frame} {t : Thunk}
      (hl : w.cut) (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op))
      (he : ElemFrom w ⟨Ψ, l⟩ (.pending e Ψ')) (ht : w.elem ⟨Ψ', e⟩ t) :
      ElemFrom w ⟨Φ, .binder k⟩ t
  | latePicked {Φ : Frame} {x l e : Expr} {Ψ : Frame} {o₁ : Outcome} {t : Thunk} (hc : w.cut)
      (hx : x.picksFrom? = some l) (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (hl : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ)) (ht : w.elem ⟨Ψ, e⟩ t) : ElemFrom w ⟨Φ, x⟩ t

/-- `MayRead'`, without the late reads. -/
inductive MayRead' (w : World) : Place → Place → Prop where
  | step {π ρ : Place} {M : Memo} {rs : List Place} {o : Outcome} (h : AStep w M π rs o)
      (hr : ∀ r ∈ rs, ∀ o', M r = some o' → MayOut w r o') (hρ : ρ ∈ rs) : MayRead' w π ρ
  | listOf {Φ : Frame} {e l b : Expr} (hb : e.bodyOp? = some (l, b)) (hc : w.Changes ⟨Φ, l⟩) :
      MayRead' w ⟨Φ, e⟩ ⟨Φ, l⟩
  | body {Φ : Frame} {e l b : Expr} {o₁ : Outcome} (hb : e.bodyOp? = some (l, b))
      (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) :
      MayRead' w ⟨Φ, e⟩ ⟨Φ.extend e (.pending l Φ) 0, b⟩
  | element {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op e : Expr} {Ψ' : Frame}
      (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) (ht : ElemFrom w ⟨Ψ, l⟩ (.pending e Ψ'))
      (hn : ¬ w.cut) : MayRead' w ⟨Φ, .binder k⟩ ⟨Ψ', e⟩
  | pick {Φ : Frame} {x l e : Expr} {Ψ' : Frame} {o₁ : Outcome} (hx : x.picksFrom? = some l)
      (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent) (ht : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ'))
      (hn : ¬ w.cut) : MayRead' w ⟨Φ, x⟩ ⟨Ψ', e⟩
  | keyElem {Φ : Frame} {x l e : Expr} {Ψ' : Frame} {o₁ : Outcome}
      (hx : x = .unique l ∨ x = .index l) (h₁ : MayOut w ⟨Φ, l⟩ o₁) (hp : o₁.HasPresent)
      (ht : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ')) (hn : ¬ w.cut) : MayRead' w ⟨Φ, x⟩ ⟨Ψ', e⟩
  | keyPlace {Φ : Frame} {x l : Expr} {o₁ : Outcome} {t : Thunk} {j : Instance} {ps : List Place}
      {ρ : Place} (hx : x = .unique l ∨ x = .index l) (h₁ : MayOut w ⟨Φ, l⟩ o₁)
      (hp : o₁.HasPresent) (ht : ElemFrom w ⟨Φ, l⟩ t) (hj : ForceOut w t (.val (.inst j)))
      (hk : keyPlaces w.ctx.prog j = some ps) (hρ : ρ ∈ ps) (hn : ¬ w.cut) : MayRead' w ⟨Φ, x⟩ ρ
  | supplied {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
      {rv : ReqVal} {f : Key × Nat × Nat × Int} {rs : List Place} {ρ : Place}
      (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hr : w.ctx.req (Φ.keyOf l) = some rv) (hsh : Shape w.ctx Φ.instance.definition l m.ty rv)
      (hf : rv.Names f) (hu : UnitReads w f rs) (hρ : ρ ∈ rs) :
      MayRead' w ⟨Φ, .given l fb⟩ ρ

end

/-- `MayBePresent`. -/
def MayBePresent (w : World) (π : Place) : Prop :=
  ∃ o, MayOut w π o ∧ o.HasPresent

/-- In a world with late reads, the places that change may have a `present` source. -/
def World.Tops (w : World) : Prop := w.cut → ∀ π, w.Changes π → MayBePresent w π

end Late

end Lemma.Ir
