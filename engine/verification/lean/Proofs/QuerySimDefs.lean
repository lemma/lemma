module
public import Proofs.QueryDone
public import Proofs.QueryStepFacts
public import Proofs.QuerySited

/-! The definitions of the simulation of one world in another: what a place,
a frame, an instance, a thunk, a value and an outcome of a source world may become in a target world,
what it is for an outcome to be covered there, and what the two worlds must have in common.

A source world `w₁` is followed in a target world `w₂` over related places: a position of an element
of a list that may have a `present` source in the target becomes the position `0`, the path of a row
of a list that the target request does not give becomes the path of the rows that a request may yet
give (`rowPath`), and everything else stays; in a target whose requests give no rows, such a row is
on a path that stands for the path of no site. A value relates to a value of the same shape; a
violation relates to a
violation, keeping a `present` source. An outcome of the source is covered at a target place when the
place may have a related outcome, or, for a list, when the place may have a `present` source and its
elements are covered by what its lists may hold (`ElemFrom`), or, for a range that holds such a list,
when the place may have a `present` source and a range with a rigid value in the list's place
(`VHole`): what a place may have out of nothing is rigid. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Keys -/

/-- A key of the source and the key it may become in the target world `w`: every part stays; the
path of a row of a list that the request of `w` does not give becomes the path of the rows that a
request may yet give (`rowPath`), whatever list the row is of and however deep, and in a world
whose requests give no rows (`World.Rows`) only when the path of the row stands for the path of no
site; and a position after an application or a position of the source (the position of an element
in the path of an application) becomes `0`, whatever the part before it becomes, so that the
positions of nested elements may all become `0`. A row outside a site can keep its
owner path with position `0` only if the list has no supplied rows. -/
inductive Key.Gen (w : World) : Key → Key → Prop where
  | nil : Key.Gen w [] []
  | same {p p' : Key} {s : Segment} (h : Key.Gen w p p') : Key.Gen w (p ++ [s]) (p' ++ [s])
  | row {p : Key} {l j : Nat} (hj : 1 ≤ j)
      (hns : ¬ w.Rows → ∀ p' d, Key.Matches (p ++ [.label l, .position j]) p' →
        w.ctx.evidence.site p' ≠ some d)
      (hn : w.ctx.req (p ++ [.label l]) = none) :
      Key.Gen w (p ++ [.label l, .position j]) rowPath
  | elem {p p' : Key} {s s' : Segment} {j : Nat} (h : Key.Gen w (p ++ [s]) (p' ++ [s']))
      (hs : ((∃ n : Nat, s = .application n) ∨ ∃ k : Nat, s = .position k) ∨
        (∃ l, s = .label l ∧ w.ctx.req (p ++ [.label l]) = none)) (hj : 1 ≤ j) :
      Key.Gen w (p ++ [s, .position j]) (p' ++ [s', .position 0])

/-- A read of ordinary data. A list is allowed, but none of its elements can
produce an instance. Only accepting worlds hide these reads at possible rows. -/
def DataRead (w : World) (ρ : Place) : Prop :=
  ∃ Φ T, RecursiveRows.Transferable T ∧
    ThunkTyW w.ctx.prog w.ctx.ann Φ (.pending ρ.expr ρ.frame) T

/-- An inherited argument read through the shared possible row. -/
def Inherited (w : World) (d l : Nat) (t : Thunk) : Prop :=
  ∃ D m e Ψ, w.ctx.prog.definitions[d]? = some D ∧ D.member l = some m ∧
    m.expr.IsGiven ∧ m.ty.Suppliable ∧ t = .pending e Ψ ∧ DataRead w ⟨Ψ, e⟩

/-! ## Values, thunks, instances, frames and outcomes -/

mutual

/-- A value of the source and a value it may become in the target world. -/
inductive VRel (w : World) : Value → Value → Prop where
  | same {v : Value} : VRel w v v
  | range {a b a' b' : Value} (ha : VRel w a a') (hb : VRel w b b') :
      VRel w (.range a b) (.range a' b')
  | list {ts ts' : List Thunk} (hl : ts.length = ts'.length)
      (h : ∀ (k : Nat) t t', ts[k]? = some t → ts'[k]? = some t' → TRel w t t') :
      VRel w (.list ts) (.list ts')
  | inst {i i' : Instance} (h : IRel w i i') : VRel w (.inst i) (.inst i')
  /-- A table relates to a table with related rows, when its rows are distinct, so that a key
  matches at most one row of either. -/
  | keyed {rows rows' : List (Instance × List Value)} (hl : rows.length = rows'.length)
      (hi : ∀ (k : Nat) r r', rows[k]? = some r → rows'[k]? = some r' → IRel w r.1 r'.1)
      (hn : ∀ (k : Nat) r r', rows[k]? = some r → rows'[k]? = some r' →
        r.2.length = r'.2.length)
      (hv : ∀ (k : Nat) r r' (n : Nat) x x', rows[k]? = some r → rows'[k]? = some r' →
        r.2[n]? = some x → r'.2[n]? = some x' → VRel w x x')
      (hd : Distinct rows) : VRel w (.keyed rows) (.keyed rows')

/-- A thunk of the source and a thunk it may become in the target world. -/
inductive TRel (w : World) : Thunk → Thunk → Prop where
  | same {t : Thunk} : TRel w t t
  | ready {v v' : Value} (h : VRel w v v') : TRel w (.ready v) (.ready v')
  | pending {e : Expr} {Φ Φ' : Frame} (h : FRel w Φ Φ') : TRel w (.pending e Φ) (.pending e Φ')

/-- An instance of the source and an instance it may become in the target world: the same
definition and a path it may become, with related arguments for the same members.
At the shared row of an accepting world, every argument instead has a proof of
ordinary data and a member that can be supplied. -/
inductive IRel (w : World) : Instance → Instance → Prop where
  | same {i : Instance} : IRel w i i
  | possible {d : Nat} {p : Key} {args : List (Nat × Thunk)} (hr : w.Rows)
      (hp : Key.Gen w p rowPath)
      (ha : ∀ l t, (Instance.mk d p args).argument l = some t → Inherited w d l t) :
      IRel w (.mk d p args) (.mk d rowPath [])
  | mk {d : Nat} {p p' : Key} {args args' : List (Nat × Thunk)} (hp : Key.Gen w p p')
      (hl : args.length = args'.length)
      (hm : ∀ (k : Nat) a a', args[k]? = some a → args'[k]? = some a' → a.1 = a'.1)
      (h : ∀ (k : Nat) a a', args[k]? = some a → args'[k]? = some a' → TRel w a.2 a'.2) :
      IRel w (.mk d p args) (.mk d p' args')

/-- A frame of the source and a frame it may become in the target world: a related instance, the
same owner, and binders that keep their thunk and position, or that bind an element at a position
of a list that may have a `present` source in the target, whose element is covered there
(`ElemCov`), and become the unknown element of that list. -/
inductive FRel (w : World) : Frame → Frame → Prop where
  | same {Φ : Frame} : FRel w Φ Φ
  | base {i i' : Instance} {ow : Option Nat} (h : IRel w i i') :
      FRel w (.mk i [] ow) (.mk i' [] ow)
  | keep {Φ Ψ : Frame} {op : Expr} {t t' : Thunk} {j : Nat} (h : FRel w Φ Ψ)
      (ht : TRel w t t') : FRel w (Φ.extend op t j) (Ψ.extend op t' j)
  | elem {Φ Ψ : Frame} {op l b : Expr} {t : Thunk} {j : Nat} (h : FRel w Φ Ψ) (hj : j ≠ 0)
      (hop : op.bodyOp? = some (l, b)) (hp : MayBePresent w ⟨Ψ, l⟩)
      (hc : ElemCov w ⟨Ψ, l⟩ t) :
      FRel w (Φ.extend op t j) (Ψ.extend op (.pending l Ψ) 0)

/-- An outcome of the source and an outcome it may become in the target world: a related value, or
a violation that has a `present` source when the source one has. -/
inductive ORel (w : World) : Outcome → Outcome → Prop where
  | val {v v' : Value} (h : VRel w v v') : ORel w (.val v) (.val v')
  | violation {S S' : List Source} {hS : S ≠ []} {hS' : S' ≠ []}
      (hp : (Outcome.violation S hS).HasPresent → (Outcome.violation S' hS').HasPresent) :
      ORel w (.violation S hS) (.violation S' hS')

/-- An element of a list of the source is covered at a target place: an expression by an element
that the lists of the place may hold in a related frame, a rigid value by the unknown
element, or any value by an element that may be a related outcome. In the accepting
world a suspended scalar also uses the unknown element. -/
inductive ElemCov (w : World) : Place → Thunk → Prop where
  | pending {π : Place} {e : Expr} {Φ Ψ : Frame} (ht : ElemFrom w π (.pending e Ψ))
      (h : FRel w Φ Ψ) : ElemCov w π (.pending e Φ)
  | ordinary {π : Place} {e : Expr} {Φ Ψ : Frame} {E : Elem} (hr : w.Rows) (he : E.NoInstance)
      (ht : ThunkTyW w.ctx.prog w.ctx.ann Φ (.pending e Ψ) (.elem E)) :
      ElemCov w π (.pending e Ψ)
  | scalar {π : Place} {v : Value} (hv : v.Rigid) :
      ElemCov w π (.ready v)
  | ready {π : Place} {v : Value} {t : Thunk} {o : Outcome} (ht : ElemFrom w π t)
      (ho : ForceOut w t o) (h : ORel w (.val v) o) : ElemCov w π (.ready v)

end

/-- A place of the source and a place it may become in the target world: the same expression in a
related frame. -/
def PRel (w : World) (π π' : Place) : Prop := π.expr = π'.expr ∧ FRel w π.frame π'.frame

/-! ## Covered outcomes -/

/-- A value of the source and a value that a target place may have for it: related, or a list
whose elements are covered by what the lists of the place may hold, whatever the target value is,
or a range of two such. A target place has no list for a list of the source that only the source
request supplies; a range of the source that holds such a list is a range of the target that holds a
rigid value in its place. -/
inductive VHole (w : World) (π : Place) : Value → Value → Prop where
  | rel {v v' : Value} (h : VRel w v v') : VHole w π v v'
  | list {v v' : Value} {ts : List Thunk} (hv : v.asList? = some ts)
      (h : ∀ t ∈ ts, ElemCov w π t) : VHole w π v v'
  | range {a b a' b' : Value} (ha : VHole w π a a') (hb : VHole w π b b') :
      VHole w π (.range a b) (.range a' b')

/-- An outcome of the source is covered at a target place: the place may have a related outcome; or
the outcome is a list, the place may have a `present` source, and every element of the list is
covered by what the lists of the place may hold; or the outcome is a value, the place may have a
`present` source, and the place may have a value that it relates to with lists in its place
(`VHole`). -/
def Covered (w : World) (π : Place) (o : Outcome) : Prop :=
  (∃ o', MayOut w π o' ∧ ORel w o o') ∨
    (MayBePresent w π ∧ ∃ v ts, o = .val v ∧ v.asList? = some ts ∧ ∀ t ∈ ts, ElemCov w π t) ∨
    (MayBePresent w π ∧ ∃ v v', o = .val v ∧ MayOut w π (.val v') ∧ VHole w π v v')

/-- An outcome of forcing a source thunk is covered by a target thunk: forcing it may give a related
outcome, or it is an expression whose place covers the outcome. -/
def ForceCovered (w : World) (t : Thunk) (o : Outcome) : Prop :=
  (∃ o', ForceOut w t o' ∧ ORel w o o') ∨ ∃ e Ψ, t = .pending e Ψ ∧ Covered w ⟨Ψ, e⟩ o

/-- What the rule of a source place gives, its outcome and its reads, is covered at a target place:
the outcome is covered, and every place it reads relates to a place that the target place may
read. -/
def StepCov (w : World) (π : Place) (rs : List Place) (o : Outcome) : Prop :=
  Covered w π o ∧ ∀ r ∈ rs, ∃ r', PRel w r r' ∧ MayRead' w π r'

/-- The unrestricted simulation follows every read. For the accepting query,
only reads whose elements can carry instances need to be followed. -/
def StepCovData (w : World) (π : Place) (rs : List Place) (o : Outcome) : Prop :=
  Covered w π o ∧ ∀ r ∈ rs, (w.Rows → ¬ DataRead w r) → ∃ r', PRel w r r' ∧ MayRead' w π r'

theorem StepCov.data {w : World} {π : Place} {rs : List Place} {o : Outcome}
    (h : StepCov w π rs o) : StepCovData w π rs o := ⟨h.1, fun r hr _ => h.2 r hr⟩

theorem StepCovData.all {w : World} {π : Place} {rs : List Place} {o : Outcome}
    (h : StepCovData w π rs o) (hn : ¬ w.Rows) : StepCov w π rs o :=
  ⟨h.1, fun r hr => h.2 r hr (fun hr => absurd hr hn)⟩

/-- The places that a source rule reads have, in `M`, outcomes of the source world, covered at every
related target place. -/
def ReadsCov (w₁ w₂ : World) (M : Memo) (rs : List Place) : Prop :=
  ∀ r ∈ rs, ∀ o, M r = some o → MayOut w₁ r o ∧ ∀ r', PRel w₂ r r' → Covered w₂ r' o

/-! ## The two worlds -/

/-- What the source and the target worlds have in common, with the keys `O₁` and `O₂` that their
requests may yet supply: the program, precision and annotations, a planned program, requests that a
plan accepts, and keys that may yet be supplied that a request can supply and does not; a key that
the target may yet supply while its request supplies some key is of a member with no fallback. A
member that the source may yet supply is at a key that it may yet supply (`sup₁`). The target may
yet supply the member of a frame that a source frame becomes, when the key of the source matches a
key that the target may yet supply, the source frame being at the site of its path when the requests
of the target may give rows (`sup₂`); and no key that a target whose requests give no rows may yet
supply is the key of a list (`nolist₂`). A place changes in either world only when it may have a
`present` source there (`World.IsFix`). -/
structure SimWorlds (w₁ w₂ : World) (O₁ O₂ : Key → Prop) : Prop where
  prog : w₁.ctx.prog = w₂.ctx.prog
  δ : w₁.ctx.δ = w₂.ctx.δ
  ann : w₁.ctx.ann = w₂.ctx.ann
  planned : Planned w₂.ctx.prog w₂.ctx.ann
  intake₁ : w₁.ctx.Intake
  intake₂ : w₂.ctx.Intake
  open₁ : ∀ k, O₁ k → w₁.ctx.req k = none ∧ w₁.ctx.evidence.KeyOf w₁.ctx.prog k
  open₂ : ∀ k, O₂ k → w₂.ctx.req k = none ∧ w₂.ctx.evidence.KeyOf w₂.ctx.prog k
  pend₂ : ∀ k k' rv, O₂ k → w₂.ctx.req k' = some rv →
    w₂.ctx.evidence.KeyOfNoFallback w₂.ctx.prog k
  sup₁ : ∀ Φ l, w₁.Supplies Φ l → ∃ k, Key.Matches (Φ.keyOf l) k ∧ O₁ k
  noRows : ∀ {Φ l}, w₁.Supplies Φ l → ¬ w₁.Rows ∧ ¬ w₂.Rows
  sup₂ : ∀ {Φ₁ Φ₂ : Frame} {l : Nat} {K : Key}, FRel w₂ Φ₁ Φ₂ →
    (w₂.Rows → Ren.MS w₁.ctx.evidence Φ₁.instance.definition Φ₁.instance.path) →
    Φ₂.instance.argument l = none → Key.Matches (Φ₁.keyOf l) K → O₂ K → w₂.Supplies Φ₂ l
  inherited : ∀ {Φ : Frame} {l D m}, w₂.Rows → Φ.instance.argument l = none →
    w₂.ctx.prog.definitions[Φ.instance.definition]? = some D → D.member l = some m →
    m.expr.IsGiven → m.ty.Suppliable → w₂.Supplies Φ l
  nolist₂ : ¬ w₂.Rows → ∀ {K p : Key} {l d : Nat} {D : Definition} {m : MemberDecl} {E : Elem},
    O₂ K → K = p ++ [.label l] → w₂.ctx.evidence.site p = some d →
    w₂.ctx.prog.definitions[d]? = some D → D.member l = some m → m.ty ≠ .list E
  fix₁ : ∀ ρ, w₁.Changes ρ → MayBePresent w₁ ρ
  fix₂ : ∀ ρ, w₂.Changes ρ → MayBePresent w₂ ρ

/-! ## Keys on which the two requests agree -/

/-- The two worlds agree on a key: a key the source may yet supply the target may too, and the
target request supplies what the source request does, or the target may yet supply it. -/
def KeyAgree (w₁ w₂ : World) (O₁ O₂ : Key → Prop) (K : Key) : Prop :=
  (O₁ K → O₂ K) ∧
    (w₁.ctx.req K = w₂.ctx.req K ∨ (w₂.ctx.req K = none ∧ O₂ K))

/-- The keys whose request values the rule of a `given` of the world consults: the keys its key
matches, and the keys of the lists whose rows a value supplied for one of them names. -/
def World.Consults (w : World) (π : Place) (K : Key) : Prop :=
  ∃ Φ l fb, π = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    (Key.Matches (Φ.keyOf l) K ∨
      ∃ K' rv, Key.Matches (Φ.keyOf l) K' ∧ w.ctx.req K' = some rv ∧ ReqVal.RowKey rv K)

/-- The places whose outcomes what a place may be in the world depends on: the places it may read,
the list of a list operator and of a pick, the list that the unknown element is an element of, and
the place of an element that the lists of a place may hold. -/
inductive World.Dep (w : World) (π : Place) : Place → Prop where
  | here : World.Dep w π π
  | read {ρ ρ' : Place} (h : World.Dep w π ρ) (hr : MayRead' w ρ ρ') : World.Dep w π ρ'
  | list {Φ : Frame} {e l b : Expr} (h : World.Dep w π ⟨Φ, e⟩) (hb : e.bodyOp? = some (l, b)) :
      World.Dep w π ⟨Φ, l⟩
  | pick {Φ : Frame} {x l : Expr} (h : World.Dep w π ⟨Φ, x⟩) (hx : x.picksFrom? = some l) :
      World.Dep w π ⟨Φ, l⟩
  | bound {Φ Ψ : Frame} {k : Nat} {l op : Expr} (h : World.Dep w π ⟨Φ, .binder k⟩)
      (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) : World.Dep w π ⟨Ψ, l⟩
  | elem {ρ : Place} {e : Expr} {Ψ : Frame} (h : World.Dep w π ρ)
      (ht : ElemFrom w ρ (.pending e Ψ)) : World.Dep w π ⟨Ψ, e⟩

/-- The two worlds agree on the keys that the rule of a source place consults, and, when the
requests of the target may give rows, the frame of the place is at the site of its path: every site
that the path of its instance stands for has the definition of the instance (`Ren.MS`). -/
structure LocalAgree (w₁ w₂ : World) (O₁ O₂ : Key → Prop) (π : Place) : Prop where
  keys : ∀ K, w₁.Consults π K → KeyAgree w₁ w₂ O₁ O₂ K
  good : w₂.Rows → GoodP w₁ w₁.ctx.ann π
  sited : w₂.Rows → Ren.MS w₁.ctx.evidence π.frame.instance.definition π.frame.instance.path

/-- The two worlds agree on the keys that the source consults for what a place may be, at places in
frames at the sites of their paths when the requests of the target may give rows. -/
def SimAgree (w₁ w₂ : World) (O₁ O₂ : Key → Prop) (π : Place) : Prop :=
  ∀ ρ, World.Dep w₁ π ρ → LocalAgree w₁ w₂ O₁ O₂ ρ

/-! ## The groups of the rules of places -/

/-- The groups of expressions whose rules the parts of the simulation follow. -/
inductive SimGroup where
  | basic
  | strict
  | list
  | given

/-- The group of an expression. -/
def Expr.simGroup : Expr → SimGroup
  | .boolean _ | .number _ | .text _ | .self | .name _ | .binder _ | .project .. | .apply ..
  | .isVeto _
  | .sizeOf .. | .choose .. | .and _ | .or _ => .basic
  | .prim .. | .range .. | .lower _ | .upper _ | .member .. | .violate .. | .unit _ | .append ..
  | .top .. | .lookup .. => .strict
  | .list .. | .map .. | .filter .. | .sort .. | .find .. | .any .. | .all .. | .sum ..
  | .product .. | .first _ | .last _ | .unique _ | .index _ => .list
  | .given .. => .given

end Lemma.Ir
