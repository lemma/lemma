module
public import Proofs.Query.RoomCountUniv

/-! **The places of the place table**, the
universe `U.places` of the ledger, as a set of the Lean model, with the membership of each kind of
`World::id` call and the finite count of their union.

The Rust gives an id (`World::id`, `world.rs`, `machine.rs`) at 21 call sites that run in `query`
and `must` (`global_places`, `world.rs` 1706, is `#[cfg(test)]`). Each place it gives an id to is
one of:

- a place the run ensures (`Ens`): the entry, and every place one step of the run asks for from a
  place it ensures (`IdStep`): what `StepOwn` asks (the reads of the canonical place but the global
  reads, `MayReadOwn`; the walks of the units of the values the request supplies to its `given`;
  the walks to the roots canonicalizing meets; the canonical places of the global reads), the places
  the element rules of the canonical place recall (`ElemSrc`: `World::elements`,
  `fallback_elements`, `element_rules`, the lists the rules of `compute` take, and the member places
  at the instances of the operand of a projection), and the places the global walk of an open
  `given` reads at the instances it visits (`GWalk`); for `must` also the places its rules need
  (`MustStep`);
- the canonical place of a place it ensures (`World::canonicalize`);
- a read or a family of the record of a place it ensures (`World::materialize`, `ids_of`: only the
  final images), with the record of the run (`rec`).

The universe is what the Rust gives ids to, not `DemRaw`: the Rust reads the global reads of an
open `given` only through `Machine::globals`, at canonical instances (`global_reads_of`), and walks
the units of the value the request supplies only (`given_reads`, `request_reads`: the value of
`ctx.request.lookup(key)`), so `IdStep` has no `AStep.openReads` read and no walk of a unit a request
may yet supply. It also has what `DemRaw` lacks: the heads,
tails, found elements and conditions of `elements`, the lists the rules of `compute` recall before
they check `Top`, the places of the global walk at instances on no way to a unit.

`Pid = Dc + Cm * (rrSum + matSum) + 3 * Rreq`. Ordinary reads can be finished record
endpoints, so the two middle kinds share their occurrence budgets. -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link Lemma.Link.RoomLedger

/-! ## What one step of the run gives an id to -/

/-- The places whose records the rules of the canonical place `π` recall besides `MayReadOwn`
(`World::compute`): the list a pick (`pick_rules`, `picked_elements`, `end_elements`,
`find_elements`), a list operator (`body_rules`) or `unique`/`index` (`key_rules`) takes, the
operand of a projection and the member at every instance it may be (`member_elements`), the list of
the unknown element (`element_rules`), the pending elements of a list a pick takes
(`picked_elements`), the head and the last element of each list (`end_elements`), the conditions and
the pending elements of `find` (`conditions`, `found_elements`; the conditions only over a list that
is not `Top`, `lists_of`, so one that does not change: `World.IsFix`), and the fallback of a `given`
(`fallback_elements`). -/
inductive ElemSrc (w : World) : Place → Place → Prop where
  | pickList {Φ : Frame} {x l : Expr} (hx : x.picksFrom? = some l) : ElemSrc w ⟨Φ, x⟩ ⟨Φ, l⟩
  | bodyList {Φ : Frame} {e l b : Expr} (hb : e.bodyOp? = some (l, b)) : ElemSrc w ⟨Φ, e⟩ ⟨Φ, l⟩
  | keyList {Φ : Frame} {x l : Expr} (hx : x = .unique l ∨ x = .index l) :
      ElemSrc w ⟨Φ, x⟩ ⟨Φ, l⟩
  | operand {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} :
      ElemSrc w ⟨Φ, .project e l ds ty⟩ ⟨Φ, e⟩
  | member {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
      ElemSrc w ⟨Φ, .project e l ds ty⟩ ⟨j.frame l, m.expr⟩
  | binderList {Φ : Frame} {k : Nat} {l : Expr} {Ψ : Frame} {op : Expr}
      (hk : Φ.bound[k]? = some ((.pending l Ψ, 0), op)) : ElemSrc w ⟨Φ, .binder k⟩ ⟨Ψ, l⟩
  | picked {Φ : Frame} {x l e : Expr} {Ψ : Frame} (hx : x.picksFrom? = some l)
      (hl : ElemFrom w ⟨Φ, l⟩ (.pending e Ψ)) : ElemSrc w ⟨Φ, x⟩ ⟨Ψ, e⟩
  | head {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk}
      (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some (.pending e Ψ :: ts)) :
      ElemSrc w ⟨Φ, .first l⟩ ⟨Ψ, e⟩
  | tail {Φ : Frame} {l e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk}
      (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
      (hlt : ts.getLast? = some (.pending e Ψ)) : ElemSrc w ⟨Φ, .last l⟩ ⟨Ψ, e⟩
  | cond {Φ : Frame} {l c : Expr} {v : Value} {ts : List Thunk} {k : Nat} {t : Thunk}
      (hch : ¬ w.Changes ⟨Φ, l⟩) (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
      (hk : ts[k]? = some t) : ElemSrc w ⟨Φ, .find l c⟩ ⟨Φ.extend (.find l c) t (k + 1), c⟩
  | found {Φ : Frame} {l c e : Expr} {Ψ : Frame} {v : Value} {ts : List Thunk} {k : Nat}
      (hl : MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts)
      (hk : ts[k]? = some (.pending e Ψ)) : ElemSrc w ⟨Φ, .find l c⟩ ⟨Ψ, e⟩
  | fallback {Φ : Frame} {l : Nat} {e : Expr} : ElemSrc w ⟨Φ, .given l (some e)⟩ ⟨Φ, e⟩

/-- Every root on a key is the representative of its class: the key of a canonical instance. -/
def CanonKey (ch : Key → Key) (k : Key) : Prop :=
  ∀ n, RootAt k n → ch (k.take n) = k.take n

/-- An instance that a global walk visits (`global_walk`): `AInstanceAt` reaches it at its path, a
sited key (`WalkInst`), and the walk keeps it canonical (`canonical_child`). -/
def WalkC (w : World) (ch : Key → Key) (I : Instance) : Prop :=
  (∃ rs, AInstanceAt w I.path I rs) ∧ Sited w I.path ∧ CanonKey ch I.path

/-- The places that the global walk of the open `given` `π` reads (`global_reads_of`,
`global_children`): at an instance it visits, the place of an application (`global_apps`,
`app_children`), the list of a member whose rows reading a unit reads (`lead_rows`,
`row_children`), and the size of a unit that a value of the shape of the member of `π` names at a
key the instance's path matches (`own_sizes`). -/
inductive GWalk (w : World) (ch : Key → Key) : Place → Place → Prop where
  | app {π : Place} {I : Instance} {n : Nat} {l : Option Nat} {e : Expr} (hI : WalkC w ch I)
      (he : w.ctx.evidence.application I.definition n = some (l, e)) :
      GWalk w ch π ⟨I.frameOf l, e⟩
  | list {π : Place} {I : Instance} {l : Nat} {D : Definition} {m : MemberDecl} (hI : WalkC w ch I)
      (hD : w.ctx.prog.definitions[I.definition]? = some D) (hm : D.member l = some m)
      (hr : w.RowsRead I l m) : GWalk w ch π ⟨I.frame l, m.expr⟩
  | size {Φ : Frame} {l : Nat} {fb : Option Expr} {I : Instance} {D : Definition} {m : MemberDecl}
      {rv : ReqVal} {f : Key × Nat × Nat × Int} (hI : WalkC w ch I)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hsh : Shape w.ctx Φ.instance.definition l m.ty rv) (hf : rv.Names f)
      (hk : Key.Matches I.path f.1) :
      GWalk w ch ⟨Φ, .given l fb⟩ ⟨I.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩

/-- A factor (unit at a key) that a value of the request names. -/
def ReqFactor (c : Ctx) (f : Key × Nat × Nat × Int) : Prop :=
  ∃ k rv, c.req k = some rv ∧ rv.Names f

/-- A unit that the `given` `π` reads along a path from the value the request supplies to it
(`given_reads`, `request_reads`): one that the value names, of the shape of its member, whose
expression is the `given` itself. `UnitKey` with the request's value only (not
`World.Supplies`). -/
def UnitKeyReq (w : World) (π : Place) (f : Key × Nat × Nat × Int) : Prop :=
  ∃ (Φ : Frame) (l : Nat) (fb : Option Expr) (D : Definition) (m : MemberDecl) (rv : ReqVal),
    π = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
    m.expr = .given l fb ∧ Shape w.ctx Φ.instance.definition l m.ty rv ∧ rv.Names f ∧
    w.ctx.req (Φ.keyOf l) = some rv

theorem UnitKeyReq.reqFactor {w : World} {π : Place} {f : Key × Nat × Nat × Int}
    (h : UnitKeyReq w π f) : ReqFactor w.ctx f := by
  obtain ⟨Φ, l, -, -, -, rv, -, -, -, -, -, -, hf, hr⟩ := h
  exact ⟨Φ.keyOf l, rv, hr, hf⟩

/-- What computing the record of a canonical place asks for in the Rust: the places its rules read
but the global reads (`MayReadOwn`, as the reads of a record, `ARec.Rep`), and the walks of the
units of the value the request supplies to its `given`. -/
inductive DemandsOwn (w : World) : Place → Place → Prop where
  | read {π ρ : Place} (h : MayReadOwn w π ρ) : DemandsOwn w π ρ
  | unit {π ρ : Place} {f : Key × Nat × Nat × Int} (hf : UnitKeyReq w π f)
      (hw : WalkDem w (ToUnit f.1) ρ) : DemandsOwn w π ρ

/-- One step of the demand the Rust follows from a place whose record it asks for: what its
canonical place asks for (`DemandsOwn`), a walk to a root that canonicalizing it meets, or the
canonical place of a global read of its canonical place (`Machine::globals`). `Step` with
`DemandsOwn` for `Demands`. -/
def StepOwn (w : World) (ch : Key → Key) (ρ σ : Place) : Prop :=
  (∃ π, Canon w ch 0 ρ π ∧ DemandsOwn w π σ) ∨ (∃ R, Meets w ch 0 ρ R ∧ WalkDem w (ToRoot R) σ) ∨
    (∃ π τ, Canon w ch 0 ρ π ∧ OpenRead w π τ ∧ Canon w ch 0 τ σ)

/-- One step of the run from a place it ensures: what `StepOwn` asks, what the element rules of its
canonical place recall, and what the global walk of its canonical place reads when it is an open
`given`. -/
def IdStep (w : World) (ch : Key → Key) (ρ σ : Place) : Prop :=
  StepOwn w ch ρ σ ∨ (∃ π, Canon w ch 0 ρ π ∧ ElemSrc w π σ) ∨
    (∃ π, Canon w ch 0 ρ π ∧ OpenGiven w π ∧ GWalk w ch π σ)

section Sets

variable (k : RunKind) (w : World) (ch : Key → Key) (π₀ : Place)

/-- **The places the run ensures** (`World::ensure`, `push_need`, `recall`, `rep`, `record`,
`canonical_of`, `push_needs`) from the entry `π₀`: for `must` after the needs of its rules. -/
def Ens : Place → Prop :=
  match k with
  | .query => Relation.ReflTransGen (IdStep w ch) π₀
  | .must => fun σ => ∃ ρ, Relation.ReflTransGen (MustStep w ch) π₀ ρ ∧
      Relation.ReflTransGen (IdStep w ch) ρ σ

/-- **The places of the place table of the run**, with the records `rec` of the run: the places
it ensures, their canonical places, and the reads and families of their records (the final images
of `materialize`). -/
def Ids (rec : Place → ARec → Prop) (π : Place) : Prop :=
  Ens k w ch π₀ π ∨ (∃ ρ, Ens k w ch π₀ ρ ∧ Canon w ch 0 ρ π) ∨
    ∃ σ a, Ens k w ch π₀ σ ∧ rec σ a ∧ π ∈ a.reads ++ a.families

end Sets

/-! ## Membership per kind (for the layer specs) -/

section Membership

variable {k : RunKind} {w : World} {ch : Key → Key} {π₀ : Place}

theorem ens_step {σ τ : Place} (h : Ens k w ch π₀ σ) (hs : IdStep w ch σ τ) :
    Ens k w ch π₀ τ := by
  cases k
  · exact Relation.ReflTransGen.tail h hs
  · obtain ⟨ρ, h1, h2⟩ := h
    exact ⟨ρ, h1, Relation.ReflTransGen.tail h2 hs⟩

/-- The entry: `ensure`/`record` of `close`, `must`'s first place. -/
theorem ens_entry : Ens k w ch π₀ π₀ := by
  cases k
  · exact Relation.ReflTransGen.refl
  · exact ⟨π₀, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- A place one `StepOwn` asks for: a read or a walk of a unit of the canonical place, a walk to a
root met, the canonical place of a global read. -/
theorem ens_of_step {σ τ : Place} (h : Ens k w ch π₀ σ) (hs : StepOwn w ch σ τ) :
    Ens k w ch π₀ τ :=
  ens_step h (Or.inl hs)

/-- A place the element rules of the canonical place recall. -/
theorem ens_of_elemSrc {σ π τ : Place} (h : Ens k w ch π₀ σ) (hc : Canon w ch 0 σ π)
    (hs : ElemSrc w π τ) : Ens k w ch π₀ τ :=
  ens_step h (Or.inr (Or.inl ⟨π, hc, hs⟩))

/-- A place the global walk of the canonical place reads. -/
theorem ens_of_gwalk {σ π τ : Place} (h : Ens k w ch π₀ σ) (hc : Canon w ch 0 σ π)
    (hg : OpenGiven w π) (hs : GWalk w ch π τ) : Ens k w ch π₀ τ :=
  ens_step h (Or.inr (Or.inr ⟨π, hc, hg, hs⟩))

/-- A read of the canonical place but a global read (`DemandsOwn.read`). -/
theorem ens_of_read {σ π τ : Place} (h : Ens k w ch π₀ σ) (hc : Canon w ch 0 σ π)
    (hr : MayReadOwn w π τ) : Ens k w ch π₀ τ :=
  ens_of_step h (Or.inl ⟨π, hc, .read hr⟩)

/-- A place on the walk of a unit of the value the request supplies to the canonical `given`
(`DemandsOwn.unit`). -/
theorem ens_of_unit {σ π τ : Place} {f : Key × Nat × Nat × Int} (h : Ens k w ch π₀ σ)
    (hc : Canon w ch 0 σ π) (hf : UnitKeyReq w π f) (hw : WalkDem w (ToUnit f.1) τ) :
    Ens k w ch π₀ τ :=
  ens_of_step h (Or.inl ⟨π, hc, .unit hf hw⟩)

/-- A place on the walk to a root that canonicalizing meets (`root_reached`). -/
theorem ens_of_root {σ τ : Place} {R : Key} (h : Ens k w ch π₀ σ) (hm : Meets w ch 0 σ R)
    (hw : WalkDem w (ToRoot R) τ) : Ens k w ch π₀ τ :=
  ens_of_step h (Or.inr (Or.inl ⟨R, hm, hw⟩))

/-- The canonical place of a global read of the canonical place (`Machine::globals`). -/
theorem ens_of_open {σ π τ υ : Place} (h : Ens k w ch π₀ σ) (hc : Canon w ch 0 σ π)
    (ho : OpenRead w π τ) (hu : Canon w ch 0 τ υ) : Ens k w ch π₀ υ :=
  ens_of_step h (Or.inr (Or.inr ⟨π, τ, hc, ho, hu⟩))

/-- `must`: a place the rules of `must` need from a place of its stack. -/
theorem ens_of_must {ρ σ : Place} (h : Relation.ReflTransGen (MustStep w ch) π₀ ρ)
    (hs : MustStep w ch ρ σ) : Ens .must w ch π₀ σ :=
  ⟨σ, Relation.ReflTransGen.tail h hs, Relation.ReflTransGen.refl⟩

variable {rec : Place → ARec → Prop}

/-- An ensured place has an id (`ensure`, `push_need`, `recall`, `push_needs`, ...). -/
theorem ids_of_ens {π : Place} (h : Ens k w ch π₀ π) : Ids k w ch π₀ rec π := Or.inl h

/-- The canonical place of an ensured place has an id (`canonicalize`). -/
theorem ids_of_canon {ρ π : Place} (h : Ens k w ch π₀ ρ) (hc : Canon w ch 0 ρ π) :
    Ids k w ch π₀ rec π :=
  Or.inr (Or.inl ⟨ρ, h, hc⟩)

/-- A read or a family of the record of an ensured place has an id (`materialize`, `ids_of`). -/
theorem ids_of_image {σ π : Place} {a : ARec} (h : Ens k w ch π₀ σ) (ha : rec σ a)
    (hπ : π ∈ a.reads ++ a.families) : Ids k w ch π₀ rec π :=
  Or.inr (Or.inr ⟨σ, a, h, ha, hπ⟩)

end Membership

/-! ## The four kinds of `Pid` -/

section Kinds

variable (k : RunKind) (w : World) (ch : Key → Key) (π₀ : Place) (rec : Place → ARec → Prop)

/-- A place on the reads of a unit of a value the request supplies to a `given`: a walk of the
unit (`DemandsOwn.unit`), or what reading it reads (`UnitReads`, `MayReadOwn.supplied`)
(`unit_reads_of`, `request_reads`). Its factor is one the request names (`UnitKeyReq.reqFactor`). -/
def SupWalk (σ : Place) : Prop :=
  ∃ π f, UnitKeyReq w π f ∧ (WalkDem w (ToUnit f.1) σ ∨ ∃ rs, UnitReads w f rs ∧ σ ∈ rs)

/-- The kind of `3 * Rreq`: a place on the reads of a supplied amount, or a read or family of the
record of an ensured one. -/
def SupOrigin (σ : Place) : Prop :=
  SupWalk w σ ∨ ∃ τ a, Ens k w ch π₀ τ ∧ SupWalk w τ ∧ rec τ a ∧ σ ∈ a.reads ++ a.families

/-- A place the element rules of a canonical place recall, or a read or
family of the record of an ensured place (the final images of `materialize`). -/
def MatOrigin (σ : Place) : Prop :=
  (∃ ρ π, Ens k w ch π₀ ρ ∧ Canon w ch 0 ρ π ∧ ElemSrc w π σ) ∨
    ∃ τ a, Ens k w ch π₀ τ ∧ rec τ a ∧ σ ∈ a.reads ++ a.families

/-- The canonical places of the table (`Dc`). -/
def KCanon : Set Place := {π | Ids k w ch π₀ rec π ∧ Canon w ch 0 π π}

/-- The other places on the reads of the supplied amounts (`3 * Rreq`). -/
def KSup : Set Place :=
  {π | Ids k w ch π₀ rec π ∧ ¬ Canon w ch 0 π π ∧ SupOrigin k w ch π₀ rec π}

/-- The other places materialized or recalled by the element rules. -/
def KMat : Set Place :=
  {π | Ids k w ch π₀ rec π ∧ ¬ Canon w ch 0 π π ∧ ¬ SupOrigin k w ch π₀ rec π ∧
    MatOrigin k w ch π₀ rec π}

/-- The rest: places that are not canonical, read by the steps and rules of canonical places
in the joint count. -/
def KRead : Set Place :=
  {π | Ids k w ch π₀ rec π ∧ ¬ Canon w ch 0 π π ∧ ¬ SupOrigin k w ch π₀ rec π ∧
    ¬ MatOrigin k w ch π₀ rec π}

end Kinds

/-- A set held by a finset of at most `n` places. -/
def FinLe (S : Set Place) (n : Nat) : Prop := ∃ s : Finset Place, (∀ π ∈ S, π ∈ s) ∧ s.card ≤ n

theorem FinLe.union {S T : Set Place} {m n : Nat} (hS : FinLe S m) (hT : FinLe T n) :
    FinLe (S ∪ T) (m + n) := by
  obtain ⟨s, hs, hsc⟩ := hS
  obtain ⟨t, ht, htc⟩ := hT
  refine ⟨s ∪ t, fun π hπ => ?_, (Finset.card_union_le s t).trans (by omega)⟩
  rcases hπ with h | h
  · exact Finset.mem_union_left t (hs π h)
  · exact Finset.mem_union_right s (ht π h)

theorem FinLe.mono {S T : Set Place} {n : Nat} (h : FinLe T n) (hs : S ⊆ T) : FinLe S n := by
  obtain ⟨t, ht, htc⟩ := h
  exact ⟨t, fun π hπ => ht π (hs hπ), htc⟩

section Counts

variable (k : RunKind) (w : World) (ch : Key → Key) (π₀ : Place) (rec : Place → ARec → Prop)

/-- **Every place of the table is of one of the four kinds.** -/
theorem ids_cover :
    {π | Ids k w ch π₀ rec π} ⊆
      KCanon k w ch π₀ rec ∪ KSup k w ch π₀ rec ∪ KMat k w ch π₀ rec ∪ KRead k w ch π₀ rec := by
  intro π h
  by_cases hc : Canon w ch 0 π π
  · exact Or.inl (Or.inl (Or.inl ⟨h, hc⟩))
  by_cases hs : SupOrigin k w ch π₀ rec π
  · exact Or.inl (Or.inl (Or.inr ⟨h, hc, hs⟩))
  by_cases hm : MatOrigin k w ch π₀ rec π
  · exact Or.inl (Or.inr ⟨h, hc, hs, hm⟩)
  · exact Or.inr ⟨h, hc, hs, hm⟩

/-- The exact partition shares one occurrence budget between its two unsupplied,
noncanonical parts. -/
structure PlaceCounts (P : Program) [ReadPolicy P] (A : Annotations) (N : Nat)
    (cells : Nat := reqCap) : Prop where
  canon : FinLe (KCanon k w ch π₀ rec) (Dc P A N)
  sup : FinLe (KSup k w ch π₀ rec) (3 * Rreq P A N (cells / 24))
  joint : FinLe (KMat k w ch π₀ rec ∪ KRead k w ch π₀ rec) (Cm * (rrSum P A N + matSum P A N))

/-- Union the three component covers using the request budget that paid for them. -/
theorem places_fit_at {P : Program} [ReadPolicy P] {A : Annotations} {N cells : Nat}
    (h : PlaceCounts k w ch π₀ rec P A N cells) : FinLe {π | Ids k w ch π₀ rec π}
      (Dc P A N + Cm * (rrSum P A N + matSum P A N) + 3 * Rreq P A N (cells / 24)) := by
  apply ((h.canon.union h.joint).union h.sup).mono
  intro σ id
  rcases ids_cover k w ch π₀ rec id with ((hc | hs) | hm) | hr
  · exact Or.inl (Or.inl hc)
  · exact Or.inr hs
  · exact Or.inl (Or.inr (Or.inl hm))
  · exact Or.inl (Or.inr (Or.inr hr))

/-- The finite cover of all IDs at the public planner bound. -/
theorem places_fit {P : Program} {A : Annotations} {N : Nat}
    (h : PlaceCounts k w ch π₀ rec P A N) : FinLe {π | Ids k w ch π₀ rec π} (Pid P A N) :=
  places_fit_at k w ch π₀ rec h

end Counts

/-! ## What the rest is -/

section Rest

variable {k : RunKind} {w : World} {ch : Key → Key} {π₀ : Place} {rec : Place → ARec → Prop}

/-- What the last step to a place of `KRead` can be: a read of a canonical place, a walk to a root,
the canonical place of a global read, a place of a global walk, or (from `Ens` alone) nothing else;
the walks of units and the element rules are `SupOrigin` and `MatOrigin`. -/
theorem idStep_rest {ρ π : Place} (hρ : Ens k w ch π₀ ρ) (hs : IdStep w ch ρ π)
    (hns : ¬ SupOrigin k w ch π₀ rec π) (hnm : ¬ MatOrigin k w ch π₀ rec π) :
    (∃ π', Canon w ch 0 ρ π' ∧ MayReadOwn w π' π) ∨ (∃ R, Meets w ch 0 ρ R ∧ WalkDem w (ToRoot R) π) ∨
      (∃ π' τ, Canon w ch 0 ρ π' ∧ OpenRead w π' τ ∧ Canon w ch 0 τ π) ∨
      (∃ π', Canon w ch 0 ρ π' ∧ OpenGiven w π' ∧ GWalk w ch π' π) := by
  rcases hs with (⟨π', hc, hd⟩ | hr | ho) | ⟨π', hc, he⟩ | hg
  · cases hd with
    | read h => exact Or.inl ⟨π', hc, h⟩
    | unit hf hw => exact absurd (Or.inl ⟨π', _, hf, Or.inl hw⟩) hns
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr (Or.inl ho))
  · exact absurd (Or.inl ⟨ρ, π', hρ, hc, he⟩) hnm
  · exact Or.inr (Or.inr (Or.inr hg))

/-- The cases of a place of `KRead` (`kRead_cases`). -/
def RestOut (k : RunKind) (w : World) (ch : Key → Key) (π₀ π : Place) : Prop :=
  π = π₀ ∨ (∃ ρ π', Ens k w ch π₀ ρ ∧ Canon w ch 0 ρ π' ∧ MayReadOwn w π' π) ∨
    (∃ ρ R, Ens k w ch π₀ ρ ∧ Meets w ch 0 ρ R ∧ WalkDem w (ToRoot R) π) ∨
    (∃ ρ π' τ, Ens k w ch π₀ ρ ∧ Canon w ch 0 ρ π' ∧ OpenRead w π' τ ∧ Canon w ch 0 τ π) ∨
    (∃ ρ π', Ens k w ch π₀ ρ ∧ Canon w ch 0 ρ π' ∧ OpenGiven w π' ∧ GWalk w ch π' π) ∨
    (∃ ρ, Ens k w ch π₀ ρ ∧ Canon w ch 0 ρ π) ∨
    (k = .must ∧ ∃ ρ, Relation.ReflTransGen (MustStep w ch) π₀ ρ ∧ MustStep w ch ρ π)

/-- **The places of `KRead`** (`RestOut`): the entry, a read of a canonical place, a place on a walk
to a root, the canonical place of an ensured place or of a global read, a place of a global walk,
or for `must` a place its rules need. Every case but the reads and the needs of `must` is a
canonical place when the roots on the paths of the representatives are their own (`RepsFixed`), so `KRead` is then the reads in the joint count. -/
theorem kRead_cases {π : Place} (h : π ∈ KRead k w ch π₀ rec) : RestOut k w ch π₀ π := by
  obtain ⟨hi, -, hns, hnm⟩ := h
  have last : ∀ {ρ : Place}, Ens k w ch π₀ ρ → IdStep w ch ρ π → RestOut k w ch π₀ π := by
    intro ρ hρ hs
    rcases idStep_rest hρ hs hns hnm with ⟨π', hc, hr⟩ | ⟨R, hm, hw⟩ | ⟨π', τ, hc, ho, hu⟩ |
      ⟨π', hc, hg, hw⟩
    · exact Or.inr (Or.inl ⟨ρ, π', hρ, hc, hr⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ρ, R, hρ, hm, hw⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ρ, π', τ, hρ, hc, ho, hu⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ρ, π', hρ, hc, hg, hw⟩))))
  rcases hi with he | ⟨ρ, hρ, hc⟩ | ⟨σ, a, hσ, ha, hπ⟩
  · cases k with
    | query =>
      cases he with
      | refl => exact Or.inl rfl
      | tail hab hs => exact last hab hs
    | must =>
      obtain ⟨ρ, h1, h2⟩ := he
      cases h2 with
      | refl =>
        cases h1 with
        | refl => exact Or.inl rfl
        | tail h0 hs =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, _, h0, hs⟩)))))
      | tail hab hs => exact last ⟨ρ, h1, hab⟩ hs
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ρ, hρ, hc⟩)))))
  · exact absurd (Or.inr ⟨σ, a, hσ, ha, hπ⟩) hnm

end Rest

/-! ## The universe's places -/

/-- The places of the universe: a finset that holds the places of the table, at most `Pid`. -/
noncomputable def placesOf {S : Set Place} {n : Nat} (h : FinLe S n) : Finset Place :=
  Classical.choose h

theorem mem_placesOf {S : Set Place} {n : Nat} (h : FinLe S n) {π : Place} (hπ : π ∈ S) :
    π ∈ placesOf h :=
  (Classical.choose_spec h).1 π hπ

theorem placesOf_card {S : Set Place} {n : Nat} (h : FinLe S n) : (placesOf h).card ≤ n :=
  (Classical.choose_spec h).2

end Lemma.Link.RoomCount
