module
public import Proofs.QueryRenameRoots

/-! The places that the query demands (proof plan G1, part B3a): the places whose records the Rust
world computes (`world.rs` `ensure`), from an entry, for `query` (`machine.rs` `close`, both
closures) and for `must` (`machine.rs` `must`), in the world of the requests that widen the request
and in the world of the requests that a plan may accept.

The Rust computes a record for a canonical place only: the place with each root on the path of its
instance, outermost first, swapped for the representative of its class (`World::canonicalize`,
`class_root`, `OneClass`). The representative is the first root of the class that the run meets; here
it is any choice of one root per class (`ClassChoice`), fixed for the run.

What computing the record of a canonical place demands (`World::compute`, the `Err(place)` of every
rule and of the abstract step) is:

- the places that its rules read (`MayRead'`): the reads of the abstract step on its witnesses, of
  the rules of a `given`, `element`, `pick`, `body`, `listOf`, the keys, and the elements
  (`ElemFrom`);
- the places on the walks along the keys of the units that a value of the shape of a `given` names,
  supplied (`MayRead'.supplied`) or that a request may yet supply (`openReads`, the global reads):
  at every instance that a walk reaches, the place of its next application and the list of its next
  row with the elements of that list (`WalkDem`, `World::walk`).

Canonicalizing a place demands the walk to every root it meets (`class_root`, `root_reached`).
`must` demands the places its rules need (`MustNeeds`, `Musts::form_set`) and, at each, its record.
The Rust panics where these relations have no step (a root at no site, a place not below the root
it is swapped at); those are bugs that the order lemmas of part B3b show impossible. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren

/-! ## Roots on a key -/

/-- The key has a root of length `n`: its parts `n - 2` and `n - 1` are a label and the position
`0`. -/
def RootAt (k : Key) (n : Nat) : Prop :=
  2 ≤ n ∧ ∃ l, k[n - 2]? = some (.label l) ∧ k[n - 1]? = some (.position 0)

/-- The first root of the key longer than `s` has the length `n` (`canon.rs` `first_root(segs, s +
1)`). -/
def FirstRoot (k : Key) (s n : Nat) : Prop :=
  RootAt k n ∧ s < n ∧ ∀ n', RootAt k n' → s < n' → n ≤ n'

/-- A key at a site: it matches a key whose site the evidence has (`class_root`: the root with its
positions `0` made `1` is a site). -/
def Sited (w : World) (k : Key) : Prop :=
  ∃ q dd, Key.Matches k q ∧ w.ctx.evidence.site q = some dd

/-- The path of the instance of a place. -/
abbrev Place.path (π : Place) : Key := π.frame.instance.path

/-! ## Classes and canonical places -/

/-- A choice of one root per class (`OneClass`): the representative of the class of each root. -/
structure ClassChoice (w : World) (ch : Key → Key) : Prop where
  rep : ∀ R dd, IsRoot w R dd → OneClass w R (ch R) dd
  one : ∀ R R' dd, OneClass w R R' dd → ch R' = ch R

/-- The place after meeting the root `R`: itself when `R` is the representative of its class, else
with `R` swapped for it. -/
noncomputable def next (ch : Key → Key) (R : Key) (π : Place) : Place :=
  if ch R = R then π else rP (swapK R (ch R)) π

/-- The canonical place of `π`, from the part `s` of its path on (`World::canonicalize`): the first
root longer than `s` is met at a site (`class_root`); when it is its own representative,
canonicalizing goes on after it; else it is a root (`IsRoot`), the place holds only keys below it
(`all_below`, `oP (Below R R)`), it is swapped for its representative, and canonicalizing goes on
after the representative. -/
inductive Canon (w : World) (ch : Key → Key) : Nat → Place → Place → Prop where
  | stop {s : Nat} {π : Place} (h : ∀ n, RootAt (Place.path π) n → n ≤ s) : Canon w ch s π π
  | swap {s n : Nat} {π π' : Place} (hf : FirstRoot (Place.path π) s n)
      (hs : Sited w ((Place.path π).take n))
      (hr : ch ((Place.path π).take n) ≠ (Place.path π).take n →
        ∃ dd, IsRoot w ((Place.path π).take n) dd)
      (hb : ch ((Place.path π).take n) ≠ (Place.path π).take n →
        oP (Below ((Place.path π).take n) ((Place.path π).take n)) π)
      (h : Canon w ch (ch ((Place.path π).take n)).length (next ch ((Place.path π).take n) π) π') :
      Canon w ch s π π'

/-- The roots that canonicalizing `π` from the part `s` on meets, each at a site (`class_root`,
which walks to each before it is known to be a root). -/
inductive Meets (w : World) (ch : Key → Key) : Nat → Place → Key → Prop where
  | here {s n : Nat} {π : Place} (hf : FirstRoot (Place.path π) s n)
      (hs : Sited w ((Place.path π).take n)) : Meets w ch s π ((Place.path π).take n)
  | next {s n : Nat} {π : Place} {R : Key} (hf : FirstRoot (Place.path π) s n)
      (hs : Sited w ((Place.path π).take n))
      (hr : ch ((Place.path π).take n) ≠ (Place.path π).take n →
        ∃ dd, IsRoot w ((Place.path π).take n) dd)
      (hb : ch ((Place.path π).take n) ≠ (Place.path π).take n →
        oP (Below ((Place.path π).take n) ((Place.path π).take n)) π)
      (h : Meets w ch (ch ((Place.path π).take n)).length (next ch ((Place.path π).take n) π) R) :
      Meets w ch s π R

/-! ## Walks -/

/-- What a walk over the keys `K` demands (`World::walk`, `app_children`, `row_children`,
`forced_insts`): at an instance that `AInstanceAt` reaches at `κ`, for a next part of a key of `K`,
the place of the application, or the list of the row with the places of its elements. -/
inductive WalkDem (w : World) (K : Key → Prop) : Place → Prop where
  | app {κ : Key} {i : Instance} {rs : List Place} {n : Nat} {l : Option Nat} {e : Expr}
      (hi : AInstanceAt w κ i rs) (hK : K (κ ++ [.application n]))
      (he : w.ctx.evidence.application i.definition n = some (l, e)) :
      WalkDem w K ⟨i.frameOf l, e⟩
  | list {κ : Key} {i : Instance} {rs : List Place} {l j : Nat} {D : Definition} {m : MemberDecl}
      (hi : AInstanceAt w κ i rs) (hK : K (κ ++ [.label l, .position j]))
      (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
      (hr : w.RowsRead i l m) : WalkDem w K ⟨i.frame l, m.expr⟩
  | elem {κ : Key} {i : Instance} {rs : List Place} {l j : Nat} {D : Definition} {m : MemberDecl}
      {e : Expr} {Ψ : Frame}
      (hi : AInstanceAt w κ i rs) (hK : K (κ ++ [.label l, .position j]))
      (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
      (hr : w.RowsRead i l m) (ht : ElemFrom w ⟨i.frame l, m.expr⟩ (.pending e Ψ)) :
      WalkDem w K ⟨Ψ, e⟩

/-- The keys a walk to the root `R` passes (`World::root_reached`, `wild` false). -/
def ToRoot (R : Key) (k : Key) : Prop := k <+: R

/-- The keys a walk for the key `f` of a unit passes (`World::unit_reads`, `wild` true): those that
match a prefix of it. -/
def ToUnit (f : Key) (k : Key) : Prop := ∃ q, q <+: f ∧ Key.Matches k q

/-- A unit that a `given` reads along a path: one that a value of the shape of its member names, that
the request supplies (`MayRead'.supplied`) or that a request may yet supply (`AStep.openReads`). -/
def UnitKey (w : World) (π : Place) (f : Key × Nat × Nat × Int) : Prop :=
  ∃ (Φ : Frame) (l : Nat) (fb : Option Expr) (D : Definition) (m : MemberDecl) (rv : ReqVal),
    π = ⟨Φ, .given l fb⟩ ∧ Φ.instance.argument l = none ∧
    w.ctx.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some m ∧
    Shape w.ctx Φ.instance.definition l m.ty rv ∧ rv.Names f ∧
    (w.ctx.req (Φ.keyOf l) = some rv ∨ w.Supplies Φ l)

/-! ## Demands -/

/-- What computing the record of a (canonical) place demands: the places its rules read, and the
walks along the keys of the units its `given` reads. -/
inductive Demands (w : World) : Place → Place → Prop where
  | read {π ρ : Place} (h : MayRead' w π ρ) : Demands w π ρ
  | unit {π ρ : Place} {f : Key × Nat × Nat × Int} (hf : UnitKey w π f)
      (hw : WalkDem w (ToUnit f.1) ρ) : Demands w π ρ

/-- One step of the demand from a place whose record is asked for: what its canonical place
demands, a walk to a root that canonicalizing it meets, or the canonical place of a global read
of its canonical place (`OpenRead`; `close` records it, `Machine::globals`: the places of a
`Globals` are the canonical places of the global reads, at the first roots of their classes). -/
def Step (w : World) (ch : Key → Key) (ρ σ : Place) : Prop :=
  (∃ π, Canon w ch 0 ρ π ∧ Demands w π σ) ∨ (∃ R, Meets w ch 0 ρ R ∧ WalkDem w (ToRoot R) σ) ∨
    (∃ π τ, Canon w ch 0 ρ π ∧ OpenRead w π τ ∧ Canon w ch 0 τ σ)

/-- The places whose records `query` (`close`, both closures: `Pending` follows a subset of the
reads that `Reaches` follows, and routes every read) and `ensure` ask for, from the entry `π₀`. -/
def DemRaw (w : World) (ch : Key → Key) (π₀ : Place) (σ : Place) : Prop :=
  Relation.ReflTransGen (Step w ch) π₀ σ

/-- The canonical places whose records are computed: the canonical places of those asked for. -/
def DemCanon (w : World) (ch : Key → Key) (π₀ : Place) (π : Place) : Prop :=
  ∃ ρ, DemRaw w ch π₀ ρ ∧ Canon w ch 0 ρ π

/-! ## Must -/

/-- The places whose sets the rules of `Must` need at a place (`Musts::form_set`, `compute`):
the argument of a bound `given`, the member of a name, the thunk of a binder not at the position
`0`, every operand of `and` and `or`, the default, every condition and every way of a `choose`,
the strict parts, the operand of a projection and the member in every instance it may be. -/
inductive MustNeeds (w : World) : Place → Place → Prop where
  | bound {Φ Φ' : Frame} {l : Nat} {fb : Option Expr} {e : Expr}
      (hb : Φ.instance.argument l = some (.pending e Φ')) :
      MustNeeds w ⟨Φ, .given l fb⟩ ⟨Φ', e⟩
  | name {Φ : Frame} {l : Nat} {D : Definition} {m : MemberDecl}
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m) :
      MustNeeds w ⟨Φ, .name l⟩ ⟨Φ.instance.frame l, m.expr⟩
  | binder {Φ Φ' : Frame} {i : Nat} {e : Expr} (ht : Φ.binders[i]? = some (.pending e Φ'))
      (hj : Φ.positions[i]? ≠ some 0) : MustNeeds w ⟨Φ, .binder i⟩ ⟨Φ', e⟩
  | and {Φ : Frame} {es : List Expr} {p : Expr} (hp : p ∈ es) : MustNeeds w ⟨Φ, .and es⟩ ⟨Φ, p⟩
  | or {Φ : Frame} {es : List Expr} {p : Expr} (hp : p ∈ es) : MustNeeds w ⟨Φ, .or es⟩ ⟨Φ, p⟩
  | choose {Φ : Frame} {d : Expr} {bs : List (Expr × Expr)} {ty : Ty} {p : Expr}
      (hp : p = d ∨ ∃ b ∈ bs, p = b.1 ∨ p = b.2) : MustNeeds w ⟨Φ, .choose d bs ty⟩ ⟨Φ, p⟩
  | strict {Φ : Frame} {e p : Expr} (hp : p ∈ e.strictParts) : MustNeeds w ⟨Φ, e⟩ ⟨Φ, p⟩
  | operand {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} :
      MustNeeds w ⟨Φ, .project e l ds ty⟩ ⟨Φ, e⟩
  | member {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} (hj : MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m) :
      MustNeeds w ⟨Φ, .project e l ds ty⟩ ⟨j.frame l, m.expr⟩

/-- One step of `must`: what the canonical place of a place needs. -/
def MustStep (w : World) (ch : Key → Key) (ρ σ : Place) : Prop :=
  ∃ π, Canon w ch 0 ρ π ∧ MustNeeds w π σ

/-- The places whose records `must` asks for, from the entry `π₀`: the places its rules need, and
what the record of each demands (`canonical_of`, `world.record`). -/
def MustDem (w : World) (ch : Key → Key) (π₀ : Place) (σ : Place) : Prop :=
  ∃ ρ, Relation.ReflTransGen (MustStep w ch) π₀ ρ ∧ DemRaw w ch ρ σ

/-! ## The roots met -/

/-- A root that canonicalizing a place that `query` asks for from `π₀` meets. -/
def MetBy (w : World) (ch : Key → Key) (π₀ : Place) (R : Key) : Prop :=
  ∃ σ, DemRaw w ch π₀ σ ∧ Meets w ch 0 σ R

/-- A root that canonicalizing a place that `must` asks for from `π₀` meets. -/
def MetByMust (w : World) (ch : Key → Key) (π₀ : Place) (R : Key) : Prop :=
  ∃ σ, MustDem w ch π₀ σ ∧ Meets w ch 0 σ R

end Demand

end Lemma.Ir
