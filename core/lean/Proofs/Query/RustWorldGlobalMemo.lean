module
public import Proofs.QueryDemandRunLoop
public import Proofs.QueryRecordRename
public import Proofs.Query.RustPlaceTable
public import Proofs.Heap.Mono

/-! Part C9d of goal 5: the global reads of a member in the world of the model (`GlobalRead`),
what a `Globals` of the Rust stands for (`GlobalsHold`), and the memo of the global reads of a
world (`globals`, `global_sets`) as an invariant of the world (`GlobalsMemo`, the field `globals` of
`WorldRep`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable

/-! ## The global reads of a member in the world -/

/-- **The global reads of the member `l` of the definition `d`**: what reading a unit that a value
of the shape of the member names may read (`UnitReads`). These are the places of `OpenRead` of
every `given` of the member that a request may yet supply (`openRead_iff_global`); they do not
depend on its frame. -/
def GlobalRead (w : World) (d l : Nat) (ρ : Place) : Prop :=
  ∃ (D : Definition) (m : MemberDecl) (rv : ReqVal) (f : Key × Nat × Nat × Int) (rs : List Place),
    w.ctx.prog.definitions[d]? = some D ∧ D.member l = some m ∧ Shape w.ctx d l m.ty rv ∧
    rv.Names f ∧ UnitReads w f rs ∧ ρ ∈ rs

/-- A unit that a value of the shape of the member `l` of the definition `d` names. -/
def NamedUnit (w : World) (d l : Nat) (f : Key × Nat × Nat × Int) : Prop :=
  ∃ (D : Definition) (m : MemberDecl) (rv : ReqVal), w.ctx.prog.definitions[d]? = some D ∧
    D.member l = some m ∧ Shape w.ctx d l m.ty rv ∧ rv.Names f

/-- A root that the global walk of the member `l` of `d` meets under the table `T`
(`canonical_child`): a root of a sited key that `AInstanceAt` reaches on the way to a unit that a
value of the shape of the member names, whose shorter roots are the first of `T` with their keys. -/
def GlobalRootAt (w : World) (d l : Nat) (T : List Key) (R : Key) : Prop :=
  ∃ (f : Key × Nat × Nat × Int) (κ : Key) (i : Instance) (rs : List Place) (n : Nat),
    NamedUnit w d l f ∧ AInstanceAt w κ i rs ∧ Sited w κ ∧ RootAt κ n ∧ ToUnit f.1 κ ∧
    (∀ n', RootAt κ n' → n' < n →
      T.find? (fun y => decide (SameKey w (κ.take n') y)) = some (κ.take n')) ∧
    R = κ.take n

/-- The first of `T` with the key of `y` is the first of every table that extends `T`. -/
theorem find_of_prefix {w : World} {T T' : List Key} (hT : T <+: T') {y x : Key}
    (h : T.find? (fun z => decide (SameKey w y z)) = some x) :
    T'.find? (fun z => decide (SameKey w y z)) = some x := by
  obtain ⟨V, rfl⟩ := hT
  exact find_append h

/-- **A root the global walk meets under `T` is one it meets under every table that extends `T`.** -/
theorem globalRootAt_mono {w : World} {d l : Nat} {T T' : List Key} (hT : T <+: T') {R : Key}
    (h : GlobalRootAt w d l T R) : GlobalRootAt w d l T' R := by
  obtain ⟨f, κ, i, rs, n, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨V, rfl⟩ := hT
  exact ⟨f, κ, i, rs, n, h1, h2, h3, h4, h5, fun n' hr hlt => find_append (h6 n' hr hlt), h7⟩

/-! ## What a `Globals` of the Rust stands for -/

/-- The innermost root of a key has the length `n` (`canon.rs` `innermost_root`): the longest
root on it, or `0` when it has none. -/
def Innermost (k : Key) (n : Nat) : Prop :=
  (n = 0 ∧ ∀ n', ¬ RootAt k n') ∨ (RootAt k n ∧ ∀ n', RootAt k n' → n' ≤ n)

/-- **The innermost root of a key is unique.** -/
theorem innermost_unique {k : Key} {n n' : Nat} (h : Innermost k n) (h' : Innermost k n') :
    n = n' := by
  rcases h with ⟨rfl, h0⟩ | ⟨hr, hm⟩ <;> rcases h' with ⟨rfl, h0'⟩ | ⟨hr', hm'⟩
  · rfl
  · exact (h0 _ hr').elim
  · exact (h0' _ hr).elim
  · exact le_antisymm (hm' _ hr) (hm _ hr')

/-- The roots that the edges `E` of a `Globals` spell for a first root (`Globals`): the empty key
spells itself, and an edge `(F, rel, T)` spells for `T` every root spelled for `F` followed by
`rel`. -/
inductive Spells (E : List (Key × Key × Key)) : Key → Key → Prop where
  | nil : Spells E [] []
  | edge {F rel T C : Key} (h : Spells E F C) (he : (F, rel, T) ∈ E) : Spells E T (C ++ rel)

/-- **The places a `Globals` stands for**, its places the ids `P` of the table `ps` and its edges
`E`: a place of `P` with its innermost root (the empty key when it has none) swapped for every root
that `E` spells for it. -/
def GlobalsHold (ps : List Place) (P : List Nat) (E : List (Key × Key × Key)) (ρ : Place) :
    Prop :=
  ∃ x ∈ P, ∃ (π : Place) (n : Nat) (C : Key), ps[x]? = some π ∧ Innermost (Place.path π) n ∧
    Spells E ((Place.path π).take n) C ∧ ρ = rP (swapK ((Place.path π).take n) C) π

/-- A `Globals` of the heap: its places the ids `P`, its edges the keys `E`. -/
def GlobalsRep (heap : eval.heap.Heap) (G : eval.query.world.Globals) (P : List Nat)
    (E : List (Key × Key × Key)) : Prop :=
  IdSetRep G.places P ∧
    List.Forall₂ (fun (e : Usize × Usize × Usize) (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2)
      G.edges.val E

/-! ## The edges of a `Globals` -/

/-- What the edges of a walk are: an edge `(F, rel, F')` goes from the empty key or a root `F` to
the first root `F'` of the class of the root `F ++ rel`. -/
def EdgesOk (w : World) (E : List (Key × Key × Key)) : Prop :=
  ∀ F rel F', (F, rel, F') ∈ E → (F = [] ∨ ∃ dd, IsRoot w F dd) ∧ ∃ dd, OneClass w (F ++ rel) F' dd

/-- **The edges of a `Globals`** that the closure of the machine reads (C10a): of the walk
(`EdgesOk`), and none with an empty path. -/
def EdgesWf (w : World) (E : List (Key × Key × Key)) : Prop :=
  EdgesOk w E ∧ ∀ e ∈ E, e.2.1 ≠ []

/-- **The edges of a `Globals` go to first roots** under the roots met `T` (C10a's `EdgesFirst`,
the premise of `global_done`): the root `F'` each edge goes to is the first root of `T` with its
key (`canonical_child` takes `class_root` of the child's innermost root), and the path of an edge
has a root after its start only at its end (`rel = segs[pb..cb]` between the innermost roots of the
parent and the child). -/
def EdgesFirstMet (w : World) (T : List Key) (E : List (Key × Key × Key)) : Prop :=
  ∀ F rel F', (F, rel, F') ∈ E →
    T.find? (fun y => decide (SameKey w F' y)) = some F' ∧
    ∀ m, RootAt (F ++ rel) m → F.length < m → m = (F ++ rel).length

theorem edgesFirstMet_mono {w : World} {T T' : List Key} (hp : T <+: T')
    {E : List (Key × Key × Key)} (h : EdgesFirstMet w T E) : EdgesFirstMet w T' E := by
  intro F rel F' he
  obtain ⟨h1, h2⟩ := h F rel F' he
  obtain ⟨U, rfl⟩ := hp
  exact ⟨find_append h1, h2⟩

/-! ## The places of a `Globals` -/

/-- The roots of the key `K` are the first of the roots met `T` with their keys. -/
def RootsFirst (w : World) (T : List Key) (K : Key) : Prop :=
  ∀ n, RootAt K n → T.find? (fun y => decide (SameKey w (K.take n) y)) = some (K.take n)

theorem rootsFirst_prefix {w : World} {T T' : List Key} (hp : T <+: T') {K : Key}
    (h : RootsFirst w T K) : RootsFirst w T' K := by
  intro n hn
  obtain ⟨U, rfl⟩ := hp
  exact find_append (h n hn)

/-- **The places of a `Globals`** that the closure of the machine reads (C10a): every id of `P` is
a place of the table `ps` whose roots are the first of the roots met `T` with their keys (so it is
its own canonical place, `placesWf_canon`, and its innermost root is fixed, `placesWf_fixed`), and
the edges `E` spell its innermost root (the empty key when it has none). -/
def PlacesWf (w : World) (ps : List Place) (T : List Key) (P : List Nat)
    (E : List (Key × Key × Key)) : Prop :=
  ∀ x ∈ P, ∃ (π : Place) (n : Nat) (C : Key), ps[x]? = some π ∧ RootsFirst w T (Place.path π) ∧
    Innermost (Place.path π) n ∧ Spells E ((Place.path π).take n) C

theorem placesWf_mono {w : World} {ps ps' : List Place} {T T' : List Key} (hp : ps <+: ps')
    (hT : T <+: T') {P : List Nat} {E : List (Key × Key × Key)} (h : PlacesWf w ps T P E) :
    PlacesWf w ps' T' P E := by
  intro x hx
  obtain ⟨π, n, C, h1, h2, h3, h4⟩ := h x hx
  have h1' : ps'[x]? = some π := by
    obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h1
    rw [List.prefix_iff_getElem?.mp hp x hi, e]
  exact ⟨π, n, C, h1', rootsFirst_prefix hT h2, h3, h4⟩

/-! ## The memo of the global reads -/

/-- **The memo of the global reads of a world** (`World::global_reads_of`): the table `globals`
gives at the key `(d, l, 0)` of a member an index of `global_sets` whose `Globals`, over ids of
the table `ps`, stands for exactly the global reads of the member, with edges `EdgesWf` and places
`PlacesWf`, its edges going to first roots (`EdgesFirstMet`) under the roots met `T` and starting
at the empty key or at a root of `T` (the innermost root of the parent instance, a root met when
the entry was written, and `T` only grows). Its edges are distinct (`World::global_steps` pushes an
edge only when `made.insert` adds it, world.rs 1630) and each goes to a root a global walk meets
(`GlobalRootAt` of `F ++ rel`, the innermost root of the child that `canonical_child` hands to
`class_root`, rw-run-6: what counts the edges against the roots reached). One `Globals` per entry, and every entry at a member of the
program (what bounds the memo: `globals_room`). -/
def GlobalsMemo (heap : eval.heap.Heap) (W : eval.query.world.World) (w : World)
    (ps : List Place) (T : List Key) : Prop :=
  WfKeyTable W.globals ∧ W.global_sets.val.length = W.globals.entries.val.length ∧
  (∀ e ∈ W.globals.entries.val, e.key.2.2.val = 0 ∧ ∃ (D : Definition) (m : MemberDecl),
    w.ctx.prog.definitions[e.key.1.val]? = some D ∧ D.member e.key.2.1.val = some m) ∧
  ∀ d l c k, keyGet W.globals d l c = some k → c = 0 ∧
    ∃ G P E, W.global_sets.val[k]? = some G ∧ GlobalsRep heap G P E ∧ (∀ x ∈ P, x < ps.length) ∧
      EdgesWf w E ∧ PlacesWf w ps T P E ∧ EdgesFirstMet w T E ∧ (∀ e ∈ E, e.1 = [] ∨ e.1 ∈ T) ∧
      E.Nodup ∧ (∀ e ∈ E, ∃ d' l', GlobalRootAt w d' l' T (e.1 ++ e.2.1)) ∧
      ∀ ρ, GlobalRead w d l ρ ↔ GlobalsHold ps P E ρ

theorem globalsRep_mono {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap')
    {G : eval.query.world.Globals} {P : List Nat} {E : List (Key × Key × Key)}
    (h : GlobalsRep heap G P E) : GlobalsRep heap' G P E :=
  ⟨h.1, h.2.imp fun _ _ hx => ⟨pathRep_mono he hx.1, pathRep_mono he hx.2.1,
    pathRep_mono he hx.2.2⟩⟩

/-- `GlobalsHold` over ids below the length of `ps` is kept when `ps` grows. -/
theorem globalsHold_prefix {ps ps' : List Place} (hp : ps <+: ps') {P : List Nat}
    (hP : ∀ x ∈ P, x < ps.length) (E : List (Key × Key × Key)) (ρ : Place) :
    GlobalsHold ps P E ρ ↔ GlobalsHold ps' P E ρ := by
  have hget : ∀ x ∈ P, ps'[x]? = ps[x]? := fun x hx => by
    obtain ⟨t, rfl⟩ := hp
    exact List.getElem?_append_left (hP x hx)
  constructor
  · rintro ⟨x, hx, π, n, C, h1, h2, h3, h4⟩
    exact ⟨x, hx, π, n, C, by rw [hget x hx]; exact h1, h2, h3, h4⟩
  · rintro ⟨x, hx, π, n, C, h1, h2, h3, h4⟩
    exact ⟨x, hx, π, n, C, by rw [← hget x hx]; exact h1, h2, h3, h4⟩

/-- **The memo is kept when the heap, the table and the roots met grow.** -/
theorem globalsMemo_mono {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap')
    {ps ps' : List Place} (hp : ps <+: ps') {T T' : List Key} (hT : T <+: T')
    {W : eval.query.world.World} {w : World}
    (h : GlobalsMemo heap W w ps T) : GlobalsMemo heap' W w ps' T' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun d l c k hk => ?_⟩
  obtain ⟨hc, G, P, E, h1, h2, h3, h5, h6, h7, h8, h9, h10, h4⟩ := h.2.2.2 d l c k hk
  refine ⟨hc, G, P, E, h1, globalsRep_mono he h2, fun x hx => ?_, h5, placesWf_mono hp hT h6,
    edgesFirstMet_mono hT h7, fun e he' => (h8 e he').imp_right fun hm => hT.subset hm,
    h9, fun e he' => (h10 e he').imp fun _ => Exists.imp fun _ => globalRootAt_mono hT,
    fun ρ => ?_⟩
  · exact Nat.lt_of_lt_of_le (h3 x hx) hp.length_le
  · rw [h4 ρ]; exact globalsHold_prefix hp h3 E ρ

/-- The memo of a world whose tables of global reads are empty. -/
theorem globalsMemo_nil {heap : eval.heap.Heap} {W : eval.query.world.World} {w : World}
    {ps : List Place} {T : List Key} (hw : WfKeyTable W.globals) (he : W.globals.entries.val = [])
    (hs : W.global_sets.val = []) :
    GlobalsMemo heap W w ps T := by
  refine ⟨hw, by rw [hs, he]; rfl, by simp [he], fun d l c k hk => ?_⟩
  simp [keyGet, he] at hk

end Lemma.Link.QueryWorld
