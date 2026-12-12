module
public import Proofs.Query.RustWorldGlobalChild
public import Proofs.Query.RustWorldGlobalMerge
public import Proofs.Query.RustWorldGlobalSizes
public import Proofs.Machine.Has

/-! Part C9d of goal 5: `World::global_steps`, the steps of a global walk from the instance `k` at
the path `Kp` to its children: each child made canonical (`canonical_child`), added once to the
instances of the walk (`index`), its edge of `Globals` added once (`made`), and the canonical ids of
the places the step reads (`canonical_ids`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## The tables of a global walk -/

/-- The index of the instances of a global walk: the instance cell `i` at `k` of `insts` has the
value `k` at the key `(i, 0, 0)`, and every value of the index is such a position. -/
def InstIndex (insts : List Usize) (index : eval.table.KeyTable) : Prop :=
  WfKeyTable index ∧ index.entries.val.length = insts.length ∧
    (∀ k i, insts[k]? = some i → keyGet index i.val 0 0 = some k) ∧
    ∀ a b c v, keyGet index a b c = some v → b = 0 ∧ c = 0 ∧ ∃ i, insts[v]? = some i ∧ i.val = a

theorem childOut_ext {nodes : List ir.program.Node} {w : World} {T : List Key} {Kp : Key}
    {I : Instance} {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap')
    {x : Usize × Option (Usize × Usize × Usize)} (h : ChildOut nodes w T Kp I heap x) :
    ChildOut nodes w T Kp I heap' x := by
  obtain ⟨pb, cb, h1, h2, h3, h4⟩ := h
  refine ⟨pb, cb, h1, h2, fun h => ?_, fun h => ?_⟩
  · obtain ⟨e, hi⟩ := h3 h
    exact ⟨e, gv_instanceRep_ext he hi⟩
  · obtain ⟨hT, hi, a, b, c, hx, ha, hb, hc⟩ := h4 h
    exact ⟨hT, gv_instanceRep_ext he hi, a, b, c, hx, gv_pathRep_ext he ha, gv_pathRep_ext he hb,
      gv_pathRep_ext he hc⟩

theorem childOut_val {nodes : List ir.program.Node} {w : World} {T : List Key} {Kp : Key}
    {I : Instance} {heap : eval.heap.Heap} {ci ci' : Usize} (hv : ci'.val = ci.val)
    {e : Option (Usize × Usize × Usize)} (h : ChildOut nodes w T Kp I heap (ci, e)) :
    ChildOut nodes w T Kp I heap (ci', e) := by
  have : ci' = ci := UScalar.eq_of_val_eq hv
  subst this
  exact h

/-- A step `st` of the walk from the instance `k` at `Kp` to the child `ch`: the canonical child
(`ChildOut`, at roots met `T0` that the roots met `T` extend) is the instance at `st.2.1`, its edge
is one of `edges`, and `st.2.2` holds the canonical ids of the ids `xs` that `ch` reads (canonical
in the world `W` where the walk starts). -/
def StepOut (nodes : List ir.program.Node) (w : World) (T : List Key) (Kp : Key)
    (heap : eval.heap.Heap) (W : eval.query.world.World) (insts : List Usize)
    (edges : List (Usize × Usize × Usize)) (k : Usize) (ch : eval.query.world.Reached)
    (st : Usize × Usize × eval.query.table.IdSet) : Prop :=
  st.1 = k ∧ ∃ I xs, InstanceRep nodes heap ch.«instance».val I ∧ IdSetRep ch.reads xs ∧
    (∃ T0 ci e, T0 <+: T ∧ ChildOut nodes w T0 Kp I heap (ci, e) ∧ insts[st.2.1.val]? = some ci ∧
      ∀ x, e = some x → x ∈ edges) ∧
    ∃ ys, IdSetRep st.2.2 ys ∧ ∀ y, y ∈ ys ↔ CanonIds W xs y

theorem stepOut_mono {nodes : List ir.program.Node} {w : World} {T T' : List Key} {Kp : Key}
    {heap heap' : eval.heap.Heap} {W : eval.query.world.World} {insts insts' : List Usize}
    {edges edges' : List (Usize × Usize × Usize)} {k : Usize} {ch : eval.query.world.Reached}
    {st : Usize × Usize × eval.query.table.IdSet} (he : HeapExtends heap heap') (hT : T <+: T')
    (hi : insts <+: insts') (hE : edges <+: edges')
    (h : StepOut nodes w T Kp heap W insts edges k ch st) :
    StepOut nodes w T' Kp heap' W insts' edges' k ch st := by
  obtain ⟨h1, I, xs, hI, hxs, ⟨T0, ci, e, hT0, hco, hci, hed⟩, hys⟩ := h
  exact ⟨h1, I, xs, gv_instanceRep_ext he hI, hxs,
    ⟨T0, ci, e, hT0.trans hT, childOut_ext he hco, getElem?_of_prefix hi hci,
      fun x hx => hE.subset (hed x hx)⟩, hys⟩

/-- An edge of a `Globals` in the heap whose keys are what `EdgesOk` asks: the first key empty or
a root, and the root that the first two spell of the class of the third; its path is not empty.
Under the roots met `T` the third is the first root of `T` with its key, and the path has a root
after the first key only at its end (`EdgesFirstMet`). -/
def EdgeKeyOk (w : World) (T : List Key) (heap : eval.heap.Heap) (e : Usize × Usize × Usize) :
    Prop :=
  ∃ F rel F', PathRep heap e.1.val F ∧ PathRep heap e.2.1.val rel ∧ PathRep heap e.2.2.val F' ∧
    (F = [] ∨ ∃ dd, IsRoot w F dd) ∧ (∃ dd, OneClass w (F ++ rel) F' dd) ∧ rel ≠ [] ∧
    T.find? (fun y => decide (SameKey w F' y)) = some F' ∧
    (∀ m, RootAt (F ++ rel) m → F.length < m → m = (F ++ rel).length) ∧
    ∃ d l, GlobalRootAt w d l T (F ++ rel)

theorem edgeKeyOk_ext {w : World} {T T' : List Key} {heap heap' : eval.heap.Heap}
    (he : HeapExtends heap heap') (hT : T <+: T')
    {e : Usize × Usize × Usize} (h : EdgeKeyOk w T heap e) : EdgeKeyOk w T' heap' e := by
  obtain ⟨F, rel, F', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨U, rfl⟩ := hT
  exact ⟨F, rel, F', gv_pathRep_ext he h1, gv_pathRep_ext he h2, gv_pathRep_ext he h3, h4, h5, h6,
    find_append h7, h8, h9.imp fun _ => Exists.imp fun _ => globalRootAt_mono (List.prefix_append _ _)⟩

/-- **The edge of `canonical_child` has the keys `EdgesOk` asks**: the parent's innermost root (the
empty key or a root of the child's path), and from it the child's root, of the class of the first
root met of it, a root the global walk of the member `l` of `d` meets (`GlobalRootAt`: the child is
on the way to a unit the member names, and the roots of the parent are the first of `T`); its path
is not empty. -/
theorem childOut_edge {nodes : List ir.program.Node} {w : World} {A : Annotations} {L : Limits}
    (E : Demand.Env w A L) {T : List Key} (hGM : GoodMet w T) {Kp : Key} {I : Instance}
    {rs : List Place} (hai : AInstanceAt w I.path I rs) (hsI : Sited w I.path)
    (hstep : (∃ n, I.path = Kp ++ [.application n]) ∨ ∃ l j, I.path = Kp ++ [.label l, .position j])
    {d l : Nat} (hnamed : ∃ f, NamedUnit w d l f ∧ ToUnit f.1 I.path)
    (hfx : ∀ n, RootAt Kp n →
      T.find? (fun y => decide (SameKey w (Kp.take n) y)) = some (Kp.take n))
    {heap : eval.heap.Heap} {ci : Usize} {x : Usize × Usize × Usize}
    (hco : ChildOut nodes w T Kp I heap (ci, some x)) : EdgeKeyOk w T heap x := by
  obtain ⟨pb, cb, hp, hc, h1, h2⟩ := hco
  by_cases hle : cb ≤ pb
  · exact absurd (h1 hle).1 (by simp)
  have hlt : pb < cb := by omega
  obtain ⟨hIn, -, a, b, c, hx, ha, hb, hc'⟩ := h2 hlt
  simp only [Option.some.injEq] at hx
  subst hx
  obtain ⟨hrR, -, hsh⟩ := child_root hstep hp hc hlt
  obtain ⟨⟨dd, hIsR⟩, -, -⟩ := globalRoot_good E hai hsI hrR
  have hcl : cb ≤ I.path.length := by
    rcases hc with ⟨h0, -⟩ | ⟨hr, -⟩
    · omega
    · exact hr.le_length
  have hFr : I.path.take pb ++ (I.path.drop pb).take (cb - pb) = I.path.take cb := by
    rw [← List.take_add, Nat.add_sub_cancel' hlt.le]
  refine ⟨_, _, _, ha, hb, hc', ?_, ⟨dd, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rcases hp with ⟨rfl, -⟩ | ⟨hr, -⟩
    · left
      simp
    · right
      have hnK : pb ≤ Kp.length := hr.le_length
      have hrI : RootAt I.path pb := by
        rcases hstep with ⟨n, he⟩ | ⟨l, j, he⟩ <;> rw [he] <;> exact (rootAt_append hnK).mpr hr
      exact (globalRoot_good E hai hsI hrI).1
  · rw [← List.take_add, Nat.add_sub_cancel' hlt.le]
    exact (firstMet_choice E (goodMet_roots hGM)).rep _ dd hIsR
  · intro h
    have := congrArg List.length h
    simp only [List.length_take, List.length_drop, List.length_nil] at this
    omega
  · -- the edge goes to the first root of `T` with its key
    have hf := firstMet_met hIn
    have hk : SameKey w (I.path.take cb) (firstMet w T (I.path.take cb)) :=
      of_decide_eq_true (List.find?_some (p := fun y => decide (SameKey w (I.path.take cb) y)) hf)
    rw [← sameKey_pred hk]
    exact hf
  · -- the path of the edge has a root after its start only at its end
    rw [hFr]
    intro m hm hpm
    obtain ⟨hmI, hmc, -⟩ := rootAt_take hcl hm
    have hpl : (I.path.take pb).length = pb := by
      rw [List.length_take]; omega
    rw [hpl] at hpm
    rw [List.length_take, min_eq_left hcl]
    by_contra hne
    have hmlt : m < cb := by omega
    have := innermost_max hp (hsh m hmI hmlt).1
    omega
  · -- the child's root is one the global walk meets
    obtain ⟨f, hfn, hu⟩ := hnamed
    rw [hFr]
    exact ⟨d, l, f, I.path, I, rs, cb, hfn, hai, hsI, hrR, hu, fun n' hn' hlt' => by
      obtain ⟨hk, he⟩ := hsh n' hn' hlt'
      rw [he]
      exact hfx n' hk, rfl⟩

/-- **The edge `e` starts at the empty key or at a root of the table `T`** (its first key, the
innermost root of the parent, is a root met: `RootsFirst` of the parent). -/
def EdgeRoot (T : List Key) (heap : eval.heap.Heap) (e : Usize × Usize × Usize) : Prop :=
  ∃ F, PathRep heap e.1.val F ∧ (F = [] ∨ F ∈ T)

theorem edgeRoot_ext {T T' : List Key} {heap heap' : eval.heap.Heap} (he : HeapExtends heap heap')
    (hT : T <+: T') {e : Usize × Usize × Usize} (h : EdgeRoot T heap e) : EdgeRoot T' heap' e := by
  obtain ⟨F, hF, h'⟩ := h
  exact ⟨F, gv_pathRep_ext he hF, h'.imp_right fun hm => hT.subset hm⟩

/-- **The edge of a child starts at the innermost root of its parent**, the empty key or a root of
the table (`RootsFirst` of the parent). -/
theorem edgeRoot_of_childOut {nodes : List ir.program.Node} {w : World} {T0 T1 : List Key}
    {Kp : Key} {I : Instance}
    {heap : eval.heap.Heap} {ci a b c : Usize} (hT : T0 <+: T1)
    (hfx : ∀ n, RootAt Kp n →
      T0.find? (fun y => decide (SameKey w (Kp.take n) y)) = some (Kp.take n))
    (hstp : (∃ n, I.path = Kp ++ [.application n]) ∨ ∃ l' j, I.path = Kp ++ [.label l', .position j])
    (hout : ChildOut nodes w T1 Kp I heap (ci, some (a, b, c))) : EdgeRoot T1 heap (a, b, c) := by
  obtain ⟨pb, cb, hpb, -, h1, h2⟩ := hout
  by_cases hlt : pb < cb
  · obtain ⟨-, -, a', b', c', he, ha, -, -⟩ := h2 hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hle : pb ≤ Kp.length := by
      rcases hpb with ⟨rfl, -⟩ | ⟨hr, -⟩
      · exact Nat.zero_le _
      · exact hr.le_length
    have hk : I.path.take pb = Kp.take pb := by
      rcases hstp with ⟨n, e⟩ | ⟨l', j, e⟩ <;> rw [e, List.take_append_of_le_length hle]
    refine ⟨_, ha, ?_⟩
    rw [hk]
    rcases hpb with ⟨rfl, -⟩ | ⟨hr, -⟩
    · exact Or.inl (by simp)
    · exact Or.inr (hT.subset (List.mem_of_find?_eq_some (hfx pb hr)))
  · have := (h1 (by omega)).1
    simp at this

theorem forall₂_mem_right_roots {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {b : β} (hb : b ∈ l2) : ∃ a ∈ l1, R a b := by
  induction h with
  | nil => cases hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem forall₂_mem_left_roots {α β : Type} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    (h : List.Forall₂ R l1 l2) {a : α} (ha : a ∈ l1) : ∃ b ∈ l2, R a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- The keys of the edges of a `Globals` whose edges start at roots of the table. -/
theorem keys_of_edgeRoots {heap : eval.heap.Heap} {G : eval.query.world.Globals} {P : List Nat}
    {Es : List (Key × Key × Key)} {T : List Key} (hR : GlobalsRep heap G P Es)
    (h : ∀ e ∈ G.edges.val, EdgeRoot T heap e) : ∀ e ∈ Es, e.1 = [] ∨ e.1 ∈ T := by
  intro k hk
  obtain ⟨e, he, h1, -, -⟩ := forall₂_mem_right_roots hR.2 hk
  obtain ⟨F, hF, hFT⟩ := h e he
  rw [← Lists.pathFun hF _ h1]
  exact hFT

/-- The edges of a `Globals` whose keys start at roots of the table. -/
theorem edgeRoots_of_keys {heap : eval.heap.Heap} {G : eval.query.world.Globals} {P : List Nat}
    {Es : List (Key × Key × Key)} {T : List Key} (hR : GlobalsRep heap G P Es)
    (h : ∀ e ∈ Es, e.1 = [] ∨ e.1 ∈ T) : ∀ e ∈ G.edges.val, EdgeRoot T heap e := by
  intro e he
  obtain ⟨k, hk, h1, -, -⟩ := forall₂_mem_left_roots hR.2 he
  exact ⟨k.1, h1, h k hk⟩

/-- What `global_steps` asks of a child `ch` of the instance at `Kp`: an instance that
`AInstanceAt` reaches at a sited key one part below `Kp` on the way to a unit named by the member
`l` of `d`, reading ids `xs` that are decided in `canon` of the world `W`. -/
def ChildIn (nodes : List ir.program.Node) (w : World) (d l : Nat) (Kp : Key)
    (heap : eval.heap.Heap) (W : eval.query.world.World) (ch : eval.query.world.Reached) : Prop :=
  ∃ I rs xs, InstanceRep nodes heap ch.«instance».val I ∧ AInstanceAt w I.path I rs ∧
    Sited w I.path ∧
    ((∃ n, I.path = Kp ++ [.application n]) ∨ ∃ l' j, I.path = Kp ++ [.label l', .position j]) ∧
    (∃ f, NamedUnit w d l f ∧ ToUnit f.1 I.path) ∧ IdSetRep ch.reads xs ∧
    ∀ x ∈ xs, ∃ j : Usize, W.canon.val[x]? = some (some j)

/-- The canonical ids of ids decided in `W` are those in a world that keeps `W`. -/
theorem canonIds_keeps {W W' : eval.query.world.World} (hK : Keeps W W') {xs : List Nat}
    (hdec : ∀ x ∈ xs, ∃ j : Usize, W.canon.val[x]? = some (some j)) (y : Nat) :
    CanonIds W' xs y ↔ CanonIds W xs y := by
  constructor
  · rintro ⟨x, hx, j, hj, rfl⟩
    obtain ⟨j0, hj0⟩ := hdec x hx
    have h' := hK.2.1 x j0 hj0
    rw [hj] at h'
    cases h'
    exact ⟨x, hx, j, hj0, rfl⟩
  · rintro ⟨x, hx, j, hj, rfl⟩
    exact ⟨x, hx, j, hK.2.1 x j hj, rfl⟩

/-! ## The loop of `global_steps` -/

/-- The state of the loop of `global_steps`: the parts of a world, the heap, the walk, the global
reads, the place needed and the index of the child. -/
def gtup (W : eval.query.world.World) (heap : eval.heap.Heap) (gw : eval.query.world.GlobalWalk)
    (out : eval.query.world.Globals) (need : Option eval.outcome.Place) (c : Usize) :=
  (W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind, W.rows_limit,
    W.depth_limit, W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, W.wanted, W.runs,
    W.gives, W.classes, W.reached, W.renamer, W.depths, W.globals, W.global_sets, heap, gw, out,
    need, c)

/-- The end state of the loop of `global_steps`. -/
def gdone (W : eval.query.world.World) (heap : eval.heap.Heap) (gw : eval.query.world.GlobalWalk)
    (out : eval.query.world.Globals) (need : Option eval.outcome.Place) :=
  (W.ctx.program, W.ctx.annotations, W.ctx.tables, W.ctx.request, W.kind, W.rows_limit,
    W.depth_limit, W.table, W.canon, W.swaps, W.finished, W.waiting, W.asked, W.wanted, W.runs,
    W.gives, W.classes, W.reached, W.renamer, W.depths, W.globals, W.global_sets, heap, gw, out,
    need)

/-- The index of a state of the loop of `global_steps`. -/
def gIdx (s : ir.program.Program × ir.annotations.Annotations × eval.context.Tables ×
    eval.request.Request × eval.query.world.Kind × Usize × Usize × eval.query.table.PlaceTable ×
    alloc.vec.Vec (Option Usize) × alloc.vec.Vec (alloc.vec.Vec eval.query.canon.Swap) ×
    alloc.vec.Vec Bool × alloc.vec.Vec Bool × alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place) ×
    alloc.vec.Vec eval.outcome.Place × Usize × Usize × eval.table.KeyTable × eval.table.KeyTable ×
    eval.query.canon.Renamer × eval.query.table.DepthTable × eval.table.KeyTable ×
    alloc.vec.Vec eval.query.world.Globals × eval.heap.Heap × eval.query.world.GlobalWalk ×
    eval.query.world.Globals × Option eval.outcome.Place × Usize) : Nat :=
  s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val

/-- The invariant of `global_steps` after `c` children: the world of the model grows as
`canonical_child` lets it, the walk keeps its own places and the global reads their places, the
instances and edges are tables that only grow, every new edge has the keys `EdgesOk` asks, the new steps `news` are those of the first
children (`StepOut`), every new instance is the target of a new step, and `fin ps' news`. -/
def GInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (g : Nat → Nat)
    (G : List Key → Prop) (Kp : Key) (k : Usize) (children : List eval.query.world.Reached)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key)
    (gw : eval.query.world.GlobalWalk) (out : eval.query.world.Globals)
    (W' : eval.query.world.World) (heap' : eval.heap.Heap) (gw' : eval.query.world.GlobalWalk)
    (out' : eval.query.world.Globals) (c : Nat)
    (fin : List Place → List (Usize × Usize × eval.query.table.IdSet) → Prop) : Prop :=
  HeapExtends heap heap' ∧ WfHeap nodes heap' ∧ CellsSmall heap' ∧ W'.ctx = W.ctx ∧
    KeepsR W W' ∧ W'.reached.entries.val.length ≤ W.reached.entries.val.length + c ∧
    ∃ ps' T', ps <+: ps' ∧ T <+: T' ∧ T'.length ≤ T.length + c ∧ G T' ∧
      WorldRep nodes heap' W' w wid ps' T' ∧ load W' heap' ps' ≤ (childF g)^[c] (load W heap ps) ∧
      gw'.own = gw.own ∧ out'.places = out.places ∧
      InstIndex gw'.insts.val gw'.index ∧ Lemma.Machine.TableHolds gw'.made out'.edges.val ∧
      gw.insts.val <+: gw'.insts.val ∧ gw'.insts.val.length ≤ gw.insts.val.length + c ∧
      out.edges.val <+: out'.edges.val ∧ out'.edges.val.length ≤ out.edges.val.length + c ∧
      (∀ e ∈ out'.edges.val, e ∈ out.edges.val ∨ (EdgeKeyOk w T' heap' e ∧ EdgeRoot T' heap' e)) ∧
      ∃ news, gw'.steps.val = gw.steps.val ++ news ∧ news.length ≤ c ∧
        (∀ (j : Nat) st, news[j]? = some st → ∃ ch, children[j]? = some ch ∧
          StepOut nodes w T' Kp heap' W gw'.insts.val out'.edges.val k ch st) ∧
        (∀ (j : Nat) ci, gw'.insts.val[j]? = some ci → gw.insts.val.length ≤ j →
          ∃ st ∈ news, st.2.1.val = j) ∧
        fin ps' news

theorem gInv_le {nodes : List ir.program.Node} {w : World} {wid : Bool} {g : Nat → Nat}
    (hg : Grows g) {G : List Key → Prop} {Kp : Key} {k : Usize}
    {children : List eval.query.world.Reached} {W : eval.query.world.World}
    {heap : eval.heap.Heap} {ps : List Place} {T : List Key} {gw : eval.query.world.GlobalWalk}
    {out : eval.query.world.Globals} {W' : eval.query.world.World} {heap' : eval.heap.Heap}
    {gw' : eval.query.world.GlobalWalk} {out' : eval.query.world.Globals} {c c' : Nat}
    {fin : List Place → List (Usize × Usize × eval.query.table.IdSet) → Prop} (hc : c ≤ c')
    (h : GInv nodes w wid g G Kp k children W heap ps T gw out W' heap' gw' out' c fin) :
    GInv nodes w wid g G Kp k children W heap ps T gw out W' heap' gw' out' c' fin := by
  have hGr : Grows (childF g) := grows_iterate (grows_stepF hg) 7
  obtain ⟨h1, h2, h3, h4, h5, h6, ps', T', h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h20e, news, h21, h22, h23, h24, h25⟩ := h
  exact ⟨h1, h2, h3, h4, h5, by omega, ps', T', h7, h8, by omega, h10, h11,
    h12.trans (iterate_le_iterate hGr hc _), h13, h14, h15, h16, h17, by omega, h19, by omega,
    h20e, news, h21, by omega, h23, h24, h25⟩

/-- The edge of a step of `global_steps`: added to `made` and to the edges of the global reads
when it is new. -/
theorem steps_edge_spec (W : eval.query.world.World) (heap : eval.heap.Heap)
    (gw : eval.query.world.GlobalWalk) (out : eval.query.world.Globals)
    (edge : Option (Usize × Usize × Usize))
    (hm : Lemma.Machine.TableHolds gw.made out.edges.val)
    (hroom : out.edges.val.length + 2 ≤ Usize.max) :
    (match edge with
      | none => ok (W, heap, gw, out)
      | some e => do
        let (b1, kt3) ← eval.table.KeyTable.insert gw.made e 0#usize
        let g ← if b1 then do
            let v7 ← alloc.vec.Vec.push out.edges e
            ok { out with edges := v7 }
          else ok out
        ok (W, heap, { gw with made := kt3 }, g) :
      Result (eval.query.world.World × eval.heap.Heap × eval.query.world.GlobalWalk ×
        eval.query.world.Globals)) ⦃ r =>
      r.1 = W ∧ r.2.1 = heap ∧ r.2.2.1.insts = gw.insts ∧ r.2.2.1.index = gw.index ∧
        r.2.2.1.own = gw.own ∧ r.2.2.1.steps = gw.steps ∧ r.2.2.2.places = out.places ∧
        Lemma.Machine.TableHolds r.2.2.1.made r.2.2.2.edges.val ∧
        out.edges.val <+: r.2.2.2.edges.val ∧
        r.2.2.2.edges.val.length ≤ out.edges.val.length + 1 ∧
        (∀ x, edge = some x → x ∈ r.2.2.2.edges.val) ∧
        ∀ y ∈ r.2.2.2.edges.val, y ∈ out.edges.val ∨ edge = some y ⦄ := by
  cases edge with
  | none =>
    rw [spec_ok]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hm, List.prefix_refl _, Nat.le_succ _,
      fun x hx => (by cases hx), fun y hy => Or.inl hy⟩
  | some e =>
    simp only
    step with Lemma.Machine.tableHolds_insert gw.made out.edges.val e hm (fun _ => by omega) as
      ⟨b1, kt3, hins⟩
    rcases hins with ⟨rfl, hnot, hth, -⟩ | ⟨rfl, hin, rfl⟩
    · simp only [↓reduceIte]
      obtain ⟨v7, hv7, hv7v⟩ := vpush_ok out.edges e (by omega)
      rw [hv7, bind_ok, bind_ok, spec_ok]
      refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by rw [hv7v]; exact hth,
        by rw [hv7v]; exact List.prefix_append _ _, by rw [hv7v]; simp, fun x hx => ?_,
        fun y hy => ?_⟩
      · cases hx
        rw [hv7v]
        simp
      · rw [hv7v] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact Or.inl hy
        · exact Or.inr (by simp at hy; rw [hy])
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, spec_ok]
      exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, hm, List.prefix_refl _,
        Nat.le_succ _, fun x hx => (by cases hx; exact hin), fun y hy => Or.inl hy⟩

/-- The instance of a step of `global_steps` in the index of the walk: its position, added at the
end when it is new. -/
theorem steps_index_spec (gw : eval.query.world.GlobalWalk) (ci : Usize) (o : Option Usize)
    (hix : InstIndex gw.insts.val gw.index) (ho : o.map (·.val) = keyGet gw.index ci.val 0 0)
    (hroom : gw.insts.val.length + 2 ≤ Usize.max) :
    (match (generalizing := false) o with
      | none => do
        let (_, kt4) ← eval.table.KeyTable.insert gw.index (ci, 0#usize, 0#usize)
          (alloc.vec.Vec.len gw.insts)
        let v8 ← alloc.vec.Vec.push gw.insts ci
        ok (v8, kt4, alloc.vec.Vec.len gw.insts)
      | some x1 => ok (gw.insts, gw.index, x1) :
      Result (alloc.vec.Vec Usize × eval.table.KeyTable × Usize)) ⦃ r =>
      InstIndex r.1.val r.2.1 ∧ gw.insts.val <+: r.1.val ∧
        r.1.val.length ≤ gw.insts.val.length + 1 ∧ r.1.val[r.2.2.val]? = some ci ∧
        ∀ (j : Nat) c', r.1.val[j]? = some c' → gw.insts.val.length ≤ j → j = r.2.2.val ⦄ := by
  cases o with
  | some x =>
    rw [spec_ok]
    have hk : keyGet gw.index ci.val 0 0 = some x.val := by simpa using ho.symm
    obtain ⟨-, -, i, hi, hiv⟩ := hix.2.2.2 _ _ _ _ hk
    have : i = ci := UScalar.eq_of_val_eq hiv
    subst this
    refine ⟨hix, List.prefix_refl _, Nat.le_succ _, hi, fun j c' hj hle => ?_⟩
    dsimp only at hj
    exact absurd (List.getElem?_eq_some_iff.mp hj).1 (by omega)
  | none =>
    have hn : keyGet gw.index ci.val 0 0 = none := by simpa using ho.symm
    simp only
    step with insert_spec gw.index (ci, 0#usize, 0#usize) (alloc.vec.Vec.len gw.insts)
      hix.1 (fun _ => by rw [hix.2.1]; omega) as ⟨added, idx1, hins, hw1⟩
    obtain ⟨v8, hv8, hv8v⟩ := vpush_ok gw.insts ci (by omega)
    rw [hv8, bind_ok, spec_ok]
    have hent : ∀ e ∈ gw.index.entries.val, e.key ≠ (ci, 0#usize, 0#usize) :=
      keyGet_none_entries (key := (ci, 0#usize, 0#usize)) (by simpa using hn)
    have hlen1 : idx1.entries.val.length = gw.insts.val.length + 1 := by
      rcases hins with ⟨-, -, he⟩ | ⟨-, ⟨e, he, hek⟩, -⟩
      · rw [he, List.length_append, hix.2.1]; rfl
      · exact absurd hek (hent e he)
    have hkg := keyGet_inserted hins
    refine ⟨⟨hw1, by rw [hv8v, hlen1]; simp, fun k i hk => ?_, fun a b c v hv => ?_⟩,
      by rw [hv8v]; exact List.prefix_append _ _, by rw [hv8v]; simp, by rw [hv8v]; simp,
      fun j c' hj hle => ?_⟩
    · simp only at hkg
      rw [hkg]
      rw [hv8v] at hk
      by_cases hkl : k < gw.insts.val.length
      · rw [List.getElem?_append_left hkl] at hk
        rw [hix.2.2.1 k i hk]
        rfl
      · have hk' : k = gw.insts.val.length := by
          have := (List.getElem?_eq_some_iff.mp hk).1
          simp at this; omega
        subst hk'
        rw [List.getElem?_append_right (le_refl _)] at hk
        simp at hk
        subst hk
        rw [hn]
        simp [alloc.vec.Vec.len]
    · simp only at hkg
      rw [hkg] at hv
      cases hv0 : keyGet gw.index a b c with
      | some v0 =>
        rw [hv0] at hv
        simp only [Option.some_or, Option.some.injEq] at hv
        subst hv
        obtain ⟨e1, e2, i, hi, hia⟩ := hix.2.2.2 a b c v0 hv0
        refine ⟨e1, e2, i, ?_, hia⟩
        rw [hv8v]
        exact List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1 ▸ hi
      | none =>
        rw [hv0] at hv
        simp only [Option.none_or] at hv
        split at hv
        · rename_i hc
          obtain ⟨c1, c2, c3⟩ := hc
          simp only [Option.some.injEq] at hv
          subst hv
          refine ⟨by simpa using c2.symm, by simpa using c3.symm, ci, ?_, by simpa using c1⟩
          rw [hv8v]
          simp [alloc.vec.Vec.len]
        · cases hv
    · rw [hv8v] at hj
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp at this
      simp [alloc.vec.Vec.len]
      omega

/-- **The loop of `global_steps`**: `GInv` after every child, until a child needs a place. -/
theorem global_steps_loop_spec {nodes : List ir.program.Node} (hn : WfExprs nodes) {w : World}
    {A : Annotations} {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat}
    (hg : Grows g) (hK : KidsSpec nodes g) {G : List Key → Prop}
    {d l : Nat}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hwalk : WalkSpec nodes W.ctx w wid g) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hsite : SiteSpec nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WorldRep nodes heap W w wid ps T) (hG : G T)
    (hGM : ∀ T', G T' → GoodMet w T')
    (hGc : ∀ T' R, G T' → GlobalRootAt w d l T' R → G (ins w T' R))
    (hReach : wid = true → WorldCheck w A (Reach w))
    {k path : Usize} {Kp : Key} (hp : PathRep heap path.val Kp)
    (children : Slice eval.query.world.Reached)
    (hch : ∀ (c : Nat) ch, children.val[c]? = some ch → ChildIn nodes w d l Kp heap W ch)
    (hfxP : ∀ n, RootAt Kp n →
      T.find? (fun y => decide (SameKey w (Kp.take n) y)) = some (Kp.take n))
    (gw : eval.query.world.GlobalWalk) (out : eval.query.world.Globals)
    (hix : InstIndex gw.insts.val gw.index) (hmade : Lemma.Machine.TableHolds gw.made out.edges.val)
    (hroom : (childF g)^[children.val.length] (load W heap ps) + 2 ≤ Usize.max)
    (hroomR : W.reached.entries.val.length + children.val.length + 2 ≤ Usize.max)
    (hroomT : T.length + children.val.length + 2 ≤ Usize.max)
    (hroomI : gw.insts.val.length + children.val.length + 2 ≤ Usize.max)
    (hroomS : gw.steps.val.length + children.val.length + 2 ≤ Usize.max)
    (hroomE : out.edges.val.length + children.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.global_steps_loop W.ctx.program W.ctx.annotations W.ctx.tables
      W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished
      W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths W.globals
      W.global_sets heap k path children gw out none 0#usize ⦃ s =>
      ∃ W' heap' gw' out' need, s = gdone W' heap' gw' out' need ∧
        GInv nodes w wid g G Kp k children.val W heap ps T gw out W' heap' gw' out'
          children.val.length (fun ps' news => match need with
            | none => news.length = children.val.length
            | some q => ∃ σ, PlaceRep nodes heap' q σ ∧ GlobalDem w d l σ ∧ Unfin W' ps' σ) ⦄ := by
  have hGr : Grows (childF g) := grows_iterate (grows_stepF hg) 7
  unfold eval.query.world.World.global_steps_loop
  apply loop.spec_decr_nat (measure := fun s => children.val.length + 1 - gIdx s)
    (inv := fun s => ∃ W' heap' gw' out' need c, s = gtup W' heap' gw' out' need c ∧
      c.val ≤ children.val.length ∧
      GInv nodes w wid g G Kp k children.val W heap ps T gw out W' heap' gw' out' c.val
        (fun ps' news => match need with
          | none => news.length = c.val
          | some q => ∃ σ, PlaceRep nodes heap' q σ ∧ GlobalDem w d l σ ∧ Unfin W' ps' σ))
  · rintro s ⟨W', heap', gw', out', need, c, rfl, hcl, hinv⟩
    dsimp only [gtup]
    unfold eval.query.world.World.global_steps_loop.body
    cases need with
    | some q =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, spec_ok]
      exact ⟨W', heap', gw', out', some q, rfl, gInv_le hg hcl hinv⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      by_cases hlt : c < Slice.len children
      · simp only [hlt, ↓reduceIte]
        have hlt' : c.val < children.val.length := by simpa using hlt
        obtain ⟨he0, hw0, hcs0, hctx0, hK0, hR0, ps0, T0, hps0, hT0, hTl0, hG0, hrep0, hl0, hown0,
          hpl0, hix0, hmd0, hip0, hil0, hep0, hel0, hek0, news, hst0, hnl, hnews, hnew, hfin⟩ := hinv
        simp only at hfin
        step with Slice.index_usize_spec children c (by simpa using hlt') as ⟨ch, hch'⟩
        have hchx : children.val[c.val]? = some ch := by
          rw [List.getElem?_eq_getElem hlt']; simp [hch']
        obtain ⟨I, rs, xs, hI, hai, hsI, hstp, hnamed, hxs, hdec⟩ := hch c.val ch hchx
        have hlc : (childF g) (load W' heap' ps0) ≤ (childF g)^[children.val.length] (load W heap ps) :=
          calc (childF g) (load W' heap' ps0) ≤ (childF g) ((childF g)^[c.val] (load W heap ps)) :=
                hGr.1 hl0
            _ = (childF g)^[c.val + 1] (load W heap ps) := (Function.iterate_succ_apply' _ _ _).symm
            _ ≤ (childF g)^[children.val.length] (load W heap ps) :=
                iterate_le_iterate hGr (by omega) _
        have hfx0 : ∀ n, RootAt Kp n →
            T0.find? (fun y => decide (SameKey w (Kp.take n) y)) = some (Kp.take n) := by
          intro n hn
          obtain ⟨U, rfl⟩ := hT0
          exact find_append (hfxP n hn)
        step with canonical_child_spec (W := W') hn E hg hK (hctx0 ▸ hwalk)
          (hctx0 ▸ gv_requestRep_ext he0 hreq) (hctx0 ▸ hsite) hw0 hcs0 hrep0 hG0 hGc hReach
          (gv_pathRep_ext he0 hp) (gv_instanceRep_ext he0 hI) hai hsI hstp hfx0 hnamed
          (by omega) (by omega) (by omega) as ⟨r, W1, heap1, he1, hw1, hcs1, hctx1, hK1, hR1, ps1,
            T1, hps1, hT1, hTl1, hG1, hrep1, hl1, hout⟩
        obtain ⟨c1, hc1e, hc1v⟩ := usize_add_ok (x := c) (y := 1#usize) (by
          have := children.property; simp; omega)
        have hc1' : c1.val = c.val + 1 := by simpa using hc1v
        have hc1s : (c + 1#usize) ⦃ y => y = c1 ⦄ := by rw [hc1e]; exact ok_eq_spec c1
        have hnews1 : ∀ (j : Nat) st, news[j]? = some st → ∃ ch, children.val[j]? = some ch ∧
            StepOut nodes w T1 Kp heap1 W gw'.insts.val out'.edges.val k ch st := by
          intro j st hj
          obtain ⟨ch0, h1, h2⟩ := hnews j st hj
          exact ⟨ch0, h1, stepOut_mono he1 hT1 (List.prefix_refl _) (List.prefix_refl _) h2⟩
        have hl1' : load W1 heap1 ps1 ≤ (childF g)^[c.val + 1] (load W heap ps) :=
          hl1.trans ((hGr.1 hl0).trans (Function.iterate_succ_apply' _ _ _).symm.le)
        cases r with
        | Err q =>
          simp only
          step with hc1s as ⟨c2, hc2⟩
          subst hc2
          refine ⟨⟨W1, heap1, gw', out', some q, c2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, heapExtends_trans he0 he1, hw1,
            hcs1, hctx1.trans hctx0, keepsR_trans hK0 hK1, by omega, ps1, T1, hps0.trans hps1,
            hT0.trans hT1, by omega, hG1, hrep1, by rw [hc1']; exact hl1', hown0, hpl0, hix0, hmd0,
            hip0, by omega, hep0, by omega,
            fun e he => (hek0 e he).imp_right fun hx =>
              ⟨edgeKeyOk_ext he1 hT1 hx.1, edgeRoot_ext he1 hT1 hx.2⟩, news, hst0, by omega, hnews1,
            hnew, hout⟩, ?_⟩
          simp only [gIdx]
          omega
        | Ok p1 =>
          obtain ⟨ci, edge⟩ := p1
          simp only
          step with steps_edge_spec W1 heap1 gw' out' edge hmd0 (by omega) as
            ⟨q2, hW2, hh2, hgi2, hgx2, hgo2, hgs2, hop2, hmd2, hep2, hel2, hed2, hen2⟩
          obtain ⟨W2, heap2, gw2, out2⟩ := q2
          simp only at hW2 hh2 hgi2 hgx2 hgo2 hgs2 hop2 hmd2 hep2 hel2 hed2 hen2
          subst hW2 hh2
          have hix2 : InstIndex gw2.insts.val gw2.index := by rw [hgi2, hgx2]; exact hix0
          step with get_spec gw2.index (ci, 0#usize, 0#usize) hix2.1 as ⟨o, ho⟩
          step with steps_index_spec gw2 ci o hix2 (by simpa using ho) (by rw [hgi2]; omega) as
            ⟨q3, hix3, hip3, hil3, hci3, hnew3⟩
          obtain ⟨v7, kt3, x⟩ := q3
          simp only at hix3 hip3 hil3 hci3 hnew3
          have hKW2 : KeepsR W W2 := keepsR_trans hK0 hK1
          have hdec2 : ∀ x ∈ xs, ∃ j : Usize, W2.canon.val[x]? = some (some j) := fun x hx => by
            obtain ⟨j, hj⟩ := hdec x hx
            exact ⟨j, hKW2.1.1.2.1 x j hj⟩
          have hxsl : xs.length ≤ ps.length := by
            refine nodup_length_le hxs.2.1 (fun x hx => ?_)
            obtain ⟨j, hj⟩ := hdec x hx
            rw [← h.canonLen]
            exact (List.getElem?_eq_some_iff.mp hj).1
          have hpsl : ps.length ≤ load W heap ps := by unfold load; omega
          have hle0 := le_iterate hGr children.val.length (load W heap ps)
          step with canonical_ids_spec W2 hxs hdec2 (by omega) as ⟨q4, hW4, ys, hys, hyse⟩
          obtain ⟨reads, W4⟩ := q4
          simp only at hW4 hys hyse
          subst hW4
          have hsl : gw2.steps.val.length = gw.steps.val.length + c.val := by
            rw [hgs2, hst0, List.length_append, hfin]
          step with alloc.vec.Vec.push_spec gw2.steps (k, x, reads) (by omega) as ⟨v8, hv8⟩
          step with hc1s as ⟨c2, hc2⟩
          subst hc2
          have heW : HeapExtends heap heap2 := heapExtends_trans he0 he1
          have hip3' : gw'.insts.val <+: v7.val := by rw [← hgi2]; exact hip3
          have hstep : StepOut nodes w T1 Kp heap2 W v7.val out2.edges.val k ch (k, x, reads) :=
            ⟨rfl, I, xs, gv_instanceRep_ext heW hI, hxs,
              ⟨T1, ci, edge, List.prefix_refl _, hout, hci3, hed2⟩,
              ys, hys, fun y => (hyse y).trans (canonIds_keeps hKW2.1.1 hdec y)⟩
          refine ⟨⟨W4, heap2,
            { insts := v7, index := kt3, own := gw2.own, steps := v8, made := gw2.made }, out2, none, c2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, heW, hw1,
            hcs1, hctx1.trans hctx0, hKW2, by omega, ps1, T1, hps0.trans hps1,
            hT0.trans hT1, by omega, hG1, hrep1, by rw [hc1']; exact hl1', hgo2.trans hown0,
            hop2.trans hpl0, hix3, hmd2, hip0.trans hip3', by show v7.val.length ≤ _; rw [hgi2] at hil3; omega,
            hep0.trans hep2, by omega, ?_, news ++ [(k, x, reads)], ?_, by simp; omega, ?_, ?_,
            by simp [hfin, hc1']⟩, ?_⟩
          · intro e hem
            rcases hen2 e hem with hem | hem
            · exact (hek0 e hem).imp_right fun hx =>
                ⟨edgeKeyOk_ext he1 hT1 hx.1, edgeRoot_ext he1 hT1 hx.2⟩
            · refine Or.inr ⟨childOut_edge E (hGM T1 hG1) hai hsI hstp hnamed
                (fun n hn => find_of_prefix hT1 (hfx0 n hn)) (hem ▸ hout), ?_⟩
              obtain ⟨a, b, c'⟩ := e
              exact edgeRoot_of_childOut hT1 hfx0 hstp (hem ▸ hout)
          · rw [hv8, hgs2, hst0, List.append_assoc]
          · intro j st hj
            by_cases hjl : j < news.length
            · rw [List.getElem?_append_left hjl] at hj
              have hj' := hj
              obtain ⟨ch0, h1, h2⟩ := hnews1 j st hj'
              exact ⟨ch0, h1, stepOut_mono (heapExtends_refl _) (List.prefix_refl _) hip3' hep2 h2⟩
            · have hj' := hj
              rw [List.getElem?_append_right (by omega)] at hj'
              have hj0 : j - news.length = 0 := by
                have := (List.getElem?_eq_some_iff.mp hj').1
                simp at this; omega
              rw [hj0] at hj'
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hj'
              subst hj'
              refine ⟨ch, ?_, hstep⟩
              have : j = c.val := by omega
              rw [this]
              exact hchx
          · intro j c' hj hle
            by_cases hjl : j < gw2.insts.val.length
            · obtain ⟨u, hu⟩ := hip3
              rw [← hu, List.getElem?_append_left hjl] at hj
              rw [hgi2] at hj
              obtain ⟨st, hst, hsj⟩ := hnew j c' hj hle
              exact ⟨st, List.mem_append_left _ hst, hsj⟩
            · have := hnew3 j c' hj (by omega)
              exact ⟨(k, x, reads), by simp, this.symm⟩
          · simp only [gIdx]
            omega
      · simp only [hlt, ↓reduceIte, spec_ok]
        have hce : c.val = children.val.length := by
          have : ¬ c.val < children.val.length := by simpa using hlt
          omega
        refine ⟨W', heap', gw', out', none, rfl, ?_⟩
        rw [← hce]
        exact hinv
  · exact ⟨W, heap, gw, out, none, 0#usize, rfl, by simp, heapExtends_refl _, hw, hcs, rfl,
      keepsR_refl W, by simp, ps, T, List.prefix_refl _, List.prefix_refl _, by simp, hG, h,
      by simp, rfl, rfl, hix, hmade, List.prefix_refl _, by simp, List.prefix_refl _, by simp,
      fun e he => Or.inl he, [], by simp, by simp, by simp,
      fun j ci hj hle => absurd (List.getElem?_eq_some_iff.mp hj).1 (by omega), by simp⟩

/-- **`World::global_steps`**: the steps from the instance `k` of a global walk at the path `Kp`
to its children (`GInv` after all children): on `Ok` one step per child, in order (`StepOut`); on
`Err` a place of `GlobalDem` whose record is not known. -/
theorem global_steps_spec {nodes : List ir.program.Node} (hn : WfExprs nodes) {w : World}
    {A : Annotations} {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat}
    (hg : Grows g) (hK : KidsSpec nodes g) {G : List Key → Prop}
    {d l : Nat}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    (hwalk : WalkSpec nodes W.ctx w wid g) (hreq : RequestRep heap W.ctx.request w.ctx.req)
    (hsite : SiteSpec nodes W.ctx w) (hw : WfHeap nodes heap) (hcs : CellsSmall heap)
    (h : WorldRep nodes heap W w wid ps T) (hG : G T)
    (hGM : ∀ T', G T' → GoodMet w T')
    (hGc : ∀ T' R, G T' → GlobalRootAt w d l T' R → G (ins w T' R))
    (hReach : wid = true → WorldCheck w A (Reach w))
    {k path : Usize} {Kp : Key} (hp : PathRep heap path.val Kp)
    (children : Slice eval.query.world.Reached)
    (hch : ∀ (c : Nat) ch, children.val[c]? = some ch → ChildIn nodes w d l Kp heap W ch)
    (hfxP : ∀ n, RootAt Kp n →
      T.find? (fun y => decide (SameKey w (Kp.take n) y)) = some (Kp.take n))
    (gw : eval.query.world.GlobalWalk) (out : eval.query.world.Globals)
    (hix : InstIndex gw.insts.val gw.index) (hmade : Lemma.Machine.TableHolds gw.made out.edges.val)
    (hroom : (childF g)^[children.val.length] (load W heap ps) + 2 ≤ Usize.max)
    (hroomR : W.reached.entries.val.length + children.val.length + 2 ≤ Usize.max)
    (hroomT : T.length + children.val.length + 2 ≤ Usize.max)
    (hroomI : gw.insts.val.length + children.val.length + 2 ≤ Usize.max)
    (hroomS : gw.steps.val.length + children.val.length + 2 ≤ Usize.max)
    (hroomE : out.edges.val.length + children.val.length + 2 ≤ Usize.max) :
    eval.query.world.World.global_steps W heap k path children gw out ⦃ r =>
      GInv nodes w wid g G Kp k children.val W heap ps T gw out r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
        children.val.length (fun ps' news => match r.1 with
          | .Ok _ => news.length = children.val.length
          | .Err q => ∃ σ, PlaceRep nodes r.2.2.1 q σ ∧ GlobalDem w d l σ ∧ Unfin r.2.1 ps' σ) ⦄ := by
  unfold eval.query.world.World.global_steps
  refine spec_bind (global_steps_loop_spec hn E hg hK hwalk hreq hsite hw hcs h hG hGM hGc
    hReach hp children hch hfxP gw out hix hmade hroom hroomR hroomT hroomI hroomS hroomE) ?_
  rintro s ⟨W', heap', gw', out', need, rfl, hinv⟩
  cases need with
  | none => exact (spec_ok _).mpr hinv
  | some q => exact (spec_ok _).mpr hinv

end Lemma.Link.QueryWorld
