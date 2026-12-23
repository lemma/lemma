module

public import Proofs.Query.PostTactic
public import Specification.Link.Numbers
public import Proofs.CommonRust

/-! **The sizes of the query of the Rust.** What a world and its heap hold is counted by `held`: the
cells, the places, the ways and the global sets. Each function of the query adds at most a number
that depends on the caps of what it reads (`Caps`), and it stops only when what is held and that
number is more than a 64th of the indices there are (`Full`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

/-- More than a 64th of the indices there are. -/
def Full (n : Nat) : Prop := stepRoom < n

theorem Full.mono {a b : Nat} (h : Full a) (hab : a ≤ b) : Full b := Nat.lt_of_lt_of_le h hab

/-- What a world and its heap hold. -/
def held (w : eval.query.world.World) (h : eval.heap.Heap) : Nat :=
  h.cells.val.length + w.table.places.val.length + w.ways.ways.val.length +
    w.global_sets.val.length

/-- The caps of what one record holds, and of what the query reads of the request and the program. -/
structure Caps where
  /-- The places with a record. -/
  places : Nat
  /-- The instances of the world. -/
  walk : Nat
  /-- The instances, the lists and the other values of a set of outcomes. -/
  insts : Nat
  lists : Nat
  /-- The elements of a list. -/
  len : Nat
  /-- The thunks of a record. -/
  elems : Nat
  /-- The members and the labels of the key of a definition, and the applications of the program. -/
  members : Nat
  keys : Nat
  apps : Nat
  /-- The parts of a value of the request, the units that it names, and the parts of the path of one. -/
  tree : Nat
  units : Nat
  path : Nat

/-- The elements of the value of a cell that is a list or a table. -/
def cellLen : eval.heap.Cell → Nat
  | .List s => s.len.val
  | .Keyed r _ => r.len.val
  | _ => 0

/-- The elements of the value `v`. -/
def listLen (cells : List eval.heap.Cell) (v : Nat) : Nat := (cells[v]?.map cellLen).getD 0

/-- The ids are of lists of at most `n` elements. -/
def ListsIn (n : Nat) (cells : List eval.heap.Cell) (ls : List Usize) : Prop :=
  ∀ v ∈ ls, v.val < cells.length ∧ listLen cells v.val ≤ n

/-- The path has at most `n` parts. -/
inductive PathIn (cells : List eval.heap.Cell) : Nat → Nat → Prop where
  | nil {n p : Nat} (h : cells[p]? = some .PathEnd) : PathIn cells n p
  | push {n p : Nat} {b : Usize} {s : eval.heap.Seg} (h : cells[p]? = some (.PathPush b s))
      (hb : PathIn cells n b.val) : PathIn cells (n + 1) p

/-- The outcomes that are lists are of at most `n` elements. -/
def OutsIn (n : Nat) (cells : List eval.heap.Cell) (os : List eval.outcome.Outcome) : Prop :=
  ∀ v, .Val v ∈ os → v.val < cells.length ∧ listLen cells v.val ≤ n

/-- A set of outcomes holds at most `i` instances and `l` lists of at most `n` elements each. -/
def RepIn (n : Nat) (cells : List eval.heap.Cell) (i l : Nat) : eval.query.table.Rep → Prop
  | .Top p => p.insts.items.val.length ≤ i
  | .Single _ => True
  | .Plain _ p =>
    p.insts.items.val.length ≤ i ∧ p.lists.items.val.length ≤ l ∧
      ∀ v ∈ p.lists.items.val, v.val < cells.length ∧ listLen cells v.val ≤ n

/-- What a set of outcomes holds is below the caps. -/
abbrev RepCap (C : Caps) (cells : List eval.heap.Cell) : eval.query.table.Rep → Prop :=
  RepIn C.len cells C.insts C.lists

/-- What a record holds is below the caps. -/
structure RecCap (C : Caps) (cells : List eval.heap.Cell) (r : eval.query.table.Record) :
    Prop where
  rep : RepCap C cells r.rep
  elems : r.elems.items.val.length ≤ C.elems

/-- What holds of a value that a call gives. -/
def OnOk {T E : Type} (r : core.result.Result T E) (P : T → Prop) : Prop :=
  match r with
  | .Ok a => P a
  | .Err _ => True

/-- What holds of a value that there may be. -/
def OnSome {T : Type} (o : Option T) (P : T → Prop) : Prop :=
  match o with
  | some a => P a
  | none => True

/-- What holds of a halt that is a stop. -/
def StopOf (e : eval.query.table.Halt) (P : Prop) : Prop := ∀ s, e = .Stop s → P

theorem stopOf_stop {s : eval.storage.Stop} {P : Prop} : StopOf (.Stop s) P ↔ P :=
  ⟨fun h => h s rfl, fun h _ _ => h⟩

theorem stopOf_need {q : eval.outcome.Place} {P : Prop} : StopOf (.Need q) P ↔ True :=
  ⟨fun _ => trivial, fun _ _ h => nomatch h⟩

theorem StopOf.mono {e : eval.query.table.Halt} {P Q : Prop} (h : StopOf e P) (hp : P → Q) :
    StopOf e Q := fun s hs => hp (h s hs)

/-- What holds when a call stops for the sizes. -/
def OnStop {T : Type} (r : core.result.Result T eval.query.table.Halt) (P : Prop) : Prop :=
  match r with
  | .Err e => StopOf e P
  | .Ok _ => True

/-- What holds when a call stops. -/
def OnErr {T : Type} (r : core.result.Result T eval.storage.Stop) (P : Prop) : Prop :=
  match r with
  | .Err _ => P
  | _ => True

/-- The value is one that the request gives for a path. -/
def Supplied (rq : eval.request.Request) (v : Usize) : Prop :=
  ∃ key, eval.request.Request.lookup rq key = .ok (some v)

/-- What the query reads of the program is below the caps. -/
structure ProgCap (C : Caps) (ctx : eval.context.Ctx) : Prop where
  members : ∀ d ∈ ctx.program.definitions.val, d.members.val.length ≤ C.members
  keys : ∀ d ∈ ctx.program.definitions.val, d.key.val.length ≤ C.keys
  apps : ctx.tables.application_of.entries.val.length ≤ C.apps
  tree : ∀ v, Supplied ctx.request v → Post (eval.request.Request.tree_room ctx.request v) fun r => OnErr r (Full C.tree)

/-- Every record of a world is below the caps. -/
structure Held (C : Caps) (ctx : eval.context.Ctx) (w : eval.query.world.World)
    (h : eval.heap.Heap) : Prop where
  same : w.ctx = ctx
  prog : ProgCap C ctx
  records : ∀ r ∈ w.table.records.val, RecCap C h.cells.val r
  prev : ∀ r ∈ w.prev.val, RecCap C h.cells.val r
  finished : w.finished.val.count true ≤ C.places
  named : ∀ v, Supplied ctx.request v → Post
    (eval.query.world.try_named (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _) ctx v ()) fun r =>
    ∃ fs, r = (.Ok fs,()) ∧ fs.val.length ≤ C.units ∧
    ∀ f ∈ fs.val, PathIn h.cells.val C.path f.1.val

theorem Held.cap {C : Caps} {ctx : eval.context.Ctx} {w : eval.query.world.World}
    {h : eval.heap.Heap} (hh : Held C ctx w h) : ProgCap C w.ctx := by rw [hh.same]; exact hh.prog

theorem listLen_mono {cells cells' : List eval.heap.Cell} (hp : cells <+: cells') {v : Nat}
    (hv : v < cells.length) : listLen cells' v = listLen cells v := by
  obtain ⟨t, rfl⟩ := hp
  unfold listLen
  rw [List.getElem?_append_left hv]

theorem PathIn.mono {n p : Nat} {cells cells' : List eval.heap.Cell} (hp : cells <+: cells')
    (h : PathIn cells n p) : PathIn cells' n p := by
  obtain ⟨t, rfl⟩ := hp
  induction h with
  | nil h => exact .nil (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h])
  | push h _ ih =>
    exact .push (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]) ih

theorem ListsIn.at {n : Nat} {cells cells' : List eval.heap.Cell} {ls : List Usize}
    (h : ListsIn n cells ls) (hp : cells <+: cells') {v : Usize} (hv : v ∈ ls) :
    listLen cells' v.val ≤ n := (listLen_mono hp (h v hv).1).trans_le (h v hv).2

theorem OutsIn.at {n : Nat} {cells cells' : List eval.heap.Cell} {os : List eval.outcome.Outcome}
    (h : OutsIn n cells os) (hp : cells <+: cells') {v : Usize} (hv : .Val v ∈ os) :
    listLen cells' v.val ≤ n := (listLen_mono hp (h v hv).1).trans_le (h v hv).2

theorem RepIn.mono {n i i' l l' : Nat} {cells cells' : List eval.heap.Cell}
    (hp : cells <+: cells') {r : eval.query.table.Rep} (h : RepIn n cells i l r)
    (hi : i ≤ i' := by exact Nat.le_refl _) (hl : l ≤ l' := by exact Nat.le_refl _) :
    RepIn n cells' i' l' r := by
  cases r with
  | Top p => exact h.trans hi
  | Single v => trivial
  | Plain f p =>
    refine ⟨h.1.trans hi, h.2.1.trans hl, fun v hv => ?_⟩
    obtain ⟨h1, h2⟩ := h.2.2 v hv
    exact ⟨Nat.lt_of_lt_of_le h1 hp.length_le, (listLen_mono hp h1).trans_le h2⟩

theorem RecCap.mono {C : Caps} {cells cells' : List eval.heap.Cell} (hp : cells <+: cells')
    {r : eval.query.table.Record} (h : RecCap C cells r) : RecCap C cells' r :=
  { h with rep := RepIn.mono hp h.rep }

theorem Held.mono {C : Caps} {ctx : eval.context.Ctx} {w : eval.query.world.World}
    {h h' : eval.heap.Heap} (hp : h.cells.val <+: h'.cells.val) (hh : Held C ctx w h) :
    Held C ctx w h' :=
  ⟨hh.same, hh.prog, fun r hr => (hh.records r hr).mono hp, fun r hr => (hh.prev r hr).mono hp, hh.finished,
    fun v hv => post_mono (hh.named v hv) fun _ ⟨fs,eq,len,paths⟩ =>
      ⟨fs,eq,len,fun f hf => (paths f hf).mono hp⟩⟩

section
variable {T E : Type} {P Q : Prop}

theorem onOk_ok {a : T} {P : T → Prop} : OnOk (.Ok a : core.result.Result T E) P ↔ P a := .rfl
theorem onOk_err {e : E} {P : T → Prop} : OnOk (.Err e : core.result.Result T E) P ↔ True := .rfl
theorem onStop_ok {a : T} : OnStop (.Ok a) P ↔ True := .rfl
theorem onStop_err {e : eval.query.table.Halt} :
    OnStop (.Err e : core.result.Result T _) P ↔ StopOf e P := .rfl
theorem onSome_some {a : T} {P : T → Prop} : OnSome (some a) P ↔ P a := .rfl
theorem onSome_none {P : T → Prop} : OnSome (none : Option T) P ↔ True := .rfl
theorem onErr_ok {a : T} : OnErr (.Ok a) P ↔ True := .rfl
theorem onErr_err {e : eval.storage.Stop} : OnErr (.Err e : core.result.Result T _) P ↔ P := .rfl

theorem OnStop.mono {r : core.result.Result T eval.query.table.Halt} (h : OnStop r P)
    (hp : P → Q) : OnStop r Q := by
  cases r with
  | Ok a => trivial
  | Err e => exact StopOf.mono h hp

theorem OnErr.mono {r : core.result.Result T eval.storage.Stop} (h : OnErr r P)
    (hp : P → Q) : OnErr r Q := by
  cases r with
  | Ok a => trivial
  | Err e => exact hp h

end

/-- A call that adds at most `k` to what a world and its heap hold, and keeps the records below the caps and
the entries met and the sets of global reads. -/
structure Fit (C : Caps) (ctx : eval.context.Ctx) (w : eval.query.world.World)
    (h : eval.heap.Heap) (k : Nat) (w' : eval.query.world.World) (h' : eval.heap.Heap) :
    Prop where
  caps : Held C ctx w' h'
  cells : h.cells.val <+: h'.cells.val
  size : held w' h' ≤ held w h + k
  met : w.met.entries.val.length ≤ w'.met.entries.val.length
  globals : w'.globals = w.globals

/-- A call with the result `r` that adds at most `k`, and stops only when that is too much. -/
abbrev Adds (C : Caps) (ctx : eval.context.Ctx) (w : eval.query.world.World) (h : eval.heap.Heap)
    (k : Nat) {T : Type} (r : core.result.Result T eval.query.table.Halt)
    (w' : eval.query.world.World) (h' : eval.heap.Heap) : Prop :=
  OnStop r (Full (held w h + k)) ∧ Fit C ctx w h k w' h'

/-- A call that adds at most `k` cells to a heap. -/
structure Grew (h : eval.heap.Heap) (k : Nat) (h' : eval.heap.Heap) : Prop where
  cells : h.cells.val <+: h'.cells.val
  size : h'.cells.val.length ≤ h.cells.val.length + k

theorem Grew.refl (h : eval.heap.Heap) : Grew h 0 h := ⟨List.prefix_rfl, Nat.le_refl _⟩

theorem Grew.mono {h h' : eval.heap.Heap} {k k' : Nat} (g : Grew h k h') (hk : k ≤ k') :
    Grew h k' h' := ⟨g.cells, g.size.trans (by omega)⟩

theorem Grew.trans {h h' h'' : eval.heap.Heap} {k k' : Nat} (g : Grew h k h')
    (g' : Grew h' k' h'') : Grew h (k + k') h'' :=
  ⟨g.cells.trans g'.cells, by have := g.size; have := g'.size; omega⟩

/-! ## Vectors -/

theorem Aeneas_Std_alloc_vec_Vec_push {T : Type} (v : alloc.vec.Vec T) (x : T) :
    Post (alloc.vec.Vec.push v x) fun v' => v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  simp only
  split
  · exact post_ok.mpr (by simp)
  · exact post_fail

theorem Aeneas_Std_alloc_vec_Vec_index {T : Type} (v : alloc.vec.Vec T) (i : Usize) :
    Post (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i)
      fun x => v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  split
  · exact post_fail
  · next h => exact post_ok.mpr h

theorem Aeneas_Std_Slice_index_usize {T : Type} (v : Slice T) (i : Usize) :
    Post (Slice.index_usize v i) fun x => v.val[i.val]? = some x := by
  unfold Slice.index_usize
  split
  · exact post_fail
  · next h => exact post_ok.mpr h

theorem HAdd_hAdd (a b : Usize) : Post (a + b) fun c => c.val = a.val + b.val := by
  refine post_iff.mpr fun c e => ?_
  have h := UScalar.add_equiv a b
  rw [e] at h
  simpa using h.2.1

theorem HSub_hSub (a b : Usize) : Post (a - b) fun c => c.val + b.val = a.val := by
  refine post_iff.mpr fun c e => ?_
  have h := UScalar.sub_equiv a b
  rw [e] at h
  simp at h
  omega

theorem HDiv_hDiv (a b : Usize) : Post (a / b) fun c => c.val = a.val / b.val := by
  by_cases hb : b.bv = 0#_
  · refine post_iff.mpr fun c e => ?_
    have : a / b = Result.fail Error.divisionByZero := by
      change UScalar.div a b = _
      simp [UScalar.div, hb]
    rw [this] at e
    simp at e
  · refine post_spec (Usize.div_spec a ?_)
    intro h0
    exact hb (by apply BitVec.eq_of_toNat_eq; simpa using h0)

/-! ## Rooms -/

theorem alloc_slice_Slice_to_vec {T : Type} (c : core.clone.Clone T) (s : Slice T)
    (hc : ∀ x, c.clone x = .ok x) :
    Post (alloc.slice.Slice.to_vec c s) fun v => v.val = s.val :=
  post_mono (post_spec (alloc.slice.Slice.to_vec_spec c s fun x _ => hc x))
    fun _ h => by rw [h]; rfl

/-- Closes what is left of a program when it is arithmetic. -/
macro "post_done" : tactic => `(tactic|
  (try simp only [onErr_ok, onErr_err, onStop_ok, onStop_err, onOk_ok, onOk_err, stopOf_stop,
     stopOf_need, Full, List.length_append, List.length_cons, List.length_nil]
     at *) <;>
   first | trivial | scalar_tac)

theorem eval_storage_room (n : Usize) :
    Post (eval.storage.room n) fun r => OnErr r (Full n.val) := by
  unfold eval.storage.room
  post_walk <;> post_done

theorem eval_storage_step_room (n : Usize) :
    Post (eval.storage.step_room n) fun r => OnErr r (Full n.val) := by
  unfold eval.storage.step_room
  post_walk <;> post_done

theorem eval_query_table_room (n : Usize) :
    Post (eval.query.table.room n) fun r => OnStop r (Full n.val) := by
  unfold eval.query.table.room
  post_walk <;> post_done

theorem eval_query_table_step_room (n : Usize) :
    Post (eval.query.table.step_room n) fun r => OnStop r (Full n.val) := by
  unfold eval.query.table.step_room
  post_walk <;> post_done

end Lemma.Size
