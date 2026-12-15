module
public import Proofs.Query.RoomLedgerWorld
public import Proofs.Query.RustWorldEnsure

/-! Representative choices of a single invocation of canonicalize, from its input slot. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Ren

/-- At a sited class root, each fresh slot comes from the walk itself when
all its possible operands have fixed roots. This includes successful lookups. -/
def ClassWalkGrowth (w : World) (T : List Key) (root : Key) (before after : List Place) : Prop :=
  Sited w root → (∀ p, WalkDem w (ToRoot root) p → RootsFirst w T (Place.path p)) →
    ∀ p ∈ after, p ∈ before ∨ WalkDem w (ToRoot root) p

/-- The concrete successful call which supplies a selection, with both place tables
and the returned heap path. A suspended lookup supplies no such witness. -/
def ClassSelection (w : World) (T : List Key) (root : Key) (before after : List Place) : Prop :=
  ClassWalkGrowth w T root before after ∧
  ∃ (nodes : List ir.program.Node) (wid : Bool) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (W' : eval.query.world.World) (heap' : eval.heap.Heap) (r chosen : Usize),
    WorldRep nodes heap W w wid before T ∧ PathRep heap r.val root ∧
    eval.query.world.World.class_root W heap r = ok (.Ok chosen,W',heap') ∧
    WorldRep nodes heap' W' w wid after (ins w T root) ∧
    PathRep heap' chosen.val (firstMet w (ins w T root) root)

/-- The returned dependency and the two physical tables of a suspended class lookup. -/
structure ClassWait (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key)
    (root : Key) (before after : List Place) (out : eval.query.world.World) (heap : eval.heap.Heap)
    (q : eval.outcome.Place) (need : Place) : Prop where
  call : ∃ (W : eval.query.world.World) (h : eval.heap.Heap) (r : Usize), WorldRep nodes h W w wid before T ∧ PathRep h r.val root ∧
    eval.query.world.World.class_root W h r = ok (.Err q,out,heap)
  distinct : after.Nodup
  growth : ClassWalkGrowth w T root before after
  site : Sited w root
  demand : WalkDem w (ToRoot root) need
  operand : PlaceRep nodes heap q need
  waiting : Unfin out after need

/-- Each selection advances the actual cursor on the pending operand. The root walk
can extend the place table before returning its representative. -/
inductive CanonPrefix (w : World) (initial : List Key) (input : List Place) (id : Usize)
    (raw : Place) : List Key → List Place → Nat → Place → Prop where
  | start (slot : input[id.val]? = some raw) : CanonPrefix w initial input id raw initial input 0 raw
  | select {T ps s π n out}
      (prev : CanonPrefix w initial input id raw T ps s π)
      (first : FirstRoot (Place.path π) s n) (grown : ps <+: out)
      (actual : ClassSelection w T ((Place.path π).take n) ps out)
      (site : Sited w ((Place.path π).take n))
      (below : firstMet w (ins w T ((Place.path π).take n)) ((Place.path π).take n) ≠
        (Place.path π).take n → oP (Below ((Place.path π).take n) ((Place.path π).take n)) π) :
      CanonPrefix w initial input id raw (ins w T ((Place.path π).take n)) out
        (firstMet w (ins w T ((Place.path π).take n)) ((Place.path π).take n)).length
        (next (firstMet w (ins w T ((Place.path π).take n))) ((Place.path π).take n) π)

variable {w : World} {initial T : List Key} {input ps : List Place} {id : Usize}
    {raw π : Place} {s : Nat}

theorem CanonPrefix.loop (p : CanonPrefix w initial input id raw T ps s π) : Loop w T 0 raw s π := by
  induction p with
  | start => exact .refl
  | select prev first grown actual site below ih =>
    exact loop_snoc (loop_ins ih) first site (inT_ins_self _ _) below

theorem CanonPrefix.slots (p : CanonPrefix w initial input id raw T ps s π) :
    input <+: ps ∧ ps[id.val]? = some raw := by
  induction p with
  | start slot => exact ⟨List.prefix_refl _,slot⟩
  | select prev first grown actual site below ih => exact ⟨ih.1.trans grown,getElem?_of_prefix grown ih.2⟩

/-- Prior to the first successful class lookup the invocation is still at its
input. After it, every later table extends the selection for the input's first root. -/
theorem CanonPrefix.firstChoice (p : CanonPrefix w initial input id raw T ps s π) :
    (T = initial ∧ ps = input ∧ s = 0 ∧ π = raw) ∨
      ∃ n, FirstRoot (Place.path raw) 0 n ∧ ins w initial ((Place.path raw).take n) <+: T := by
  induction p with
  | start => exact Or.inl ⟨rfl,rfl,rfl,rfl⟩
  | select prev first grown actual site below ih =>
    rcases ih with ⟨rfl,rfl,rfl,rfl⟩ | ⟨n,hf,pre⟩
    · exact Or.inr ⟨_,first,List.prefix_refl _⟩
    · exact Or.inr ⟨n,hf,pre.trans (ins_prefix _ _ _)⟩

theorem CanonPrefix.tables (p : CanonPrefix w initial input id raw T ps s π) : initial <+: T := by
  rcases p.firstChoice with ⟨rfl,-⟩ | ⟨n,_,ext⟩
  · exact List.prefix_refl _
  · exact (ins_prefix _ _ _).trans ext

/-- At a completed decision the first root, if present, fixes its class in every
continuation, including when the raw slot was allocated with an empty class table. -/
theorem CanonPrefix.firstMet (p : CanonPrefix w initial input id raw T ps s π)
    (stop : ∀ n, RootAt (Place.path π) n → n ≤ s) {n : Nat}
    (first : FirstRoot (Place.path raw) 0 n) {later : List Key} (ext : T <+: later) :
    firstMet w later ((Place.path raw).take n) =
      firstMet w (ins w initial ((Place.path raw).take n)) ((Place.path raw).take n) := by
  rcases p.firstChoice with ⟨_,_,rfl,rfl⟩ | ⟨m,hm,pre⟩
  · exact False.elim (Nat.not_lt_of_ge (stop n first.1) first.2.1)
  · cases FirstRoot.unique first hm
    exact firstMet_prefix (pre.trans ext) (inT_ins_self _ _)

/-- The selected representative is the matching row already in the retry table,
or the pending root itself on a miss. This also covers intervening unrelated insertions. -/
theorem firstMet_insert_lookup (w : World) (retry : List Key) (root : Key) :
    firstMet w (ins w retry root) root =
      (retry.find? (fun row => decide (SameKey w root row))).getD root := by
  cases h : retry.find? (fun row => decide (SameKey w root row)) with
  | some row =>
    have inside : InT w retry root :=
      ⟨row,List.mem_of_find?_eq_some h,of_decide_eq_true (List.find?_some (p := fun row => decide (SameKey w root row)) h)⟩
    exact (firstMet_ins inside).trans (firstMet_find h)
  | none =>
    have absent : ¬ InT w retry root := fun inside => by
      have found := firstMet_met inside
      rw [h] at found
      contradiction
    apply firstMet_find
    simp [ins,absent,List.find?_append,h,sameKey_refl]

/-- At the actual table read that starts or retries canonicalization, the id
still names its original operand. Once the first root is selected the retry
table determines its representative in every continuation of this invocation. -/
theorem canon_input_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {table : eval.query.table.PlaceTable} (rep : PlaceTableRep nodes heap table ps)
    (slot : ps[id.val]? = some raw) (retry : List Key) (w : World) :
    eval.query.table.PlaceTable.place table id ⦃ r => PlaceRep nodes heap r raw ∧
      table.places.val[id.val]? = some r ∧ CanonPrefix w retry ps id raw retry ps 0 raw ∧
      ∀ {Tc more s c n}, CanonPrefix w retry ps id raw Tc more s c →
        (∀ j, RootAt (Place.path c) j → j ≤ s) → FirstRoot (Place.path raw) 0 n →
        ∀ {Tf}, Tc <+: Tf → firstMet w Tf ((Place.path raw).take n) =
          (retry.find? (fun row => decide (SameKey w ((Place.path raw).take n) row))).getD
            ((Place.path raw).take n) ⦄ := by
  refine spec_mono (QueryTable.placeTable_place_spec rep slot) ?_
  rintro r ⟨place,stored⟩
  refine ⟨place,stored,.start slot,?_⟩
  intro Tc more s c n trace stop root Tf ext
  exact (trace.firstMet stop root ext).trans (firstMet_insert_lookup ..)

/-- A suspended class walk can add places before ensure pushes its dependency.
Every retry reads the same physical operand, including after the dependency ran. -/
theorem CanonPrefix.retrySlot (trace : CanonPrefix w initial input id raw T ps s π)
    {out retrySlots : List Place} (walk : ps <+: out) (retry : out <+: retrySlots) :
    retrySlots[id.val]? = some raw := getElem?_of_prefix (walk.trans retry) trace.slots.2

/-- The table at which the first pending operand can reserve its slot. A root
walk may suspend before this table becomes the machine's representative table. -/
inductive FirstTable (w : World) (T : List Key) (raw : Place) : List Key → Prop where
  | rootless (noFirst : ¬ ∃ n, FirstRoot (Place.path raw) 0 n) : FirstTable w T raw T
  | root {n} (first : FirstRoot (Place.path raw) 0 n) :
      FirstTable w T raw (ins w T ((Place.path raw).take n))

theorem firstTable_exists {G : List Key → Prop} {wid : Bool} (model : CanonModel w wid G raw)
    (start : G initial) : ∃ budget, FirstTable w initial raw budget ∧ G budget := by
  by_cases has : ∃ n, FirstRoot (Place.path raw) 0 n
  · obtain ⟨n,first⟩ := has
    exact ⟨_,.root first,(model.1 _ _ _ _ start .refl first).2⟩
  · exact ⟨_,.rootless has,start⟩

/-- Immediately before a class lookup, a successful selection at this root
extends the original reservation. This holds before executing the lookup. -/
theorem CanonPrefix.nextBudget {budget n} (trace : CanonPrefix w initial input id raw T ps s π)
    (reserve : FirstTable w initial raw budget) (first : FirstRoot (Place.path π) s n) :
    budget <+: ins w T ((Place.path π).take n) := by
  cases reserve with
  | rootless => exact trace.tables.trans (ins_prefix ..)
  | root root =>
    rcases trace.firstChoice with ⟨rfl,_,rfl,rfl⟩ | ⟨m,hm,ext⟩
    · cases FirstRoot.unique first root
      exact List.prefix_refl _
    · cases FirstRoot.unique root hm
      exact ext.trans (ins_prefix ..)

/-- After a completed decision the actual table extends the reservation. If a
class walk suspends, the same conclusion holds once any root has been selected. -/
theorem CanonPrefix.release {budget} (trace : CanonPrefix w initial input id raw T ps s π)
    (reserve : FirstTable w initial raw budget)
    (progress : (s = 0 ∧ π = raw) → ¬ ∃ n, FirstRoot (Place.path raw) 0 n) : budget <+: T := by
  cases reserve with
  | rootless => exact trace.tables
  | root first =>
    rcases trace.firstChoice with ⟨_,_,zero,rawEq⟩ | ⟨m,hm,ext⟩
    · exact (progress ⟨zero,rawEq⟩ ⟨_,first⟩).elim
    · cases FirstRoot.unique first hm
      exact ext

/-- On a suspended walk either the first selection is already in the table or
the walk is waiting for a record on the pending operand's own first root. -/
theorem CanonPrefix.suspended {budget n need}
    (trace : CanonPrefix w initial input id raw T ps s π) (reserve : FirstTable w initial raw budget)
    (first : FirstRoot (Place.path π) s n) (walk : WalkDem w (ToRoot ((Place.path π).take n)) need) :
    budget <+: T ∨ (T = initial ∧ π = raw ∧ s = 0 ∧ FirstRoot (Place.path raw) 0 n ∧
      budget = ins w initial ((Place.path raw).take n) ∧ WalkDem w (ToRoot ((Place.path raw).take n)) need) := by
  cases reserve with
  | rootless => exact .inl trace.tables
  | root root =>
    rcases trace.firstChoice with ⟨rfl,_,rfl,rfl⟩ | ⟨m,hm,ext⟩
    · cases FirstRoot.unique first root
      exact .inr ⟨rfl,rfl,rfl,first,rfl,walk⟩
    · cases FirstRoot.unique root hm
      exact .inl ext

/-- Intern the pending operand in the actual table. The budget table can be
chosen before this lookup. On a completed decision its reservation pays all
input slots at every extending representative table, including the new slot. -/
theorem world_id_pending_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {wid : Bool} (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (world : WorldRep nodes heap W w wid ps initial) {p : eval.outcome.Place}
    (place : PlaceRep nodes heap p raw) {G ids budget} (first : FirstTable w initial raw budget)
    (old : PrefixSlots G ids budget ps) (run : G budget)
    (candidate : raw ∉ ps → ∀ Tf, budget <+: Tf → G Tf → ids Tf raw)
    {paid : Finset Place} (inside : ∀ τ, ids budget τ → τ ∈ paid) (room : paid.card + 2 ≤ Usize.max) :
    eval.query.world.World.id W p ⦃ r => ∃ out,
      (out = ps ∨ (raw ∉ ps ∧ out = ps ++ [raw])) ∧
      CanonPrefix w initial out r.1 raw initial out 0 raw ∧
      WorldRep nodes heap r.2 w wid out initial ∧ Padded W r.2 (out.length - ps.length) ∧ ps <+: out ∧
      PrefixSlots G ids budget out ∧
      (∀ {Tc more s c n}, CanonPrefix w initial out r.1 raw Tc more s c → FirstRoot (Place.path c) s n →
        PrefixSlots G ids (ins w Tc ((Place.path c).take n)) out) ∧
      ∀ {Tc more s c}, CanonPrefix w initial out r.1 raw Tc more s c →
        (∀ n, RootAt (Place.path c) n → n ≤ s) → PrefixSlots G ids Tc out ⦄ := by
  refine spec_mono (world_id_slots_at hn hw world place old run candidate inside room) ?_
  rintro r ⟨out,change,atId,rep,pad,pre,slots⟩
  refine ⟨out,change,.start atId,rep,pad,pre,slots,?_,?_⟩
  · intro Tc more s c n trace root
    exact slots.extend (trace.nextBudget first root)
  intro Tc more s c trace stop
  apply slots.extend (trace.release first ?_)
  rintro ⟨rfl,rfl⟩ ⟨n,hf⟩
  exact (Nat.not_lt_of_ge (stop n hf.1)) hf.2.1

open Lemma.Link.HeapSpec Lemma.Link.RoomLedger

/-- The ledger of a world on a grown heap whose ledger holds there. -/
theorem worldLedger_heap {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat}
    {U : Univ} {heap1 : eval.heap.Heap} {images : Set Place} {w : World} {wid : Bool} {W : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps : List Place} {T : List Key} {rs : Runs}
    {ob ob' : List SObj} (h : WorldLedger nodes P A N U heap1 heap W w wid ps T rs ob U.places images)
    (he : HeapExtends heap heap') (hl : LedgerInv nodes P A N U heap1 W heap' ps T rs ob') :
    WorldLedger nodes P A N U heap1 heap' W w wid ps T rs ob' U.places images :=
  ⟨worldRep_mono he h.rep, hl, decCover_grown h.mat he (List.prefix_refl _) (grown_refl W),
    famInv_mono h.fams h.rep.finishedLen he (List.prefix_refl _)⟩

end Lemma.Link.QueryWorld
