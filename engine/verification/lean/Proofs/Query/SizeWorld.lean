module

public import Proofs.Query.SizeHeap
public meta import Lean

/-! The sizes of the basic operations of a world of the query (`world.rs`): the id of a place, its
record, a way, and the room that a rule asks. -/

public meta section

namespace Lemma.Size

open Lean Meta Elab Tactic

/-- Tries `tac` with each fact of the context whose type has the head `head`, the last first. -/
def withFacts (head : Name) (tac : Term → TacticM (TSyntax `tactic)) : TacticM Unit :=
  withMainContext do
    for d in (← getLCtx).decls.toArray.reverse do
      if let some d := d then
        unless d.isImplementationDetail do
          let ty ← whnfR (← instantiateMVars d.type)
          if ty.isAppOf head then
            let s ← saveState
            try
              let t ← Term.exprToSyntax d.toExpr
              evalTactic (← tac t)
              return
            catch _ => s.restore
    throwError "no fact"

end Lemma.Size

end

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

variable {C : Caps} {ctx : eval.context.Ctx}

/-- The records of a world stay below the caps when only other parts of it change, and when the
heap grows. -/
theorem Held.carry {w w' : eval.query.world.World} {h h' : eval.heap.Heap} (hh : Held C ctx w h)
    (e1 : w'.ctx = w.ctx) (e2 : w'.table.records = w.table.records) (e3 : w'.prev = w.prev)
    (e4 : w'.finished = w.finished) (hp : h.cells.val <+: h'.cells.val) : Held C ctx w' h' := by
  refine ⟨e1.trans hh.same, hh.prog, ?_, ?_, ?_, (hh.mono hp).named⟩
  · rw [e2]; exact (hh.mono hp).records
  · rw [e3]; exact (hh.mono hp).prev
  · rw [e4]; exact hh.finished

/-- Closes `Held` from what is known of the records before. -/
elab "held_prem" : tactic => withFacts ``Held fun t =>
  `(tactic| exact Held.carry $t rfl rfl rfl rfl (by prefix_chain))

/-- Closes a bound of a set of outcomes from one over an earlier heap. -/
elab "rep_prem" : tactic => withFacts ``RepIn fun t =>
  `(tactic| exact RepIn.mono (by prefix_chain) $t)

/-- Closes a bound of a record from one over an earlier heap. -/
elab "rec_prem" : tactic => withFacts ``RecCap fun t =>
  `(tactic| exact RecCap.mono (by prefix_chain) $t)

/-- Closes a bound of a record of the table, or of the round before. -/
elab "table_prem" : tactic => withFacts ``Held fun t =>
  `(tactic| first
    | exact Held.records $t _ (by assumption)
    | exact Held.prev $t _ (List.mem_of_getElem? (by assumption)))

/-- Closes a bound of the set of outcomes of a record. -/
elab "field_prem" : tactic => withFacts ``RecCap fun t =>
  `(tactic| exact RepIn.mono (by prefix_chain) (RecCap.rep $t))

/-- Closes a bound of the sets of a record. -/
elab "cap_prem" : tactic => withFacts ``RecCap fun t =>
  `(tactic| exact RecCap.elems $t)

/-- Closes a bound of the parts of a path. -/
elab "path_prem" : tactic => withFacts ``PathIn fun t =>
  `(tactic| exact PathIn.mono (by prefix_chain) $t)

/-- Closes what is of the context of a world, or of its program. -/
elab "ctx_prem" : tactic => withFacts ``Held fun t =>
  `(tactic| first
    | exact Held.same $t
    | exact Held.prog $t
    | exact Held.cap $t)

/-- Closes a bound of the elements of one of some lists. -/
elab "list_prem" : tactic => withFacts ``ListsIn fun t =>
  `(tactic| first
    | exact ListsIn.at $t (by prefix_chain) (List.mem_of_getElem? (by assumption))
    | exact ListsIn.at $t (by prefix_chain) (by assumption))

/-- Closes a bound of the elements of an outcome that is a list. -/
elab "outs_prem" : tactic => withFacts ``OutsIn fun t =>
  `(tactic| exact OutsIn.at $t (by prefix_chain) (List.mem_of_getElem? (by assumption)))

macro_rules | `(tactic| post_prem) => `(tactic| first
  | assumption | (intro _; rfl) | cap_prem | held_prem | table_prem | field_prem | rep_prem | rec_prem | list_prem | outs_prem | path_prem
  | ctx_prem)

/-! ## Loops -/

/-- One more round of at most `K`. -/
theorem count_step {a b c i j K : Nat} (h1 : a ≤ c + i * K) (h2 : b ≤ a + K) (hj : j = i + 1) :
    b ≤ c + j * K := by subst hj; rw [Nat.succ_mul]; omega

/-- The rounds so far are at most all. -/
theorem count_all {a c i n K : Nat} (h1 : a ≤ c + i * K) (hi : i ≤ n) : a ≤ c + n * K :=
  h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right K hi) c)

theorem Full.round {a c i n K : Nat} (h : Full (a + K)) (h1 : a ≤ c + i * K) (hi : i < n) :
    Full (c + n * K) := h.mono (count_all (count_step h1 (Nat.le_refl _) rfl) hi)

theorem Fit.refl {w : eval.query.world.World} {h : eval.heap.Heap} (hw : Held C ctx w h) (k : Nat) :
    Fit C ctx w h k w h := ⟨hw, List.prefix_rfl, Nat.le_add_right _ _, Nat.le_refl _, rfl⟩

theorem Fit.round {w w1 w2 : eval.query.world.World} {h h1 h2 : eval.heap.Heap} {i j K : Nat}
    (f : Fit C ctx w h (i * K) w1 h1) (g : Fit C ctx w1 h1 K w2 h2) (hj : j = i + 1) :
    Fit C ctx w h (j * K) w2 h2 := ⟨g.caps, f.cells.trans g.cells, count_step f.size g.size hj, f.met.trans g.met, g.globals.trans f.globals⟩

theorem Fit.all {w w1 : eval.query.world.World} {h h1 : eval.heap.Heap} {i n K : Nat}
    (f : Fit C ctx w h (i * K) w1 h1) (hi : i ≤ n) : Fit C ctx w h (n * K) w1 h1 :=
  ⟨f.caps, f.cells, count_all f.size hi, f.met, f.globals⟩

theorem Fit.last {w w1 w2 : eval.query.world.World} {h h1 h2 : eval.heap.Heap} {i n K : Nat}
    (f : Fit C ctx w h (i * K) w1 h1) (g : Fit C ctx w1 h1 K w2 h2) (hi : i < n) :
    Fit C ctx w h (n * K) w2 h2 := (f.round g rfl).all hi

theorem Fit.mono {w w' : eval.query.world.World} {h h' : eval.heap.Heap} {k k' : Nat}
    (f : Fit C ctx w h k w' h') (hk : k ≤ k') : Fit C ctx w h k' w' h' :=
  ⟨f.caps, f.cells, f.size.trans (Nat.add_le_add_left hk _), f.met, f.globals⟩

theorem Fit.trans {w w1 w2 : eval.query.world.World} {h h1 h2 : eval.heap.Heap} {k k' : Nat}
    (f : Fit C ctx w h k w1 h1) (g : Fit C ctx w1 h1 k' w2 h2) : Fit C ctx w h (k + k') w2 h2 :=
  ⟨g.caps, f.cells.trans g.cells, by have := f.size; have := g.size; omega, f.met.trans g.met, g.globals.trans f.globals⟩

/-- Starts a loop over a world: the rounds so far, each of at most `K`. -/
macro "world_loop" inv:term : tactic => `(tactic| (
  refine post_loop $inv ⟨by first | exact Nat.zero_le _ | simp,
    by first
      | exact .refl (by assumption) _
      | exact ⟨.refl (by assumption) _, Nat.le_add_right _ _⟩⟩ ?_))

/-- `size_done` with the premises of the sizes. -/
macro "size_end" : tactic => `(tactic|
  repeat' (first
    | trivial
    | (refine StopOf.mono (by assumption) fun _ => ?_)
    | (refine OnStop.mono (by assumption) fun _ => ?_)
    | (refine OnErr.mono (by assumption) fun _ => ?_)
    | post_prem
    | prefix_chain
    | globals_chain
    | (refine And.intro ?_ ?_)
    | (refine Grew.mk ?_ ?_)
    | (refine Fit.mk ?_ ?_ ?_ ?_ ?_)
    | (size_arith; done)
    | exact count_step (by assumption) (by size_arith) (by scalar_tac)
    | exact count_all (by assumption) (by scalar_tac)
    | exact count_all (count_step (by assumption) (by size_arith) rfl) (by scalar_tac)
    | exact Full.round (by first | assumption | (refine Full.mono (by assumption) ?_; size_arith))
        (by assumption) (by scalar_tac)))

/-- The steps of a program over a world, and what is left of it closed as far as it can. -/
macro "world_auto" : tactic => `(tactic| (size_walk; all_goals size_end))

theorem eval_query_table_Record_empty :
    Post eval.query.table.Record.empty fun r => ∀ C cells, RecCap C cells r := by
  unfold eval.query.table.Record.empty
  size_walk
  intro C cells
  constructor <;> simp_all

theorem eval_query_table_Record_copy {cells : List eval.heap.Cell}
    (r : eval.query.table.Record) (h : RecCap C cells r) :
    Post (eval.query.table.Record.copy r) fun q => RecCap C cells q := by
  unfold eval.query.table.Record.copy
  have h1 := h.rep
  size_walk
  have e := h.elems
  constructor <;> simp only <;> first | assumption | omega

theorem eval_query_table_PlaceTable_len (t : eval.query.table.PlaceTable) :
    Post (eval.query.table.PlaceTable.len t) fun n => n.val = t.places.val.length := by
  unfold eval.query.table.PlaceTable.len
  size_auto

theorem eval_query_table_PlaceTable_add (t : eval.query.table.PlaceTable) (p : eval.outcome.Place) :
    Post (eval.query.table.PlaceTable.add t p) fun r =>
      r.2.places.val.length ≤ t.places.val.length + 1 ∧
        ∀ x ∈ r.2.records.val, x ∈ t.records.val ∨ ∀ C cells, RecCap C cells x := by
  unfold eval.query.table.PlaceTable.add
  size_walk
  · rename_i v hv r hr v1 hv1
    refine ⟨by size_arith, fun x hx => ?_⟩
    simp only [hv1, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact .inl hx
    · exact .inr hr
  · exact ⟨Nat.le_succ _, fun x hx => .inl hx⟩

theorem eval_query_table_PlaceTable_record (t : eval.query.table.PlaceTable) (i : Usize) :
    Post (eval.query.table.PlaceTable.record t i) fun r => r ∈ t.records.val := by
  unfold eval.query.table.PlaceTable.record
  size_walk
  exact List.mem_of_getElem? (by assumption)

theorem eval_query_world_World_id_loop {cells : List eval.heap.Cell}
    (t : eval.query.table.PlaceTable) (v v1 : alloc.vec.Vec Bool)
    (v2 : alloc.vec.Vec eval.query.table.Record)
    (v3 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place))
    (hr : ∀ r ∈ v2.val, RecCap C cells r) (hf : v.val.count true ≤ C.places) :
    Post (eval.query.world.World.id_loop t v v1 v2 v3) fun r =>
      (∀ x ∈ r.2.2.1.val, RecCap C cells x) ∧ r.1.val.count true ≤ C.places := by
  unfold eval.query.world.World.id_loop
  refine post_loop (fun x => (∀ r ∈ x.2.2.1.val, RecCap C cells r) ∧
    x.1.val.count true ≤ C.places) ⟨hr, hf⟩ ?_
  rintro ⟨v, v1, v2, v3⟩ ⟨hr, hf⟩
  simp only [eval.query.world.World.id_loop.body]
  size_walk
  · rename_i _ _ _ _ a ha b hb r hr' c hc d hd
    simp only [hc, ha, List.mem_append, List.mem_singleton, List.count_append]
    refine ⟨?_, by simpa using hf⟩
    rintro x (hx | rfl)
    · exact hr x hx
    · exact hr' C cells
  · exact ⟨hr, hf⟩

theorem eval_query_world_World_id {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) :
    Post (eval.query.world.World.id w p) fun r =>
      OnErr r.1 (Full (held w h + 1)) ∧ Fit C ctx w h 1 r.2 h := by
  unfold eval.query.world.World.id
  have h1 := hw.prev
  have h2 := hw.finished
  size_walk
  · rename_i t hl ht a b c d hp hf
    refine ⟨trivial, ⟨hw.same, hw.prog, fun r hr => ?_, hp, hf, hw.named⟩, List.prefix_rfl, ?_, Nat.le_refl _, rfl⟩
    · exact (ht r hr).elim (hw.records r) fun h => h C _
    · size_arith
  · size_done

theorem eval_query_world_World_rule_id {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) :
    Post (eval.query.world.World.rule_id w p) fun r =>
      OnStop r.1 (Full (held w h + 1)) ∧ Fit C ctx w h 1 r.2 h := by
  unfold eval.query.world.World.rule_id
  size_auto

theorem eval_query_world_World_recall {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) :
    Post (eval.query.world.World.recall w p) fun r =>
      OnStop r.1 (Full (held w h + 1)) ∧ OnOk r.1 (RecCap C h.cells.val) ∧
        Fit C ctx w h 1 r.2 h := by
  unfold eval.query.world.World.recall
  world_auto

theorem eval_query_world_World_late {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) :
    Post (eval.query.world.World.late w p) fun r =>
      OnStop r.1 (Full (held w h + 1)) ∧ OnOk r.1 (RecCap C h.cells.val) ∧
        Fit C ctx w h 1 r.2 h := by
  unfold eval.query.world.World.late
  world_auto

theorem eval_query_world_World_rep {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) :
    Post (eval.query.world.World.rep w p) fun r =>
      OnStop r.1 (Full (held w h + 1)) ∧ OnOk r.1 (RepCap C h.cells.val) ∧
        Fit C ctx w h 1 r.2 h := by
  unfold eval.query.world.World.rep
  world_auto

theorem eval_query_world_World_insert_id {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.insert_id w p s) fun r =>
      Adds C ctx w h 1 r.1 r.2.1 h ∧
        r.2.2.items.val.length ≤ s.items.val.length + 1 := by
  unfold eval.query.world.World.insert_id
  world_auto

theorem eval_query_world_World_insert_ids {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (ps : Slice eval.outcome.Place) (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.insert_ids w ps s) fun r =>
      Adds C ctx w h ps.val.length r.1 r.2.1 h ∧
        r.2.2.items.val.length ≤ s.items.val.length + ps.val.length := by
  unfold eval.query.world.World.insert_ids eval.query.world.World.insert_ids_loop
  world_loop (fun x => x.2.2.val ≤ ps.val.length ∧ Fit C ctx w h (x.2.2.val * 1) x.1 h ∧
    x.2.1.items.val.length ≤ s.items.val.length + x.2.2.val * 1)
  rintro ⟨w1, s1, i⟩ ⟨hi, hf, hs⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.insert_ids_loop.body]
  world_auto

theorem eval_query_ways_Ways_count (t : eval.query.ways.Ways) :
    Post (eval.query.ways.Ways.count t) fun n => n.val = t.ways.val.length := by
  unfold eval.query.ways.Ways.count
  size_auto

theorem eval_query_ways_Ways_add (t : eval.query.ways.Ways) (a b : eval.query.table.IdSet) :
    Post (eval.query.ways.Ways.add t a b) fun r =>
      r.2.ways.val.length = t.ways.val.length + 1 := by
  unfold eval.query.ways.Ways.add
  size_auto

theorem eval_query_world_World_room (w : eval.query.world.World) (h : eval.heap.Heap) :
    Post (eval.query.world.World.room w h) fun r => OnStop r (Full (held w h)) := by
  unfold eval.query.world.World.room
  world_auto

theorem eval_query_world_World_add_way {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (a b : eval.query.table.IdSet) :
    Post (eval.query.world.World.add_way w a b) fun r =>
      OnStop r.1 (Full (held w h)) ∧ Fit C ctx w h 1 r.2 h := by
  unfold eval.query.world.World.add_way
  world_auto

theorem eval_query_world_insts_of {n i l : Nat} (h : eval.heap.Heap) (r : eval.query.table.Rep)
    (hr : RepIn n h.cells.val i l r) :
    Post (eval.query.world.insts_of h r) fun v => v.val.length ≤ i := by
  unfold eval.query.world.insts_of
  have go : ∀ (f : eval.heap.Heap → alloc.vec.Vec Usize → eval.query.table.Parts → Usize →
      Result (alloc.vec.Vec Usize)), (f = eval.query.world.insts_of_loop0 ∨
      f = eval.query.world.insts_of_loop1) → ∀ p : eval.query.table.Parts,
      p.insts.items.val.length ≤ i →
      Post (f h (alloc.vec.Vec.new Usize) p 0#usize) fun v => v.val.length ≤ i := by
    rintro f (rfl | rfl) p hp
    · unfold eval.query.world.insts_of_loop0
      refine post_loop (fun x => x.1.val.length ≤ x.2.val ∧ x.2.val ≤ p.insts.items.val.length)
        ⟨by simp, by simp⟩ ?_
      rintro ⟨v, k⟩ ⟨h1, h2⟩
      simp only [eval.query.world.insts_of_loop0.body]
      size_auto
    · unfold eval.query.world.insts_of_loop1
      refine post_loop (fun x => x.1.val.length ≤ x.2.val ∧ x.2.val ≤ p.insts.items.val.length)
        ⟨by simp, by simp⟩ ?_
      rintro ⟨v, k⟩ ⟨h1, h2⟩
      simp only [eval.query.world.insts_of_loop1.body]
      size_auto
  cases r with
  | Top p => exact go _ (.inl rfl) p hr
  | Single v => exact post_ok.mpr (by simp)
  | Plain f p => exact go _ (.inr rfl) p hr.1

theorem eval_query_world_lists_of {n i l : Nat} {cells : List eval.heap.Cell}
    (r : eval.query.table.Rep) (hr : RepIn n cells i l r) :
    Post (eval.query.world.lists_of r) fun v => v.val.length ≤ l ∧
      ListsIn n cells v.val := by
  unfold eval.query.world.lists_of
  size_walk
  · simp [ListsIn]
  · simp [ListsIn]
  · rename_i f p
    refine post_mono (alloc_slice_Slice_to_vec _ _ fun _ => rfl) fun v hv => ?_
    rw [hv, vec_deref]
    exact hr.2

theorem eval_query_world_World_forced_insts_loop (w : eval.query.world.World)
    (out : alloc.vec.Vec (Usize × Option eval.outcome.Place)) (f e : Usize)
    (js : alloc.vec.Vec Usize) (i : Usize) (hi : i.val ≤ js.val.length)
    (ho : out.val.length ≤ i.val) :
    Post (eval.query.world.World.forced_insts_loop w out f e js i)
      fun (p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, m, ws, pi, v6, kt, v7,
        out) =>
        ({ ctx := { program := p, annotations := a, tables := t, request := r }, kind := k,
           table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is,
           made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1,
           named := np, met := m, ways := ws, walk_index := pi, walks := v6, globals := kt,
           global_sets := v7 } : eval.query.world.World) = w ∧
          out.val.length ≤ js.val.length := by
  unfold eval.query.world.World.forced_insts_loop
  refine post_loop (fun x => x.1.val.length ≤ x.2.val ∧ x.2.val ≤ js.val.length) ⟨ho, hi⟩ ?_
  rintro ⟨v, k⟩ ⟨h1, h2⟩
  simp only [eval.query.world.World.forced_insts_loop.body]
  world_auto

theorem eval_query_world_World_forced_insts {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (t : Usize) :
    Post (eval.query.world.World.forced_insts w h t) fun r =>
      OnStop r.1 (Full (held w h + 1)) ∧ OnOk r.1 (fun v => v.val.length ≤ C.insts + 1) ∧
        Fit C ctx w h 1 r.2.1 r.2.2 := by
  unfold eval.query.world.World.forced_insts
  size_walk
  all_goals subst_vars
  all_goals size_end

end Lemma.Size
