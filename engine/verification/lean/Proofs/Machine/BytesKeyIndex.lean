module
public import Proofs.Machine.BytesKeySort
public import Proofs.Machine.BytesKeyRequirements
public import Proofs.Steps.KeyedIndex

/-! The two tables of a keyed index start independently at KeyTable.new.
The generated first loop retains the unsorted groups and the temporary
span positions. Registration happens only for a newly interned table. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.keyed Lemma.eval.heap Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

theorem groupIndexStep {h before rows vs key row ranges g after}
    (call : group_of h before rows vs key row ranges = ok (g,after)) :
    Inserts before.firsts after.firsts ∧ after.place_index = before.place_index := by
  unfold group_of at call
  obtain ⟨head,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨found,-,call⟩ := (bind_eq_ok ..).mp call
  cases found with
  | some => cases Result.ok_injective call; exact ⟨.refl,rfl⟩
  | none =>
    obtain ⟨v,-,call⟩ := (bind_eq_ok ..).mp call
    cases head with
    | none =>
      obtain ⟨nx,-,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨b,t⟩,ins,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      exact ⟨.step .refl ins,rfl⟩
    | some =>
      iterate 3 obtain ⟨x,-,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      exact ⟨.refl,rfl⟩

abbrev KeyGroups := alloc.vec.Vec (alloc.vec.Vec Usize)
abbrev KeyLinks := alloc.vec.Vec (Option Usize)
abbrev KeyPlaces := alloc.vec.Vec (Usize × Usize)
abbrev IndexCursor := KeyTable × KeyGroups × KeyLinks × KeyPlaces × KeyTable × KeyLinks × Usize
abbrev indexBody (h : Heap) (rows : Slice Row) (vs : Slice Usize) (z : IndexCursor) :=
  keyed_index_loop0.body h rows vs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2
abbrev indexStart (t : KeyTable) : IndexCursor :=
  (t,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,t,alloc.vec.Vec.new _,0#usize)

abbrev rangesBody (h : Heap) (key : Slice Usize) (z : Bool × alloc.vec.Vec Usize × Usize) :=
  keyed_index_loop0_loop0.body h key z.1 z.2.1 z.2.2

def RangesPath (h : Heap) (key : Slice Usize) (good : Bool) (v : alloc.vec.Vec Usize) :=
  History (rangesBody h key) (fun z _ => z.2.1.val.length ≤ z.2.2.val ∧
    z.2.2.val ≤ key.val.length ∧ GraphRoom z.2.1.val.length idBytes)
    (true,alloc.vec.Vec.new _,0#usize) (good,v)

theorem rangesPath {h key good v} (limit : (key : Slice Usize).val.length ≤ 2^51)
    (run : keyed_index_loop0_loop0 h key true (alloc.vec.Vec.new _) 0#usize = ok (good,v)) :
    RangesPath h key good v := by
  refine (historyOfCall (fun z : Bool × alloc.vec.Vec Usize × Usize =>
      z.2.1.val.length ≤ z.2.2.val ∧ z.2.2.val ≤ key.val.length) (fun _ => True)
    (work := fun z _ => z.2.1.val.length ≤ z.2.2.val ∧ z.2.2.val ≤ key.val.length ∧
      GraphRoom z.2.1.val.length idBytes) (body := rangesBody h key) run (by simp) ?_).1
  rintro ⟨b,w,i⟩ ⟨le,small⟩ r body
  dsimp only at le small
  refine ⟨⟨le,small,graphRoom (keyed_vec_fits (by dsimp only; omega) (by decide)) (by decide)⟩,?_⟩
  dsimp only [rangesBody,keyed_index_loop0_loop0.body] at body
  split_ifs at body
  · have lt : i.val < key.val.length := by scalar_tac
    obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨shape,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨flag,y⟩,pick,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have step : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    have add : y.val.length ≤ w.val.length+1 := by
      cases shape with
      | Point | Never => cases Result.ok_injective pick; omega
      | Span =>
        obtain ⟨z,push,pick⟩ := (bind_eq_ok ..).mp pick
        cases Result.ok_injective pick
        simp [Replay.vec_push_ok_val push]
    dsimp only
    omega
  · cases Result.ok_injective body; trivial
  · cases Result.ok_injective body; trivial

def IndexVisit (h : Heap) (rows : Slice Row) (vs : Slice Usize) (first : KeyTable)
    (z : IndexCursor) (r : ControlFlow IndexCursor
      (KeyTable × KeyGroups × KeyLinks × KeyPlaces × KeyTable × KeyLinks)) :=
  Inserts first z.1 ∧ Inserts first z.2.2.2.2.1 ∧ match r with
  | .done _ => True
  | .cont u => ∃ row key good v, rows.val[z.2.2.2.2.2.2.val]? = some row ∧
      key_of vs row = ok key ∧ RangesPath h key good v ∧
      Inserts z.1 u.1 ∧ Inserts z.2.2.2.2.1 u.2.2.2.2.1

theorem buildKeyIndices {nodes h rows vs rl first fs groups nx places pidx spans}
    (rep : RowsRep nodes h ((vs : Slice Usize).val.map (·.val)) (rows : Slice Row).val rl)
    (limit : vs.val.length ≤ 2^51)
    (run : loop (indexBody h rows vs) (indexStart first) = ok (fs,groups,nx,places,pidx,spans)) :
    History (indexBody h rows vs) (IndexVisit h rows vs first) (indexStart first)
      (fs,groups,nx,places,pidx,spans) ∧ Inserts first fs ∧ Inserts first pidx := by
  refine historyOfCall (fun z => Inserts first z.1 ∧ Inserts first z.2.2.2.2.1)
    (fun y => Inserts first y.1 ∧ Inserts first y.2.2.2.2.1) run ⟨.refl,.refl⟩ ?_
  rintro ⟨t,gs,links,ps,pt,sp,i⟩ ⟨one,two⟩ r body
  dsimp only at one two
  dsimp only [indexBody,keyed_index_loop0.body] at body
  split at body
  case isFalse => cases Result.ok_injective body; exact ⟨⟨one,two,trivial⟩,one,two⟩
  obtain ⟨row,idx,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨key,read,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨checked,-,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨⟨good,v⟩,scan,body⟩ := (bind_eq_ok ..).mp body
  have pos := QueryCanon.slice_index_eq_ok idx
  have ranges := rangesPath ((keySliceBound rep pos read).trans limit) scan
  simp only [Std.uncurry_apply_pair] at body
  obtain ⟨⟨a,b,c,d,e,f⟩,change,body⟩ := (bind_eq_ok ..).mp body
  obtain ⟨j,-,body⟩ := (bind_eq_ok ..).mp body
  cases Result.ok_injective body
  have added : Inserts t a ∧ Inserts pt e := by
    split at change
    case isFalse => cases Result.ok_injective change; exact ⟨.refl,.refl⟩
    obtain ⟨empty,-,change⟩ := (bind_eq_ok ..).mp change
    obtain ⟨unit',-,change⟩ := (bind_eq_ok ..).mp change
    split at change
    · obtain ⟨hash,-,change⟩ := (bind_eq_ok ..).mp change
      obtain ⟨⟨g,y⟩,group,change⟩ := (bind_eq_ok ..).mp change
      obtain ⟨left,right⟩ := groupIndexStep group
      obtain ⟨⟨old,back⟩,-,change⟩ := (bind_eq_ok ..).mp change
      obtain ⟨m,-,change⟩ := (bind_eq_ok ..).mp change
      obtain ⟨⟨gs',sp'⟩,-,change⟩ := (bind_eq_ok ..).mp change
      cases Result.ok_injective change
      exact ⟨left,right.symm ▸ Inserts.refl⟩
    · iterate 5 obtain ⟨x,-,change⟩ := (bind_eq_ok ..).mp change
      obtain ⟨⟨g,y⟩,group,change⟩ := (bind_eq_ok ..).mp change
      obtain ⟨left,right⟩ := groupIndexStep group
      obtain ⟨⟨old,back⟩,-,change⟩ := (bind_eq_ok ..).mp change
      obtain ⟨m,-,change⟩ := (bind_eq_ok ..).mp change
      obtain ⟨⟨gs',sp'⟩,-,change⟩ := (bind_eq_ok ..).mp change
      obtain ⟨⟨fresh,u⟩,ins,change⟩ := (bind_eq_ok ..).mp change
      obtain ⟨newPlaces,-,change⟩ := (bind_eq_ok ..).mp change
      cases Result.ok_injective change
      rw [right] at ins
      exact ⟨left,.step .refl ins⟩
  exact ⟨⟨one,two,row,key,good,v,pos,read,ranges,added⟩,one.trans added.1,two.trans added.2⟩

def GroupRoom (groups : KeyGroups) :=
  PushRoom groups.val.length chunkBytes ∧ ∀ g ∈ groups.val, g.val.length ≤ 2^30 ∧ PushRoom g.val.length idBytes

theorem groupRoom {groups : KeyGroups} {kept : List Nat}
    (ne : ∀ l ∈ kdGs groups.val, l ≠ []) (perm : (kdGs groups.val).flatten.Perm kept)
    (len : kept.length ≤ 2^30) : GroupRoom groups := by
  have count : groups.val.length ≤ 2^30 := by simpa [kdGs] using (kd_groups_le ne perm).trans len
  refine ⟨pushRoom (keyed_vec_fits (by omega) (by decide)) (by decide),?_⟩
  intro g mem
  have sub : g.val.map (·.val) ∈ kdGs groups.val := List.mem_map.mpr ⟨g,mem,rfl⟩
  have le := (List.sublist_flatten_of_mem sub).length_le.trans (perm.length_eq.le.trans len)
  rw [List.length_map] at le
  exact ⟨le,pushRoom (keyed_vec_fits (by omega) (by decide)) (by decide)⟩

def KeyIndexPath (h : Heap) (rows : Slice Row) (vs : Slice Usize) (y : KeyedIndex) :=
  keyed_index h rows vs = ok y ∧ KeyedIndexFits y ∧ ∃ first groups spans,
    KeyTable.new = ok first ∧
    History (indexBody h rows vs) (IndexVisit h rows vs first) (indexStart first)
      (y.firsts,groups,y.next,y.places,y.place_index,spans) ∧
    IndexHistory first y.firsts ∧ IndexHistory first y.place_index ∧
    GroupRoom groups ∧ PushRoom y.next.val.length optUsizeBytes ∧
    PushRoom y.places.val.length pairBytes ∧ PushRoom spans.val.length optUsizeBytes ∧
    keyed_index_loop1 h rows vs groups spans 0#usize = ok y.groups ∧
    History (sortBody h rows vs spans) (SortVisit h rows vs spans) (groups,0#usize) y.groups

theorem keyIndexPath {nodes h rows vs rl y} (word : Usize.max = 2^64-1)
    (rep : RowsRep nodes h ((vs : Slice Usize).val.map (·.val)) (rows : Slice Row).val rl)
    (limit : vs.val.length ≤ 2^51) (len : rows.val.length ≤ 2^30)
    (last : ∀ r ∈ rl, KeyRangeLast r.2) (fit : KeyedIndexFits y)
    (call : keyed_index h rows vs = ok y) : KeyIndexPath h rows vs y := by
  refine ⟨call,fit,?_⟩
  unfold keyed_index at call
  obtain ⟨first,new,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨fs,groups,nx,places,pt,spans⟩,run,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨sorted,sort,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  obtain ⟨walk,one,two⟩ := buildKeyIndices rep limit run
  obtain ⟨empty,wf,slots⟩ := spec_at Bytes.table_new_slots_spec new
  obtain ⟨ks,H,sp,place⟩ := spec_at
    (kd_index_rows_spec h rows vs rl rep last (by omega) first empty wf slots) run
  have paid := (kd_keptUpto_length rl rows.val.length).trans len
  have count := (kd_groups_le H.ne H.perm).trans paid
  have left := H.chain.room.trans count
  have right := place.room.trans len
  have links := H.chain.len_next.le.trans count
  have positions := place.len.trans len
  have lengths := congrArg List.length sp
  simp only [List.length_map] at links positions lengths
  have spanCount := lengths.le.trans (H.chain.len_ks.le.trans count)
  have grouped := groupRoom H.ne H.perm paid
  refine ⟨first,groups,spans,new,walk,indexHistory word new one (left.trans (by decide)),
    indexHistory word new two (right.trans (by decide)),grouped,
    pushRoom (keyed_vec_fits (links.trans (by decide)) (by decide)) (by decide),
    pushRoom (keyed_vec_fits (positions.trans (by decide)) (by decide)) (by decide),
    pushRoom (keyed_vec_fits (spanCount.trans (by decide)) (by decide)) (by decide),sort,
    sortGroups (fun g mem => (grouped.2 g mem).1) sort⟩

end Lemma.Machine.GlobalBytes
