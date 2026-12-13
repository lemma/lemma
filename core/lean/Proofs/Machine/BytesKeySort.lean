module
public import Proofs.Machine.BytesKeyOrder

/-! A range group keeps its original members while starts, order and the
replacement are built. Both sweep_group and keyed_index read one start
per member. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.keyed Lemma.eval.heap

namespace Lemma.Machine.GlobalBytes

abbrev startBody (h : Heap) (rows : Slice Row) (vs members : Slice Usize) (p : Usize)
    (z : RawCursor Usize) := sweep_group_loop0.body h rows vs members p z.1 z.2

def GroupOrder (h : Heap) (rows : Slice Row) (vs members : Slice Usize) (p : Usize)
    (starts order : alloc.vec.Vec Usize) :=
  CountedPushPath (startBody h rows vs members p) members.val.length idBytes
    (alloc.vec.Vec.new _) starts ∧ OrderPath h false starts.deref order ∧
  order.val.length = members.val.length

theorem groupOrder {h rows vs members p starts order} (cap : members.val.length ≤ 2^30)
    (build : sweep_group_loop0 h rows vs members p (alloc.vec.Vec.new _) 0#usize = ok starts)
    (sort : eval.orders.sorted_positions h false starts.deref = ok order) :
    GroupOrder h rows vs members p starts order := by
  have trace : CountedPushPath (startBody h rows vs members p) members.val.length idBytes
      (alloc.vec.Vec.new _) starts := by
    refine pushPathOf (by simpa) (by decide) build ?_
    intro u i r body
    dsimp only [startBody,sweep_group_loop0.body] at body
    split at body
    · iterate 4 obtain ⟨x,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨kind,id⟩,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
    cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩
  have n : starts.deref.val.length = members.val.length := by simpa using trace.2.1
  have path := orderPath (n.le.trans cap) sort
  refine ⟨trace,path,?_⟩
  obtain ⟨-,first,-,-,eq⟩ := path
  exact eq.trans n

abbrev sortedBody (members order : alloc.vec.Vec Usize) (z : RawCursor Usize) :=
  keyed_index_loop1_loop1.body members order z.1 z.2
abbrev sortBody (h : Heap) (rows : Slice Row) (vs : Slice Usize) (spans : alloc.vec.Vec (Option Usize))
    (z : RawCursor (alloc.vec.Vec Usize)) := keyed_index_loop1.body h rows vs spans z.1 z.2

def SortVisit (h : Heap) (rows : Slice Row) (vs : Slice Usize) (spans : alloc.vec.Vec (Option Usize))
    (z : RawCursor (alloc.vec.Vec Usize))
    (r : ControlFlow (RawCursor (alloc.vec.Vec Usize)) (alloc.vec.Vec (alloc.vec.Vec Usize))) :=
  match r with
  | .done _ => True
  | .cont (w,_) => (spans.val[z.2.val]? = some none ∧ w = z.1) ∨
    ∃ p members starts order sorted, spans.val[z.2.val]? = some (some p) ∧
      z.1.val[z.2.val]? = some members ∧ GraphRoom members.val.length idBytes ∧
      GroupOrder h rows vs members.deref p starts order ∧
      CountedPushPath (sortedBody members order) order.val.length idBytes (alloc.vec.Vec.new _) sorted ∧
      w = z.1.set z.2 sorted

theorem sortGroups {h rows vs groups spans out}
    (cap : ∀ g ∈ groups.val, g.val.length ≤ 2^30)
    (run : keyed_index_loop1 h rows vs groups spans 0#usize = ok out) :
    History (sortBody h rows vs spans) (SortVisit h rows vs spans) (groups,0#usize) out := by
  refine (historyOfCall (fun z : RawCursor (alloc.vec.Vec Usize) =>
    ∀ k : Nat, z.2.val ≤ k → z.1.val[k]? = groups.val[k]?) (fun _ => True)
    (body := sortBody h rows vs spans) (work := SortVisit h rows vs spans)
    run (fun _ _ => rfl) ?_).1
  rintro ⟨v,i⟩ untouched r body
  dsimp only at untouched
  dsimp only [sortBody,keyed_index_loop1.body] at body
  split at body
  case isFalse => cases Result.ok_injective body; exact ⟨trivial,trivial⟩
  obtain ⟨o,idx,body⟩ := (bind_eq_ok ..).mp body
  have pos := QueryCanon.vec_index_eq_ok idx
  cases o with
  | none =>
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have step := (usize_add_eq_ok.mp inc).2
    exact ⟨.inl ⟨pos,rfl⟩,fun k le => untouched k (by dsimp only at le; omega)⟩
  | some p =>
    obtain ⟨members,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨starts,build,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨order,sort,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨sorted,make,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨old,back⟩,edit,body⟩ := (bind_eq_ok ..).mp body
    rw [alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize] at edit
    obtain ⟨x,-,edit⟩ := (bind_eq_ok ..).mp edit
    cases Result.ok_injective edit
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have step : j.val = i.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
    have found := QueryCanon.vec_index_eq_ok get
    have size := cap members (List.mem_of_getElem? ((untouched i.val le_rfl).symm.trans found))
    have same : keyed_index_loop1_loop0 h rows vs p members =
        sweep_group_loop0 h rows vs members.deref p := by
      unfold keyed_index_loop1_loop0 sweep_group_loop0
      have read (k : Usize) : members.index_usize k = members.deref.index_usize k := by
        simp [alloc.vec.Vec.index_usize,Slice.index_usize]
        cases members.val[k.val]? <;> rfl
      have len : members.len = members.deref.len := by simp [alloc.vec.Vec.len,Slice.len]
      simp only [keyed_index_loop1_loop0.body,sweep_group_loop0.body,alloc.vec.Vec.index_slice_index,
        read,len]
    rw [same] at build
    have paid := groupOrder (by simpa using size) build sort
    refine ⟨.inr ⟨p,members,starts,order,sorted,pos,found,rawRoom size (by decide),paid,
      pushPathOf (by simp [paid.2.2]; exact size) (by decide) make ?_,rfl⟩,?_⟩
    · intro u k t eq
      dsimp only [sortedBody,keyed_index_loop1_loop1.body] at eq
      split at eq
      · iterate 2 obtain ⟨id,-,eq⟩ := (bind_eq_ok ..).mp eq
        obtain ⟨y,push,eq⟩ := (bind_eq_ok ..).mp eq
        obtain ⟨l,add,eq⟩ := (bind_eq_ok ..).mp eq
        cases Result.ok_injective eq
        exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp add).2,_,push⟩
      cases Result.ok_injective eq
      exact ⟨by scalar_tac,rfl⟩
    intro k le
    dsimp only at le ⊢
    rw [alloc.vec.Vec.set_val_eq,List.getElem?_set_ne (by omega)]
    exact untouched k (by omega)

end Lemma.Machine.GlobalBytes
