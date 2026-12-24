module
public import Proofs.Query.ConditionAlign

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks Lemma.Link.Lists

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root p : outcome.Place} {π g : Place}
  {M : Type} {host : storage.Storage M} {state : M}
  {e : Entry} {i guard : Usize} {same : alloc.vec.Vec Usize}


/-- The index identifies the last concrete place on a chain of forwarding
reads. No member, argument or bound position can forward it further. -/
def Anchor (P : Program) (es : List Entry) (x : Place) (id : Usize) :=
  ∃ g, (es.map Entry.place)[id.val]? = some g ∧ ConditionAt P g x ∧
    ∀ q, ConditionAt P q g → q = g

def Rooted (P : Program) (es : List Entry) (ids : List Usize) :=
  ∀ j, j < ids.length → ∀ e, es[j]? = some e →
    ∃ k, ids[j]? = some k ∧ Anchor P es e.place k

theorem Rooted.push {P : Program} {ids : List Usize} {k : Usize}
    (prior : Rooted P es ids) (atRow : es[ids.length]? = some e)
    (bit : Anchor P es e.place k) : Rooted P es (ids ++ [k]) := by
  intro j lt a get
  by_cases earlier : j < ids.length
  · rw [List.getElem?_append_left earlier]
    exact prior j earlier a get
  · have eq : j = ids.length := by simp at lt; omega
    subst j
    rw [atRow] at get
    cases get
    exact ⟨k,by simp,bit⟩

theorem anchor_read (input : QueryInputs ctx h c memo es root π)
    (get : es[i.val]? = some e)
    (prior : Rooted c.prog es same.val) (len : same.val.length = i.val)
    {out : Option outcome.Place}
    (form : Forwarded ctx.program.exprs.nodes.val h e.place e.reads out) :
    ∃ b : Usize, (match out with
       | none => ok i
       | some q => do let j ← entry memo q
                      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) same j) = ok b ∧
       Anchor c.prog es e.place b := by
  have step := input.total.1.2 _ _ get
  cases out with
  | none =>
    refine ⟨i,rfl,e.place,by simp [get],.here,?_⟩
    intro q reaches
    rw [ConditionAt.forwarding step] at reaches
    rcases reaches with equal | ⟨onRead,a,ha,_⟩
    · exact equal.symm
    rcases form with off | noReads
    · rw [off] at onRead
      contradiction
    · rw [noReads] at ha
      contradiction
  | some q =>
    obtain ⟨onRead,a,rs,place⟩ := form
    obtain ⟨j,row,lt,atRow,eq⟩ := read_earlier input.total.1 get (show a ∈ e.reads by simp [rs])
    obtain ⟨r,raw,atRaw⟩ := concrete input.wf.2.2.1 input.wf.1.1 input.memo atRow
      (q := q) (by rwa [eq])
    obtain ⟨k,found,index⟩ := locate input.memo.2.2
      (Lists.entries_nodup input.wf.2.2.1 input.wf.1.1 input.memo.1 input.total.1.1) raw atRaw
    have old : k.val < same.val.length := by omega

    obtain ⟨b,read,g,atGuard,fromChild,terminal⟩ := prior k.val old row (by rwa [index])
    refine ⟨b,?_,g,atGuard,?_,terminal⟩
    · simp only [entry,found,bind_ok,vec_index_ok read]
    · rw [ConditionAt.forwarding step]
      exact .inr ⟨onRead,a,by simp [rs],by rwa [← eq]⟩

theorem anchors_complete {i : Usize} {same : alloc.vec.Vec Usize}
    (input : QueryInputs ctx h c memo es root π)
    (prior : Rooted c.prog es same.val) (len : same.val.length = i.val)
    (limit : i.val ≤ es.length) {buf : cells.FrameBuffer M} (readable : MemberReads buf state) :
    ∃ dst : alloc.vec.Vec Usize, dst.val.length = es.length ∧ Rooted c.prog es dst.val ∧
      anchors_loop buf ctx.program ctx.annotations ctx.tables
        ctx.request h memo.entries memo.slots state same i = ok (.Ok dst,h,state) := by
  have count : memo.entries.val.length = es.length := input.memo.1.length_eq
  have entries := memo.entries.property
  have size := alloc.vec.Vec.len_val memo.entries
  simp only [alloc.vec.Vec.length] at size
  unfold anchors_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < memo.entries.len
  case neg =>
    exact ⟨same,by scalar_tac,prior,by simp only [anchors_loop.body,lt,↓reduceIte,bind_ok]⟩
  have inside : i.val < es.length := by scalar_tac
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  obtain ⟨e,get⟩ : ∃ e, es[i.val]? = some e := ⟨_,List.getElem?_eq_getElem inside⟩
  have advance : ∀ b : Usize, Anchor c.prog es e.place b →
      ∃ s : alloc.vec.Vec Usize, same.push b = ok s ∧ Rooted c.prog es s.val ∧
        s.val.length = j.val := by
    intro b bit
    obtain ⟨s,call,vals⟩ := gv_push_ok same b (by omega)
    exact ⟨s,call,by rw [vals]; exact prior.push (by rwa [len]) bit,by simp [vals,len,succ]⟩
  simp only [anchors_loop.body,lt,↓reduceIte]
  obtain ⟨r,raw,rep⟩ := (Lemma.Machine.memoRep_get input.memo).2 i.val e get
  obtain ⟨out,run,form⟩ := next input get rep.1 readable
  obtain ⟨b,read,bit⟩ := anchor_read input get prior len form
  obtain ⟨s,push,aligned,sl⟩ := advance b bit
  obtain ⟨dst,full,correct,call⟩ := anchors_complete input aligned sl (by omega) readable
  refine ⟨dst,full,correct,?_⟩
  simp only [vec_index_ok raw,bind_ok,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  cases out with
  | none =>
    change ok i = ok b at read
    rw [ok.injEq] at read
    subst b
    simp only [bind_ok,push,add]
    exact call
  | some q =>
    change (do let k ← entry memo q; alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) same k) = ok b at read
    dsimp only
    rw [read,bind_ok,push,bind_ok,add,bind_ok,bind_ok]
    exact call
termination_by es.length - i.val
decreasing_by omega

open PlanRoom

theorem anchor_storage {m : Machine} {live : M → List Event → Prop} {prior : List Event} {stride : Usize}
    (input : QueryInputs ctx h c memo es root π)
    (fresh : FreshHost Usize host m live stride) (width : m.bits = Usize.numBits)
    (room : es.length * stride.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    ∃ dst : alloc.vec.Vec Usize, dst.val.length = es.length ∧ Rooted c.prog es dst.val ∧
      ∃ (out : core.result.Result (alloc.vec.Vec Usize) storage.Stop) (next : M),
        anchors (cells.FrameBuffer.Blanket host)
          (plan.premises.TableBuffer.Blanket _ host) ctx h memo state = ok (out,h,next) ∧
        PlanRoom.Supplied m live (prior ++ freshEvents es.length stride.val)
          (ok (out,next)) dst := by
  have len : memo.entries.len.val = es.length := input.memo.1.length_eq
  obtain ⟨s,status⟩ := supply_row fresh active paid width memo.entries.len (by rwa [len,← width])
  rw [len] at status
  obtain ⟨dst,size,aligned,call⟩ := anchors_complete (same := alloc.vec.Vec.new Usize) (i := 0#usize)
    input (by simp [Rooted,alloc.vec.Vec.new]) rfl (by simp) (MemberReads.checked host s)
  refine ⟨dst,size,aligned,?_⟩
  rcases status with ⟨first,here,pass⟩ | ⟨first,denied⟩
  · exact ⟨.Ok dst,s,by simp only [anchors,first,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,call],s,.inl ⟨rfl,here,pass⟩⟩
  · exact ⟨.Err .Refused,s,by simp only [anchors,first,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],s,.inr ⟨rfl,denied⟩⟩

end Lemma.Ir.Execution.Conditions
