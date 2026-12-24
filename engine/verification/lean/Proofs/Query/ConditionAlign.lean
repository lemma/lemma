module
public import Proofs.Query.ConditionForward

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions InspectionMarks Lemma.Link.Lists

variable {ctx : eval.context.Ctx} {h : heap.Heap} {memo : outcome.Memo}
  {c : Ctx} {es : List Entry} {root p : outcome.Place} {π g : Place}
  {M : Type} {host : storage.Storage M} {state : M}
  {e : Entry} {i guard : Usize} {same : alloc.vec.Vec Bool}

def Aligned (P : Program) (es : List Entry) (g : Place) (flags : List Bool) :=
  ∀ j, j < flags.length → ∀ e, es[j]? = some e →
    (flags[j]? = some true ↔ ConditionAt P g e.place)

theorem Aligned.push {P : Program} {flags : List Bool} {b : Bool}
    (prior : Aligned P es g flags) (atRow : es[flags.length]? = some e)
    (bit : b = true ↔ ConditionAt P g e.place) : Aligned P es g (flags ++ [b]) := by
  intro j lt a get
  by_cases earlier : j < flags.length
  · rw [List.getElem?_append_left earlier]
    exact prior j earlier a get
  · have eq : j = flags.length := by simp at lt; omega
    subst j
    rw [atRow] at get
    cases get
    simpa using bit

theorem forwarded_flag (input : QueryInputs ctx h c memo es root π)
    (get : es[i.val]? = some e) (other : e.place ≠ g)
    (prior : Aligned c.prog es g same.val) (len : same.val.length = i.val)
    {out : Option outcome.Place}
    (form : Forwarded ctx.program.exprs.nodes.val h e.place e.reads out) :
    ∃ b : Bool, (match out with
       | none => ok false
       | some q => do let j ← entry memo q
                      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) same j) = ok b ∧
       (b = true ↔ ConditionAt c.prog g e.place) := by
  rw [ConditionAt.forwarding (input.total.1.2 _ _ get)]
  cases out with
  | none =>
    rcases form with off | empty
    · exact ⟨false,rfl,by simp [off,other]⟩
    · exact ⟨false,rfl,by simp [empty,other]⟩
  | some q =>
    obtain ⟨onRead,a,rs,place⟩ := form
    obtain ⟨j,row,lt,atRow,eq⟩ := read_earlier input.total.1 get (show a ∈ e.reads by simp [rs])
    obtain ⟨r,raw,atRaw⟩ := concrete input.wf.2.2.1 input.wf.1.1 input.memo atRow
      (q := q) (by rwa [eq])
    obtain ⟨k,found,index⟩ := locate input.memo.2.2
      (Lists.entries_nodup input.wf.2.2.1 input.wf.1.1 input.memo.1 input.total.1.1) raw atRaw
    have old : k.val < same.val.length := by omega
    have bit := prior k.val old row (by rwa [index])
    rw [List.getElem?_eq_getElem old,eq] at bit
    refine ⟨same.val[k.val],?_,by simpa [onRead,rs,other] using bit⟩
    simp only [entry,found,bind_ok,vec_index_ok (List.getElem?_eq_getElem old)]

theorem align_loop {i : Usize} {same : alloc.vec.Vec Bool}
    (input : QueryInputs ctx h c memo es root π)
    (pick : (es.map Entry.place)[guard.val]? = some g)
    (prior : Aligned c.prog es g same.val) (len : same.val.length = i.val)
    (limit : i.val ≤ es.length) {buf : cells.FrameBuffer M} (readable : MemberReads buf state) :
    ∃ dst : alloc.vec.Vec Bool, dst.val.length = es.length ∧ Aligned c.prog es g dst.val ∧
      flags_loop buf ctx.program ctx.annotations ctx.tables
        ctx.request h memo.entries memo.slots guard state same i = ok (.Ok dst,h,state) := by
  have count : memo.entries.val.length = es.length := input.memo.1.length_eq
  have entries := memo.entries.property
  have size := alloc.vec.Vec.len_val memo.entries
  simp only [alloc.vec.Vec.length] at size
  unfold flags_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < memo.entries.len
  case neg =>
    exact ⟨same,by scalar_tac,prior,by simp only [flags_loop.body,lt,↓reduceIte,bind_ok]⟩
  have inside : i.val < es.length := by scalar_tac
  obtain ⟨j,add,inc⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have succ : j.val = i.val + 1 := by scalar_tac
  obtain ⟨e,get⟩ : ∃ e, es[i.val]? = some e := ⟨_,List.getElem?_eq_getElem inside⟩
  have atPlace : (es.map Entry.place)[i.val]? = some e.place := by simp [get]
  have advance : ∀ b : Bool, (b = true ↔ ConditionAt c.prog g e.place) →
      ∃ s : alloc.vec.Vec Bool, same.push b = ok s ∧ Aligned c.prog es g s.val ∧
        s.val.length = j.val := by
    intro b bit
    obtain ⟨s,call,vals⟩ := gv_push_ok same b (by omega)
    exact ⟨s,call,by rw [vals]; exact prior.push (by rwa [len]) bit,by simp [vals,len,succ]⟩
  simp only [flags_loop.body,lt,↓reduceIte]
  by_cases eq : i = guard
  · have identity : e.place = g := by rw [eq,pick] at atPlace; exact (Option.some.inj atPlace).symm
    obtain ⟨s,push,aligned,sl⟩ := advance true (iff_of_true rfl (by rw [identity]; exact .here))
    obtain ⟨dst,full,correct,call⟩ := align_loop input pick aligned sl (by omega) readable
    refine ⟨dst,full,correct,?_⟩
    simp only [eq,↓reduceIte] at push add ⊢
    rw [push,bind_ok,add,bind_ok,bind_ok]
    exact call
  · have ne : e.place ≠ g := by
      intro hit
      rw [hit] at atPlace
      exact eq (UScalar.eq_of_val_eq ((List.Nodup.getElem?_inj
        (List.getElem?_eq_some_iff.mp atPlace).1 input.total.1.1).mp (atPlace.trans pick.symm)))
    obtain ⟨r,raw,rep⟩ := (Lemma.Machine.memoRep_get input.memo).2 i.val e get
    obtain ⟨out,run,form⟩ := next input get rep.1 readable
    obtain ⟨b,read,bit⟩ := forwarded_flag input get ne prior len form
    obtain ⟨s,push,aligned,sl⟩ := advance b bit
    obtain ⟨dst,full,correct,call⟩ := align_loop input pick aligned sl (by omega) readable
    refine ⟨dst,full,correct,?_⟩
    simp only [eq,↓reduceIte,vec_index_ok raw,bind_ok,run,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    cases out with
    | none =>
      change ok false = ok b at read
      rw [ok.injEq] at read
      subst b
      simp only [bind_ok,push,add]
      exact call
    | some q =>
      change (do let k ← entry memo q; alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) same k) = ok b at read
      dsimp only
      rw [read,bind_ok,push,bind_ok,add,bind_ok,bind_ok]
      exact call
termination_by es.length - i.val
decreasing_by all_goals omega

open PlanRoom

theorem flag_storage {m : Machine} {live : M → List Event → Prop} {prior : List Event} {stride : Usize}
    (input : QueryInputs ctx h c memo es root π)
    (pick : (es.map Entry.place)[guard.val]? = some g)
    (fresh : FreshHost Bool host m live stride) (width : m.bits = Usize.numBits)
    (room : es.length * stride.val < 2 ^ (m.bits - 1))
    (active : live state prior) (paid : Passed m prior) :
    ∃ dst : alloc.vec.Vec Bool, dst.val.length = es.length ∧ Aligned c.prog es g dst.val ∧
      ∃ (out : core.result.Result (alloc.vec.Vec Bool) storage.Stop) (next : M),
        flags (cells.FrameBuffer.Blanket host)
          (plan.premises.TableBuffer.Blanket _ host) ctx h memo guard state = ok (out,h,next) ∧
        PlanRoom.Supplied m live (prior ++ freshEvents es.length stride.val)
          (ok (out,next)) dst := by
  have len : memo.entries.len.val = es.length := input.memo.1.length_eq
  obtain ⟨s,status⟩ := supply_row fresh active paid width memo.entries.len (by rwa [len,← width])
  rw [len] at status
  obtain ⟨dst,size,aligned,call⟩ := align_loop (same := alloc.vec.Vec.new Bool) (i := 0#usize)
    input pick (by simp [Aligned,alloc.vec.Vec.new]) rfl (by simp) (MemberReads.checked host s)
  refine ⟨dst,size,aligned,?_⟩
  rcases status with ⟨first,here,pass⟩ | ⟨first,denied⟩
  · exact ⟨.Ok dst,s,by simp only [flags,first,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,call],s,.inl ⟨rfl,here,pass⟩⟩
  · exact ⟨.Err .Refused,s,by simp only [flags,first,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err],s,.inr ⟨rfl,denied⟩⟩

end Lemma.Ir.Execution.Conditions
