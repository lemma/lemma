module
public import Proofs.Plan.SearchParts
public import Proofs.Table.AppsInv

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec Encode TableSpec Lemma.Bytes eval.context

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word entry app : Usize} {g : SearchGrowth}

def visitEvents (g : SearchGrowth) (word entry app : Usize) (s : ApplicationSearch)
    (d : Usize) (node : ir.program.Node) : List Event :=
  (match appName node with
  | none => []
  | some label => g.record entry.val word.val app.val s.table.entries.val.length
      s.table.slots.val.length (grownSlots s.table.slots.val.length)
      (okOpt (s.table.position (d,label,0#usize))).join.isSome) ++
  g.pushes word.val s.stack.items.val.length s.stack.top.val (partsOutside node).length

def VisitReady (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word entry app : Usize) (g : SearchGrowth)
    (prior : List Event) (s : ApplicationSearch) (d : Usize) (node : ir.program.Node) : Prop :=
  match appName node with
  | none => PartsReady host m live word g node (partsOutside node).length s.stack prior
  | some label =>
    let key := (d,label,0#usize)
    RecordReady host m live word entry app g prior s.table s.applications key ∧
    PartsReady host m live word g node (partsOutside node).length s.stack
      (prior ++ g.record entry.val word.val app.val s.table.entries.val.length
        s.table.slots.val.length (grownSlots s.table.slots.val.length)
        (okOpt (s.table.position key)).join.isSome)

private theorem visit_eq (buf : SearchBuffer M) (s : ApplicationSearch)
    (nodes : Slice ir.program.Node) (d : Usize) (owner : Option Usize) (id : Usize)
    (node : ir.program.Node) (count : Usize) (h : M) (read : nodes.val[id.val]? = some node)
    (len : outside_len node = ok count) :
    s.visit buf nodes d owner id h = (do
      match appName node with
      | none =>
        let (r,t,next) ← ApplicationSearch.push_parts buf s.stack node count h
        ok (r,{s with stack := t},next)
      | some label =>
        let (r,next,table,apps) ← buf.record h s.table s.applications (d,label,0#usize) ⟨owner,id⟩
        match r with
        | .Ok () =>
          let (r,t,last) ← ApplicationSearch.push_parts buf s.stack node count next
          ok (r,{s with table, applications := apps, stack := t},last)
        | .Err reason => ok (.Err reason,{s with table, applications := apps},next)) := by
  unfold ApplicationSearch.visit
  rw [slice_index_ok read, bind_ok]
  cases node <;> simp only [bind_ok,len,appName]
  congr 1
  funext ⟨r,next,t,v⟩
  cases r <;> simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- Name insertion precedes the pushes. Either can refuse without consuming
any later grant or exposing a partial application table. -/
theorem search_visit (physical : SearchPlatform host m live word)
    (here : live state prior) (passed : Passed m prior)
    {s out : ApplicationSearch} {nodes : Slice ir.program.Node} {d id : Usize}
    {owner : Option Usize} {node : ir.program.Node}
    (observed : VisitReady host m live word entry app g prior s d node)
    (read : nodes.val[id.val]? = some node)
    (aligned : s.table.entries.val.length = s.applications.val.length)
    (active : StackOk s.stack) (small : (partsOutside node).length < Usize.max)
    (room : s.stack.top.val + (partsOutside node).length ≤ Usize.max)
    (ordinary : s.visit directSearch nodes d owner id () = ok (.Ok (),out,())) :
    SearchResult m live (prior ++ visitEvents g word entry app s d node) out
      (s.visit (SearchBuffer.Blanket host) nodes d owner id state) := by
  obtain ⟨parts,len,view⟩ := outside_view node small
  have count : (alloc.vec.Vec.len parts).val = (partsOutside node).length := by
    rw [← view, ids,List.length_map,alloc.vec.Vec.len_val]
  obtain ⟨stack,run,pushes⟩ :=
    search_parts physical g s.stack node parts (alloc.vec.Vec.len parts) view active
      (by rw [alloc.vec.Vec.len_val]) (by rw [count]; exact room)
  rw [count] at pushes
  unfold VisitReady at observed
  rw [visit_eq _ _ _ _ _ _ _ _ _ read len] at ordinary ⊢
  unfold visitEvents
  cases named : appName node with
  | none =>
    rw [named] at ordinary
    rw [named] at observed
    obtain ⟨next,result⟩ := pushes here passed observed
    simp only [run,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at ordinary
    rw [← ordinary.2.1,List.nil_append]
    rcases result with ⟨call,h,p⟩ | ⟨reason,t,call,stop⟩
    · exact ⟨next,.inl ⟨by simp [call,uncurry],h,p⟩⟩
    · exact ⟨next,.inr ⟨reason,{s with stack := t},by simp [call,uncurry],stop⟩⟩
  | some label =>
    rw [named] at ordinary
    obtain ⟨⟨r,⟨⟩,table,apps⟩,record,rest⟩ := (bind_eq_ok ..).mp ordinary
    cases r with
    | Err reason => simp [uncurry] at rest
    | Ok u =>
      cases u
      rw [← List.append_assoc]
      rw [named] at observed
      obtain ⟨entries,children⟩ := observed
      obtain ⟨inter,h⟩ := search_record physical here passed entries aligned record
      change (Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextSearchBuffer.record ..) = _ at record
      simp only [SearchBuffer.Blanket]
      rcases h with ⟨call,alive,pass⟩ | ⟨reason,t,v,call,stop⟩
      · obtain ⟨next,result⟩ := pushes alive pass children
        simp only [run,bind_ok,uncurry,ok.injEq,Prod.mk.injEq] at rest
        rw [← rest.2.1]
        rcases result with ⟨push,h,p⟩ | ⟨reason,t,push,stop⟩
        · exact ⟨next,.inl ⟨by simp [call,push,uncurry],h,p⟩⟩
        · exact ⟨next,.inr ⟨reason,⟨table,apps,s.seen,t⟩,by simp [call,push,uncurry],stop⟩⟩
      · exact ⟨inter,.inr ⟨reason,{s with table := t, applications := v},
          by simp [call,uncurry],stop.extend _⟩⟩

end Lemma.Link.PlanRoom
