module
public import Proofs.Machine.BytesRawThunks

/-! The first pass drops each complete item even when a later one
suspends. The second pass starts again at zero with two fresh vectors. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.given Lemma.Ir

namespace Lemma.Machine.GlobalBytes

abbrev FirstCursor := eval.heap.Heap × Usize
abbrev ItemResult := eval.heap.Heap × ReadVec × OutcomeVec

abbrev firstBody (ctx : eval.context.Ctx) (m : eval.outcome.Memo) (sup : Sup)
    (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize) (z : FirstCursor) :=
  reads_top_loop0.body ctx.program ctx.annotations ctx.tables ctx.request.values ctx.request.entries
    ctx.request.first m sup.frame sup.instance sup.definition sup.label e items e z.1 z.2

abbrev secondBody (ctx : eval.context.Ctx) (m : eval.outcome.Memo) (sup : Sup)
    (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize) (z : SupplyCursor) :=
  reads_top_loop0_loop0.body ctx.program ctx.annotations ctx.tables ctx.request.values ctx.request.entries
    ctx.request.first m sup.frame sup.instance sup.definition sup.label e items e z.1 z.2.1 z.2.2.1 z.2.2.2

def SecondWrites (ctx : eval.context.Ctx) (m : eval.outcome.Memo) (sup : Sup)
    (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize) (xs : List ReqVal)
    (z : SupplyCursor) (r : ControlFlow SupplyCursor ItemResult) : Prop :=
  let i := z.2.2.2.val
  SupplyRoom z (ReqVal.costs (xs.take i)) ∧ i ≤ items.val.length ∧
  match r with
  | .done y => i = items.val.length ∧ y = (z.1,z.2.1,z.2.2.1)
  | .cont (h1,w,os,j) => ∃ u x v o, items.val[i]? = some u ∧ xs[i]? = some x ∧
      ElementRaw ctx z.1 m sup e u x.cost (.Done v o) h1 ∧ Appended z.2.1 v w ∧
      z.2.2.1.push o = ok os ∧ j.val = i+1

def SecondRaw (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo) (sup : Sup)
    (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize) (xs : List ReqVal) (y : ItemResult) :=
  History (secondBody ctx m sup e items) (SecondWrites ctx m sup e items xs)
    (h,alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize) y ∧
  y.2.1.val.length ≤ ReqVal.costs xs ∧ y.2.2.val.length = items.val.length ∧
  GraphRoom y.2.1.val.length placeBytes ∧ GraphRoom y.2.2.val.length outcomeBytes ∧
  FirstSt ctx h xs xs.length y.1

def FirstWrites (ctx : eval.context.Ctx) (m : eval.outcome.Memo) (sup : Sup)
    (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize) (xs : List ReqVal)
    (z : FirstCursor) (r : ControlFlow FirstCursor SupplyResult) : Prop :=
  z.2.val ≤ items.val.length ∧
  if z.2.val < items.val.length then
    ∃ u x s h1, items.val[z.2.val]? = some u ∧ xs[z.2.val]? = some x ∧
      ElementRaw ctx z.1 m sup e u x.cost s h1 ∧
      match s with
      | .Need q _ => r = .done (.Need q z.2,h1)
      | .Done .. => ∃ j, r = .cont (h1,j) ∧ j.val = z.2.val+1
  else ∃ y, SecondRaw ctx z.1 m sup e items xs y ∧ gvrListFin y.1 y.2.1 y.2.2 = ok r ∧
    ∃ out, r = .done out ∧ ListFinish y.1 y.2.2 out

def ListRaw (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo) (sup : Sup)
    (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize) (y : SupplyResult) :=
  ∃ xs, List.Forall₂ (ReqValRep ctx.request.values.val h) (ids items) xs ∧
    (ReqVal.list xs).cost + 64 ≤ 2^32 ∧ items.val.length ≤ 2^30 ∧
    History (firstBody ctx m sup e items) (FirstWrites ctx m sup e items xs) (h,0#usize) y

/-- Each pass pays from the same sequence of request positions. -/
def ItemProof (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo) (sup : Sup)
    (e : ir.syntax.Elem) (items : alloc.vec.Vec Usize) (xs : List ReqVal) :=
  ∀ base k heap u s hv, FirstSt ctx h xs xs.length base → FirstSt ctx base xs k heap →
    items.val[k]? = some u → reads_elem ctx heap m sup e u = ok (s,hv) →
    ∃ x, xs[k]? = some x ∧ ElementRaw ctx heap m sup e u x.cost s hv ∧ FirstSt ctx base xs (k+1) hv

variable {ctx : eval.context.Ctx} {h : eval.heap.Heap} {m : eval.outcome.Memo}
  {f i d lb : Usize} {e : ir.syntax.Elem} {items : alloc.vec.Vec Usize} {xs : List ReqVal}

theorem secondRaw {base y} (item : ItemProof ctx h m (gvrSup f i d lb e) e items xs)
    (mid : FirstSt ctx h xs xs.length base) (count : items.val.length = xs.length)
    (cap : ReqVal.costs xs ≤ 2^32) (size : items.val.length ≤ 2^30)
    (call : reads_top_loop0_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
      ctx.request.entries ctx.request.first base m f i d lb e items e (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) 0#usize = ok y) : SecondRaw ctx base m (gvrSup f i d lb e) e items xs y := by
  refine historyOfCall (fun z : SupplyCursor => FirstSt ctx base xs z.2.2.2.val z.1 ∧
    z.2.2.2.val ≤ items.val.length ∧ z.2.1.val.length ≤ ReqVal.costs (xs.take z.2.2.2.val) ∧
    z.2.2.1.val.length = z.2.2.2.val)
    (fun t => t.2.1.val.length ≤ ReqVal.costs xs ∧ t.2.2.val.length = items.val.length ∧
      GraphRoom t.2.1.val.length placeBytes ∧ GraphRoom t.2.2.val.length outcomeBytes ∧
      FirstSt ctx base xs xs.length t.1)
    call ⟨⟨heapExtends_refl _,mid.2.1,mid.2.2.1,by simp [ReqVal.costs]⟩,by simp⟩ ?_
  rintro ⟨heap,v,os,j⟩ ⟨st,le,len,eq⟩ r body
  dsimp only at st le len eq
  have total := len.trans ((gvr_costs_take_le xs _).trans cap)
  have room := requestRoom total (show placeBytes ≤ 40 by decide)
  have out := rawRoom (eq.le.trans (le.trans size)) (show outcomeBytes ≤ 16 by decide)
  dsimp only [secondBody,reads_top_loop0_loop0.body,gvrSup] at body
  split at body
  · have lt : j.val < items.val.length := by scalar_tac
    obtain ⟨u,slot,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨s,hv⟩,step,body⟩ := (bind_eq_ok ..).mp body
    have pos := QueryCanon.vec_index_eq_ok slot
    obtain ⟨x,hx,raw,next⟩ := item base j.val heap u s hv mid st pos step
    cases s with
    | Need => simp [uncurry,eval.given.split] at body
    | Done a o =>
      simp only [uncurry,eval.given.split,bind_ok] at body
      obtain ⟨w,copy,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨os1,push,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j1,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have stepLen := (raw.2.1 a o rfl).1
      have add := gvr_costs_take_succ hx
      have bound := gvr_costs_take_le xs (j.val+1)
      rw [gvr_top_loop_eq] at copy
      have work := appended (by omega) copy
      have succ : j1.val = j.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
      refine ⟨⟨⟨len,eq,room,out⟩,le,u,x,a,o,pos,hx,raw,work,push,succ⟩,?_⟩
      simp only [succ,work.2.1,Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
      exact ⟨next,lt,by omega,by omega⟩
  · cases Result.ok_injective body
    have last : j.val = items.val.length := by scalar_tac
    have endEq := eq.trans last
    rw [last,count,List.take_length] at len
    refine ⟨⟨⟨?_,eq,room,out⟩,le,last,rfl⟩,len,endEq,room,out,by rwa [← count,← last]⟩
    simpa [last,count] using len

theorem listRaw (H : AmHyps) {c : Ctx} {L : Limits} {es : List Entry} {Φ : Frame}
    {l : Nat} {E : Elem} {y : SupplyResult}
    (env : StepEnvCore ctx h c L m es) (pd : PendingOk c (Memo.ofEntries es))
    (sz : SizeNodes ctx c) (mem : ∃ D md, c.prog.definitions[Φ.instance.definition]? = some D ∧
      D.member l = some md)
    (rep : SupRep ctx.program.exprs.nodes.val h (gvrSup f i d lb e) Φ Φ.instance l (.list E))
    (el : ElemRep e E) (dim : GvDimElem E)
    (hit : List.Forall₂ (ReqValRep ctx.request.values.val h) (ids items) xs)
    (cap : (ReqVal.list xs).cost + 64 ≤ 2^32) (named : (ReqVal.list xs).Named)
    (room : h.cells.val.length + 2*(ReqVal.list xs).cost + 8 < Usize.max) (small : CellsSmall h)
    (space : TypeSpace (gvrSup f i d lb e).ty) (cells : h.cells.val.length + 2*(ReqVal.list xs).cost ≤ visitCells)
    (post : DoneStorage y.1 y.2)
    (call : reads_top_loop0 ctx.program ctx.annotations ctx.tables ctx.request.values
      ctx.request.entries ctx.request.first h m f i d lb e items e 0#usize = ok y) :
    ListRaw ctx h m (gvrSup f i d lb e) e items y := by
  have count : items.val.length = xs.length := by simpa [ids] using hit.length_eq
  have low := gvr_costs_ge xs
  have cost := gvr_list_cost (xs := xs)
  have size : items.val.length ≤ 2^30 := by omega
  have item : ItemProof ctx h m (gvrSup f i d lb e) e items xs := by
    intro base k heap u s hv prev st pos step
    obtain ⟨ext,wf,small1,len⟩ := st
    obtain ⟨before,-,-,start⟩ := prev
    rw [List.take_length] at start
    have sub := heapExtends_trans before ext
    have rel := given_forall₂_getElem? hit k
    have slot : (ids items)[k]? = some u.val := by simp [ids,pos]
    rw [slot] at rel
    cases hx : xs[k]? with
    | none => rw [hx] at rel; exact rel.elim
    | some x =>
      rw [hx] at rel
      have add := gvr_costs_take_succ hx
      have bound := gvr_costs_take_le xs (k+1)
      have good : x.Named := by cases named with | list all => exact all x (List.mem_of_getElem? hx)
      obtain ⟨raw,ext1,wf1,small2,len1,-⟩ := elementRaw H (gvr_stepEnv_ext env sub wf) pd sz mem
        (gvr_supRep_ext sub rep) el (gv_reqValRep_ext sub rel) dim (by omega) good (by omega) small1 space (by omega) step
      exact ⟨x,rfl,raw,heapExtends_trans ext ext1,wf1,small2,by omega⟩
  have init : FirstSt ctx h xs xs.length h :=
    ⟨heapExtends_refl _,env.2.1.2.2.1,small,Nat.le_add_right _ _⟩
  refine ⟨xs,hit,cap,size,(historyOfCall (fun z : FirstCursor => z.2.val ≤ items.val.length ∧
    FirstSt ctx h xs z.2.val z.1 ∧ loop (firstBody ctx m (gvrSup f i d lb e) e items) z = ok y) (fun _ => True) (work := FirstWrites ctx m (gvrSup f i d lb e) e items xs)
    call ⟨by simp,⟨heapExtends_refl _,env.2.1.2.2.1,small,by simp [ReqVal.costs]⟩,call⟩ ?_).1⟩
  rintro ⟨heap,j⟩ ⟨le,st,tail⟩ r body
  change firstBody ctx m (gvrSup f i d lb e) e items (heap,j) = ok r at body
  rw [Cursor.cursor_loop_eq,body,bind_ok] at tail
  dsimp only at le st
  dsimp only [firstBody,reads_top_loop0.body,gvrSup] at body
  dsimp only [FirstWrites]
  split at body
  · have lt : j.val < items.val.length := by scalar_tac
    rw [ite_eq_left lt]
    obtain ⟨u,slot,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨s,hv⟩,step,body⟩ := (bind_eq_ok ..).mp body
    have pos := QueryCanon.vec_index_eq_ok slot
    obtain ⟨x,hx,raw,next⟩ := item h j.val heap u s hv init st pos step
    cases s with
    | Need =>
      simp only [uncurry,eval.given.split,bind_ok] at body
      cases Result.ok_injective body
      exact ⟨⟨le,u,x,_,hv,pos,hx,raw,rfl⟩,True.intro⟩
    | Done =>
      simp only [uncurry,eval.given.split,bind_ok] at body
      obtain ⟨k,inc,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      have succ : k.val = j.val+1 := by simpa using (usize_add_eq_ok.mp inc).2
      refine ⟨⟨le,u,x,_,hv,pos,hx,raw,k,rfl,succ⟩,?_⟩
      simp only [succ]
      exact ⟨lt,next,tail⟩
  · have last : j.val = items.val.length := by scalar_tac
    rw [ite_eq_right (by omega)]
    rw [last,count] at st
    obtain ⟨⟨h1,v,os⟩,second,body⟩ := (bind_eq_ok ..).mp body
    have work := secondRaw item st count (by omega) size second
    change gvrListFin h1 v os = ok r at body
    have endState := work.2.2.2.2.2
    have len := endState.2.2.2
    have beginLen := st.2.2.2
    simp only [List.take_length] at len beginLen
    have stop : r = .done y := by
      unfold gvrListFin at body
      obtain ⟨⟨strict,h2⟩,-,body⟩ := (bind_eq_ok ..).mp body
      simp only [Std.uncurry_apply_pair] at body
      cases strict with
      | Violation => cases Result.ok_injective body; cases Result.ok_injective tail; rfl
      | Values =>
        obtain ⟨⟨h3,ts⟩,-,body⟩ := (bind_eq_ok ..).mp body
        obtain ⟨⟨val,h4⟩,-,body⟩ := (bind_eq_ok ..).mp body
        cases Result.ok_injective body
        cases Result.ok_injective tail
        rfl
    subst r
    have fin := listFinish (work.2.2.1.le.trans size) (Encode.usize_max_64 env.2.2.1.1.1)
      endState.2.1 endState.2.2.1 (by dsimp only; omega) post body
    exact ⟨⟨le,_,work,body,y,rfl,fin⟩,trivial⟩

end Lemma.Machine.GlobalBytes
