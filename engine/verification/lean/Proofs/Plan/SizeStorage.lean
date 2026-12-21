module
public import Proofs.Plan.ExpressionStorage
public import Specification.Link.Answering
public import Proofs.Encode.New

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Ir.Execution

namespace Lemma.Link.PlanRoom

open HeapSpec Encode ir.program eval.context

variable {M : Type} {host : eval.storage.Storage M} {m : Machine}
  {live : M → List Event → Prop} {state : M} {prior : List Event}
  {word node : Usize} {g : Growth}

/-- Replay the declaration order on the ordinary table, independently of
allocator decisions. An existing id consumes no part of the history. -/
noncomputable def sizeTrace (g : Growth) (node word : Usize) (e : Exprs) :
    List (Usize × Usize) → Option (Exprs × List Event)
  | [] => some (e,[])
  | (measure,unitName) :: tail => do
    let a := Node.SizeOf measure unitName
    let (_,e') ← okOpt (e.intern a)
    let (out,rest) ← sizeTrace g node word e' tail
    return (out,internEvents g node word e a ++ rest)

private theorem reindex_nodes (e : Exprs) (slots : alloc.vec.Vec Usize) (i : Usize)
    {nodes out} (call : e.reindex_loop slots i = ok (nodes,out)) : nodes = e.nodes := by
  unfold Exprs.reindex_loop at call
  rw [loop.eq_def] at call
  by_cases active : i < e.nodes.len
  · simp only [Exprs.reindex_loop.body,active,ite_true] at call
    obtain ⟨stepResult,step,rest⟩ := (bind_eq_ok ..).mp call
    obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨next,inc,step⟩ := (bind_eq_ok ..).mp step
    obtain ⟨⟨_,back⟩,_,eq⟩ := (bind_eq_ok ..).mp step
    have := ok_injective eq
    subst stepResult
    exact reindex_nodes e (back next) next rest
  · simp only [Exprs.reindex_loop.body,active,ite_false,bind_ok,ok.injEq] at call
    exact (Prod.mk.inj call).1.symm
termination_by e.nodes.val.length - i.val
decreasing_by
  have hn : next.val = i.val + 1 := (usize_add_eq_ok.mp inc).2
  have hi := (vec_len_lt _ _).mp active
  omega

private theorem intern_nodes {e out : Exprs} {a : Node} {id : Usize}
    (call : e.intern a = ok (id,out)) :
    out.nodes.val = e.nodes.val ∨ out.nodes.val = e.nodes.val ++ [a] := by
  unfold Exprs.intern at call
  obtain ⟨hit,_,run⟩ := (bind_eq_ok ..).mp call
  cases hit with
  | some i =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    exact .inl rfl
  | none =>
    dsimp only at run
    obtain ⟨n,inc,run⟩ := (bind_eq_ok ..).mp run
    obtain ⟨half,_,run⟩ := (bind_eq_ok ..).mp run
    obtain ⟨idx,resize,done⟩ := (bind_eq_ok ..).mp run
    have same : idx.nodes = e.nodes := by
      split at resize
      · unfold Exprs.grow Exprs.reindex at resize
        obtain ⟨_,_,resize⟩ := (bind_eq_ok ..).mp resize
        obtain ⟨slots,_,resize⟩ := (bind_eq_ok ..).mp resize
        obtain ⟨⟨v,w⟩,re,eq⟩ := (bind_eq_ok ..).mp resize
        rw [← ok_injective eq]
        exact reindex_nodes e slots 0#usize re
      · rw [← ok_injective resize]
    have hn : n.val = e.nodes.val.length + 1 := (usize_add_eq_ok.mp inc).2
    have room : idx.nodes.val.length < Usize.max := by rw [same]; scalar_tac
    obtain ⟨v,push,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec idx.nodes a room)
    unfold Exprs.insert_new at done
    obtain ⟨_,_,done⟩ := (bind_eq_ok ..).mp done
    simp only [push,bind_ok] at done
    obtain ⟨_,_,done⟩ := (bind_eq_ok ..).mp done
    obtain ⟨_,_,done⟩ := (bind_eq_ok ..).mp done
    obtain ⟨_,_,done⟩ := (bind_eq_ok ..).mp done
    obtain ⟨⟨_,_⟩,_,last⟩ := (bind_eq_ok ..).mp done
    rw [← (Prod.mk.inj (ok_injective last)).2]
    simp [eq,same]

theorem trace_length {e out : Exprs} {g : Growth} {node word : Usize}
    {pairs : List (Usize × Usize)} {events : List Event}
    (trace : sizeTrace g node word e pairs = some (out,events)) :
    out.nodes.val.length ≤ e.nodes.val.length + pairs.length ∧
    e.nodes.val <+: out.nodes.val ∧
    (TableSpec.PartsBelow e.nodes.val → TableSpec.PartsBelow out.nodes.val) := by
  induction pairs generalizing e events with
  | nil =>
    simp [sizeTrace] at trace
    rw [← trace.1]
    simp
  | cons p tail ih =>
    rw [sizeTrace] at trace
    obtain ⟨measure,unitName⟩ := p
    cases call : okOpt (e.intern (.SizeOf measure unitName)) with
    | some r =>
      obtain ⟨id,mid⟩ := r
      cases next : sizeTrace g node word mid tail with
      | none => simp [call,next] at trace
      | some result =>
        obtain ⟨fin,rest⟩ := result
        simp [call,next] at trace
        obtain ⟨rfl,rfl⟩ := trace
        obtain ⟨len,pre,below⟩ := ih next
        rcases intern_nodes (okOpt_eq_some.mp call) with eq | eq
        · rw [eq] at pre below len
          exact ⟨by simp; omega,pre,below⟩
        · rw [eq,List.length_append,List.length_singleton] at len
          rw [eq] at pre below
          refine ⟨by simp; omega,(List.prefix_append _ _).trans pre,?_⟩
          intro before
          apply below
          intro i n get j member
          by_cases lt : i < e.nodes.val.length
          · rw [List.getElem?_append_left lt] at get
            exact before i n get j member
          · rw [List.getElem?_append_right (by omega)] at get
            have atEnd : i - e.nodes.val.length = 0 := by
              have := (List.getElem?_eq_some_iff.mp get).1
              simpa using this
            simp [atEnd] at get
            subst n
            simp [partsOutside] at member
    | none => simp [call] at trace

theorem sizeTrace_append {e mid out : Exprs} {xs ys : List (Usize × Usize)}
    {first last : List Event} (left : sizeTrace g node word e xs = some (mid,first))
    (right : sizeTrace g node word mid ys = some (out,last)) :
    sizeTrace g node word e (xs ++ ys) = some (out,first ++ last) := by
  induction xs generalizing e first with
  | nil =>
    simp [sizeTrace] at left
    simp [left,right]
  | cons pair tail ih =>
    obtain ⟨measure,unitName⟩ := pair
    rw [sizeTrace] at left
    rw [List.cons_append,sizeTrace]
    cases call : okOpt (e.intern (.SizeOf measure unitName)) with
    | none => simp [call] at left
    | some result =>
      obtain ⟨id,next⟩ := result
      cases trace : sizeTrace g node word next tail with
      | none => simp [call,trace] at left
      | some r =>
        obtain ⟨u,events⟩ := r
        simp [call,trace] at left
        obtain ⟨rfl,rfl⟩ := left
        simp [ih trace]

/-- Only a missing unit size requires the capacity of the expression vector.
The earlier declarations fix both its contents and the allocation prefix. -/
def SizeReady (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word node : Usize) (g : Growth)
    (base : List Event) (e : Exprs) (xs : List (Usize × Usize)) : Prop :=
  ∀ before measure unitName tail mid events, xs = before ++ (measure,unitName) :: tail →
    sizeTrace g node word e before = some (mid,events) →
    mid.find (.SizeOf measure unitName) = ok none →
    ∀ state, live state (base ++ events) → Passed m (base ++ events) →
      g.At host m live node state (base ++ events) mid.nodes

structure SizeHost (host : eval.storage.Storage M) (m : Machine)
    (live : M → List Event → Prop) (word node : Usize) (g : Growth) (rp : Program)
    (base : List Event) : Prop
    extends ExpressionHost host m live word where
  nodes : SizeReady host m live word node g base rp.exprs (defsPairs rp.definitions.val)

theorem SizeReady.split {xs ys} {e mid : Exprs} {first}
    (ready : SizeReady host m live word node g prior e (xs ++ ys))
    (trace : sizeTrace g node word e xs = some (mid,first)) :
    SizeReady host m live word node g prior e xs ∧
    SizeReady host m live word node g (prior ++ first) mid ys := by
  constructor
  · intro before measure unitName tail current events eq
    exact ready before measure unitName (tail ++ ys) current events (by rw [eq]; simp)
  intro before measure unitName tail current events eq part miss state
  rw [List.append_assoc]
  exact ready (xs ++ before) measure unitName tail current (first ++ events)
    (by rw [eq,List.append_assoc]) (sizeTrace_append trace part) miss state

theorem SizeReady.head {e : Exprs} {measure unitName tail}
    (ready : SizeReady host m live word node g prior e ((measure,unitName) :: tail))
    (here : live state prior) (passed : Passed m prior)
    (miss : e.find (.SizeOf measure unitName) = ok none) :
    g.At host m live node state prior e.nodes := by
  simpa using ready [] measure unitName tail e [] rfl (by rw [sizeTrace]) miss state
    (by simpa) (by simpa)

def SizeResult (m : Machine) (live : M → List Event → Prop) (history : List Event)
    (out : Exprs) (call : Result (core.result.Result Unit eval.storage.Stop × Exprs × M)) : Prop :=
  ∃ next, (call = ok (.Ok (),out,next) ∧ live next history ∧ Passed m history) ∨
    ∃ reason partialTable, call = ok (.Err reason,partialTable,next) ∧ GrowthStop m history reason

theorem checked_rows (physical : ExpressionHost host m live word)
    (e : Exprs) (table : Table) (i : Usize) (out : Exprs)
    (ordinary : intern_rows_loop e table i = ok out) :
    ∃ events, sizeTrace g node word e ((rowPairs table).drop i.val) = some (out,events) ∧
      ∀ {state prior}, live state prior → Passed m prior →
      SizeReady host m live word node g prior e ((rowPairs table).drop i.val) →
      SizeResult m live (prior ++ events) out (try_intern_rows_loop host e table state i) := by
  unfold intern_rows_loop at ordinary
  rw [loop.eq_def] at ordinary
  by_cases active : i < table.rows.len
  · have valid := (vec_len_lt table.rows i).mp active
    have get := List.getElem?_eq_getElem valid
    obtain ⟨j,inc,add⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by scalar_tac
    simp only [intern_rows_loop.body,active,ite_true,vec_index_ok get,bind_ok] at ordinary
    obtain ⟨stepResult,action,rest⟩ := (bind_eq_ok ..).mp ordinary
    obtain ⟨⟨id,mid⟩,intern,advance⟩ := (bind_eq_ok ..).mp action
    simp only [uncurry,inc,bind_ok,ok.injEq] at advance
    subst stepResult
    have ih := checked_rows physical mid table j out rest
    obtain ⟨tail,trace,more⟩ := ih
    let a := Node.SizeOf table.measure (table.rows.val[i.val]).name
    refine ⟨internEvents g node word e a ++ tail,?_,?_⟩
    · rw [rowPairs,← List.map_drop,List.drop_eq_getElem_cons valid,List.map_cons,sizeTrace]
      rw [rowPairs,← List.map_drop,hj] at trace
      simp [intern,show okOpt (ok (id,mid)) = some (id,mid) from rfl,trace,a,-List.map_drop]
    intro state prior here passed ready
    unfold try_intern_rows_loop
    rw [loop.eq_def,← List.append_assoc]
    rw [rowPairs,← List.map_drop,List.drop_eq_getElem_cons valid,List.map_cons] at ready
    obtain ⟨s,success | failed⟩ := try_intern_same physical here passed intern (ready.head here passed)
    · obtain ⟨call,alive,pass⟩ := success
      have one : sizeTrace g node word e [(table.measure,table.rows.val[i.val].name)] =
          some (mid,internEvents g node word e a) := by
        simp [sizeTrace,intern,show okOpt (ok (id,mid)) = some (id,mid) from rfl,a]
      have suffix := (SizeReady.split (ys := (table.rows.val.drop (i.val+1)).map
        (fun r => (table.measure,r.name))) ready one).2
      have result := more alive pass (by rw [rowPairs,← List.map_drop,hj]; exact suffix)
      simp only [try_intern_rows_loop.body,active,ite_true,vec_index_ok get,call,bind_ok,
        uncurry,core.result.Result.Insts.CoreOpsTry.branch,inc]
      exact result
    · obtain ⟨reason,call,fail⟩ := failed
      refine ⟨s,.inr ⟨reason,e,?_,fail.extend tail⟩⟩
      simp [try_intern_rows_loop.body,active,vec_index_ok get,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · have last : table.rows.val.length ≤ i.val := by scalar_tac
    simp only [intern_rows_loop.body,active,ite_false,bind_ok,ok.injEq] at ordinary
    subst out
    rw [List.drop_eq_nil_of_le (by rw [rowPairs_length]; exact last)]
    refine ⟨[],by rw [sizeTrace],?_⟩
    intro state prior here passed ready
    unfold try_intern_rows_loop
    rw [loop.eq_def]
    refine ⟨state,.inl ⟨?_,by simpa,by simpa⟩⟩
    simp only [try_intern_rows_loop.body,active,ite_false,bind_ok]
termination_by table.rows.val.length - i.val
decreasing_by omega

theorem checked_tables (physical : ExpressionHost host m live word)
    (e : Exprs) (d : Definition) (i : Usize) (out : Exprs)
    (ordinary : intern_tables_loop e d i = ok out) :
    ∃ events, sizeTrace g node word e (tablesPairs (d.tables.val.drop i.val)) = some (out,events) ∧
      ∀ {state prior}, live state prior → Passed m prior →
      SizeReady host m live word node g prior e (tablesPairs (d.tables.val.drop i.val)) →
      SizeResult m live (prior ++ events) out (try_intern_tables_loop host e d state i) := by
  unfold intern_tables_loop at ordinary
  rw [loop.eq_def] at ordinary
  by_cases active : i < d.tables.len
  · have valid := (vec_len_lt d.tables i).mp active
    have get := List.getElem?_eq_getElem valid
    obtain ⟨j,inc,add⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by scalar_tac
    simp only [intern_tables_loop.body,active,ite_true,vec_index_ok get,bind_ok] at ordinary
    obtain ⟨stepResult,action,rest⟩ := (bind_eq_ok ..).mp ordinary
    obtain ⟨mid,intern,advance⟩ := (bind_eq_ok ..).mp action
    simp only [inc,bind_ok,ok.injEq] at advance
    subst stepResult
    have ih := checked_tables physical mid d j out rest
    obtain ⟨tail,trace,more⟩ := ih
    obtain ⟨first,part,start⟩ :=
      checked_rows (g := g) (node := node) physical e d.tables.val[i.val] 0#usize mid intern
    change sizeTrace g node word e ((rowPairs _).drop 0) = _ at part
    rw [List.drop_zero] at part
    refine ⟨first ++ tail,?_,?_⟩
    · rw [List.drop_eq_getElem_cons valid, tablesPairs,List.flatMap_cons]
      rw [hj] at trace
      exact sizeTrace_append part trace
    intro state prior here passed ready
    unfold try_intern_tables_loop
    rw [loop.eq_def,← List.append_assoc]
    rw [List.drop_eq_getElem_cons valid,tablesPairs,List.flatMap_cons] at ready
    obtain ⟨front,suffix⟩ := ready.split part
    obtain ⟨s,step⟩ := start here passed (by simpa using front)
    rcases step with ⟨call,alive,pass⟩ | ⟨reason,partialE,call,fail⟩
    · have result := more alive pass (by rw [hj]; exact suffix)
      simp only [try_intern_tables_loop.body,try_intern_rows,active,ite_true,vec_index_ok get,call,bind_ok,
        uncurry,core.result.Result.Insts.CoreOpsTry.branch,inc]
      exact result
    · refine ⟨s,.inr ⟨reason,partialE,?_,fail.extend tail⟩⟩
      simp [try_intern_tables_loop.body,try_intern_rows,active,vec_index_ok get,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · have last : d.tables.val.length ≤ i.val := by scalar_tac
    simp only [intern_tables_loop.body,active,ite_false,bind_ok,ok.injEq] at ordinary
    subst out
    rw [List.drop_eq_nil_of_le last]
    refine ⟨[],by simp [tablesPairs,sizeTrace],?_⟩
    intro state prior here passed ready
    unfold try_intern_tables_loop
    rw [loop.eq_def]
    refine ⟨state,.inl ⟨?_,by simpa,by simpa⟩⟩
    simp only [try_intern_tables_loop.body,active,ite_false,bind_ok]
termination_by d.tables.val.length - i.val
decreasing_by omega

theorem checked_sizes_loop (physical : ExpressionHost host m live word)
    (rp : Program) (i : Usize) (out : Exprs)
    (ds : alloc.vec.Vec Definition) (ms : alloc.vec.Vec MeasureDecl) (root : Usize)
    (ordinary : intern_sizes_loop rp i = ok (out,ds,ms,root)) :
    ds = rp.definitions ∧ ms = rp.measures ∧ root = rp.root ∧
      ∃ events, sizeTrace g node word rp.exprs (defsPairs (rp.definitions.val.drop i.val)) = some (out,events) ∧
      ∀ {state prior}, live state prior → Passed m prior →
      SizeReady host m live word node g prior rp.exprs (defsPairs (rp.definitions.val.drop i.val)) →
      ∃ next, (try_intern_sizes_loop host rp state i = ok (.Ok (),out,ds,ms,root,next) ∧
        live next (prior ++ events) ∧ Passed m (prior ++ events)) ∨
        ∃ reason partialE ds' ms' root', try_intern_sizes_loop host rp state i =
          ok (.Err reason,partialE,ds',ms',root',next) ∧ GrowthStop m (prior ++ events) reason := by
  unfold intern_sizes_loop at ordinary
  rw [loop.eq_def] at ordinary
  by_cases active : i < rp.definitions.len
  · have valid := (vec_len_lt rp.definitions i).mp active
    have get := List.getElem?_eq_getElem valid
    obtain ⟨j,inc,add⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    have hj : j.val = i.val + 1 := by scalar_tac
    simp only [intern_sizes_loop.body,active,ite_true,vec_index_ok get,bind_ok] at ordinary
    obtain ⟨stepResult,action,rest⟩ := (bind_eq_ok ..).mp ordinary
    obtain ⟨mid,intern,advance⟩ := (bind_eq_ok ..).mp action
    simp only [inc,bind_ok,ok.injEq] at advance
    subst stepResult
    have ih := checked_sizes_loop physical {rp with exprs := mid} j out ds ms root rest
    obtain ⟨defs,measures,rootEq,tail,trace,more⟩ := ih
    obtain ⟨first,part,start⟩ :=
      checked_tables (g := g) (node := node) physical rp.exprs rp.definitions.val[i.val] 0#usize mid intern
    change sizeTrace g node word rp.exprs (tablesPairs (List.drop 0 _)) = _ at part
    rw [List.drop_zero] at part
    refine ⟨defs,measures,rootEq,first ++ tail,?_,?_⟩
    · rw [List.drop_eq_getElem_cons valid, defsPairs,List.flatMap_cons]
      rw [hj] at trace
      exact sizeTrace_append part trace
    intro state prior here passed ready
    unfold try_intern_sizes_loop
    rw [loop.eq_def,← List.append_assoc]
    rw [List.drop_eq_getElem_cons valid,defsPairs,List.flatMap_cons] at ready
    obtain ⟨front,suffix⟩ := ready.split part
    obtain ⟨s,step⟩ := start here passed (by simpa using front)
    rcases step with ⟨call,alive,pass⟩ | ⟨reason,partialE,call,fail⟩
    · have result := more alive pass (by rw [hj]; exact suffix)
      simp only [try_intern_sizes_loop.body,try_intern_tables,active,ite_true,vec_index_ok get,call,bind_ok,
        uncurry,core.result.Result.Insts.CoreOpsTry.branch,inc]
      exact result
    · refine ⟨s,.inr ⟨reason,partialE,rp.definitions,rp.measures,rp.root,?_,fail.extend tail⟩⟩
      simp [try_intern_sizes_loop.body,try_intern_tables,active,vec_index_ok get,call,uncurry,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  · have last : rp.definitions.val.length ≤ i.val := by scalar_tac
    simp only [intern_sizes_loop.body,active,ite_false,bind_ok,ok.injEq] at ordinary
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ordinary
    rw [List.drop_eq_nil_of_le last]
    refine ⟨rfl,rfl,rfl,[],by simp [defsPairs,sizeTrace],?_⟩
    intro state prior here passed ready
    unfold try_intern_sizes_loop
    rw [loop.eq_def]
    refine ⟨state,.inl ⟨?_,by simpa,by simpa⟩⟩
    simp only [try_intern_sizes_loop.body,active,ite_false,bind_ok]
termination_by rp.definitions.val.length - i.val
decreasing_by omega

noncomputable def sizeStorage (g : Growth) (node word : Usize)
    (rp : Program) (ra : ir.annotations.Annotations) : List Event :=
  match okOpt (plan.room.room rp ra) with
  | some (.Ok ()) =>
    match sizeTrace g node word rp.exprs (defsPairs rp.definitions.val) with
    | some (_,events) => events
    | none => []
  | _ => []

theorem checked_sizes {rp out : Program} (physical : SizeHost host m live word node g rp prior)
    (here : live state prior) (passed : Passed m prior)
    {ra : ir.annotations.Annotations}
    (room : plan.room.room rp ra = ok (.Ok ())) (ordinary : intern_sizes rp = ok out) :
    let history := prior ++ sizeStorage g node word rp ra
    out.definitions = rp.definitions ∧
      (∀ P, ProgramRep rp P → WfProgram rp →
        ProgramRep out P ∧ TableSpec.PartsBelow out.exprs.nodes.val) ∧
      out.exprs.nodes.val.length ≤ rp.exprs.nodes.val.length + (defsPairs rp.definitions.val).length ∧
      ∃ next, (try_intern_sizes host rp state = ok (.Ok (),out,next) ∧
        live next history ∧ Passed m history) ∨
        ∃ reason partialP, try_intern_sizes host rp state = ok (.Err reason,partialP,next) ∧
          GrowthStop m history reason := by
  unfold intern_sizes at ordinary
  obtain ⟨⟨e,ds,ms,root⟩,run,eq⟩ := (bind_eq_ok ..).mp ordinary
  have he := ok_injective eq
  subst out
  obtain ⟨defs,measures,rootEq,events,trace,runChecked⟩ := checked_sizes_loop (g := g) (node := node) physical.toExpressionHost rp
    0#usize e ds ms root run
  obtain ⟨next,result⟩ := runChecked here passed (by simpa using physical.nodes)
  change sizeTrace g node word rp.exprs (defsPairs (List.drop 0 rp.definitions.val)) = _ at trace
  rw [List.drop_zero] at trace
  dsimp only
  unfold sizeStorage
  rw [room,show okOpt (ok (core.result.Result.Ok () : core.result.Result Unit eval.storage.Stop)) =
      some (.Ok ()) from rfl]
  simp only [trace]
  obtain ⟨len,pre,below⟩ := trace_length trace
  refine ⟨defs,?_,len,next,?_⟩
  · intro P prog wf
    rw [defs,measures,rootEq]
    exact ⟨programRep_mono prog pre,below (partsBelow_of_wf wf.1)⟩
  rcases result with ⟨call,alive,pass⟩ | ⟨reason,v,a,b,c,call,fail⟩
  · exact .inl ⟨by simp [try_intern_sizes,call,uncurry],alive,pass⟩
  · exact .inr ⟨reason,⟨v,a,b,c⟩,by simp [try_intern_sizes,call,uncurry],fail⟩

end Lemma.Link.PlanRoom
