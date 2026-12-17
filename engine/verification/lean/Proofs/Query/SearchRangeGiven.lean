module
public import Proofs.Query.SearchRangeArithmetic

/-! A supplied given can return before the strict pass. Keep every factor, item and
range endpoint, including those whose reads are discarded by a later suspension. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes Lemma.eval.given

namespace Lemma.Link.QuerySearch

open HeapSpec

namespace RangeWrites

variable {h hv : eval.heap.Heap}

theorem supplyRows {sup d n y} (work : RowsRaw h sup d n y)
    (cap : n.val * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h y.2 := by
  obtain ⟨_, _, _, _, _, ⟨a,ts⟩, _, _, _, push, path, put, _⟩ := work
  refine (intern push.1 trivial).trans (thunks path ?_ put cap)
  rintro h i t hv ⟨_, _, _, _, _, _, _, _, label, instanceCall, value, ready⟩
  exact (intern label.1 trivial).trans ((intern instanceCall.1 trivial).trans
    ((intern value.1 trivial).trans (intern ready.1 trivial)))

theorem supplyInstance {ctx m q n y} (work : InstancePath ctx h m q n y) :
    RangeWrites h y.2 := by
  obtain ⟨_, _, _, _, _, made, path, _⟩ := work
  refine (intern made.2.1 trivial).trans (history Prod.fst Prod.snd path ?_)
  rintro z r ⟨stores, _⟩
  rcases r with ⟨h', a, key, v, j⟩ | ⟨ia, h'⟩
  · rcases stores with ⟨_,_,_,_,f,p⟩ | ⟨_,_,_,_,_,_,f,p,pos⟩
    · exact (intern f.1 trivial).trans (intern p.1 trivial)
    · exact (intern f.1 trivial).trans ((intern p.1 trivial).trans (intern pos.1 trivial))
  cases ia with
  | Found =>
    change h' = z.1 at stores
    subst h'
    exact same _
  | Need =>
    obtain ⟨_,_,f⟩ := stores
    exact intern f.1 trivial

theorem supplyFactor {ctx m sup q n r} (work : FactorWork ctx h m sup q n r hv) :
    RangeWrites h hv := by
  obtain ⟨_, cls, _, _, _, detail⟩ := work
  cases cls with
  | Wrong =>
    obtain ⟨_, _, _, _, act⟩ := detail
    exact raise act (by intro rd eq; cases Result.ok_injective eq; simp [reqDraftIdLens])
  | Made =>
    obtain ⟨_, ⟨ia,u⟩, _, path, rest⟩ := detail
    cases ia with
    | Need => rw [rest.1]; exact supplyInstance path
    | Found =>
      obtain ⟨_, put, _⟩ := rest
      exact (supplyInstance path).trans (intern put.1 trivial)
  | Pending b l =>
    obtain ⟨call, ia, u, _, get, path, _, rest⟩ := detail
    simp only [path_read,get,bind_ok,Std.uncurry_apply_pair] at call
    cases ia with
    | Need => cases Result.ok_injective call; exact supplyInstance path
    | Found i v =>
      obtain ⟨d, member, mp, h', x, defn, mem, make, paid, look, _⟩ := rest
      have front := (supplyInstance path).trans (intern paid.2.1 trivial)
      simp only [defn,mem,bind_ok] at call
      obtain ⟨arg, _, call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨⟨⟩, _, call⟩ := (bind_eq_ok ..).mp call
      simp only [make,look,bind_ok,Std.uncurry_apply_pair] at call
      cases x with
      | none => cases Result.ok_injective call; exact front
      | some =>
        obtain ⟨_, _, call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        exact front

theorem supplyWrong {ctx sup y} (work : WrongPath ctx h sup y) : RangeWrites h y.2 := by
  obtain ⟨_, _, _, _, act⟩ := work
  exact raise act (by intro rd eq; cases Result.ok_injective eq; simp [reqDraftIdLens])

theorem supplyNumber {q v} (work : NumberCall h q v hv) : RangeWrites h hv := by
  obtain ⟨_, _, _, _, put⟩ := work
  exact intern put.1 trivial

end RangeWrites

/-- A strict fold may have interned a violation before a later element suspends.
The terminal cell bound still applies to every such retained source list. -/
private def ViolationRanges (h : eval.heap.Heap) : Prop :=
  ∀ c ∈ h.cells.val, ∀ span, c = .Violation span →
    span.len.val * idBytes ≤ AddressWidth.w32.roomLimit

private structure SupplyWrites (h hv : eval.heap.Heap) : Prop where
  length : h.cells.val.length ≤ hv.cells.val.length
  run : Replay.LightInv h → hv.cells.val.length < Usize.max →
    Replay.LightInv hv ∧ HeapExtends h hv ∧ (ViolationRanges hv → NewRanges h hv)

namespace SupplyWrites

variable {h u hv : eval.heap.Heap}

private theorem ofWrites (w : RangeWrites h hv) : SupplyWrites h hv := by
  refine ⟨w.length, ?_⟩
  intro inv spare
  obtain ⟨last, ext, fit⟩ := w.run inv spare
  exact ⟨last,ext,fun _ => fit⟩

private theorem trans (first : SupplyWrites h u) (last : SupplyWrites u hv) :
    SupplyWrites h hv := by
  refine ⟨first.length.trans last.length, ?_⟩
  intro inv spare
  obtain ⟨mid, a, ra⟩ := first.run inv (last.length.trans_lt spare)
  obtain ⟨done, b, rb⟩ := last.run mid spare
  refine ⟨done, heapExtends_trans a b, fun fit => (ra ?_).trans (rb fit) b⟩
  exact fun c hc => fit c (b.1.subset hc)

private theorem finish (w : SupplyWrites h hv) (small : CellsSmall hv)
    (bound : hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  refine ⟨w.length, ?_⟩
  intro inv spare
  obtain ⟨last, ext, fit⟩ := w.run inv spare
  refine ⟨last, ext, fit ?_⟩
  rintro _ hc span rfl
  exact (Nat.mul_le_mul_right _ (show span.len.val ≤ hv.cells.val.length from small _ hc)).trans bound

private theorem strict {os o} (work : StrictSources h os (.Violation o) hv) : SupplyWrites h hv := by
  obtain ⟨_, _, _, _, _, _, _, _, put⟩ := work o rfl
  refine ⟨Replay.intern_ok_len put.1, ?_⟩
  intro inv spare
  have made := Replay.intern_ok_light inv put.1 spare
  refine ⟨Replay.lightInv_of_internLight made, made.1, ?_⟩
  intro fit
  obtain ⟨c, get, view⟩ := made.2.2.2.2.1
  apply NewRanges.intern inv put.1 spare
  have actual := (view_eq_ok_iff ..).mp view
  cases c <;> try exact False.elim actual
  simpa only [DraftRanges, actual.2, spanOf_length actual.1] using fit _ (List.mem_of_getElem? get) _ rfl

private theorem history {S T : Type} {body : S → Result (ControlFlow S T)}
    {work : S → ControlFlow S T → Prop} {s t} (before : S → eval.heap.Heap)
    (after : T → eval.heap.Heap) (path : History body work s t)
    (one : ∀ z r, work z r → SupplyWrites (before z)
      (match r with | .cont y => before y | .done y => after y)) :
    SupplyWrites (before s) (after t) := by
  induction path with
  | stop _ step => exact one _ _ step
  | more _ step _ ih => exact (one _ _ step).trans ih

end SupplyWrites

namespace RangeWrites
open Lemma.Link.F1

private theorem measureLength {ctx : eval.context.Ctx} {fs : Factors} {v z}
    (env : DimensionEnv ctx) (size : fs.val.length ≤ 2^28)
    (path : History (dimensionBody ctx fs) (DimensionEdge ctx fs) z v)
    (start : Accum ctx.program.measures.val.length z.1 z.2.val) :
    v.val.length ≤ ctx.program.measures.val.length := by
  obtain ⟨c,rep,good,space,checks⟩ := env
  rw [rep.2.1.length_eq] at start ⊢
  induction path with
  | stop _ work =>
    obtain ⟨_, rfl, _⟩ := work
    exact dim_length start.1 start.2.1
  | @more s t y _ work _ ih =>
    obtain ⟨_, m, k, d, pos, next, dim, made, sum⟩ := work
    have lt := (List.getElem?_eq_some_iff.mp pos).1
    apply ih
    rw [next]
    exact (accumNext (ctx := ctx) (c := c) (a := s.1) rep good space checks start
      (by unfold nameLimit; omega) dim sum.1).1

theorem narrowBound {ctx : eval.context.Ctx} {fs : Factors} {d}
    (env : DimensionEnv ctx) (size : fs.val.length ≤ 2^28)
    (work : NarrowPath ctx fs d) : d.deref.val.length ≤ ctx.program.measures.val.length := by
  obtain ⟨_, _, made, _, copy⟩ := work
  simpa [copy.2.1] using measureLength env size made.1 (by simp [Accum,KSorted,conv])

theorem suppliedOut {ctx h f n exps d vs o hv}
    (work : SuppliedOutPath ctx h f n exps d vs o hv)
    (cap : d.val.length * dimBytes ≤ AddressWidth.w32.roomLimit)
    (count : exps.val.length * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  rcases work with ⟨_,exactPath | ⟨_,product,_,_,result⟩⟩
  · exact exactAmount exactPath cap count
  cases product with
  | Fails =>
    exact raise result (by intro rd eq; cases Result.ok_injective eq; simp [reqDraftIdLens])
  | Done =>
    obtain ⟨b, m, nd, md, i, _, shape, _, meas, put, _⟩ := result
    apply intern put.1
    split at shape
    · subst m
      cases Result.ok_injective meas
      trivial
    obtain ⟨v, rfl, _, len, _⟩ := shape
    cases Result.ok_injective meas
    simpa [DraftRanges,len] using cap

end RangeWrites

namespace SupplyWrites

variable {h hv : eval.heap.Heap} {ctx : eval.context.Ctx}

private theorem ratio {sup n u y} (work : RatioPath ctx h sup n u y) : SupplyWrites h y.2 := by
  obtain ⟨_,_,_,_,_,_,ids,o,h3,_,_,one,_,_,two,_,len,_,path,result⟩ := work
  have cap : ids.deref.val.length * idBytes ≤ AddressWidth.w32.roomLimit := by
    simpa [len] using (show 2 * idBytes ≤ AddressWidth.w32.roomLimit by decide)
  have num : ∀ v, o = .Val v → ∃ x, h3.cells.val[v.val]? = some (.Num x) := by
    rintro v rfl
    obtain ⟨x, _, _, _, slot, _⟩ := result
    exact ⟨x,slot⟩
  have pre := (RangeWrites.supplyNumber one).trans ((RangeWrites.supplyNumber two).trans
    (RangeWrites.primitiveOfNum path num cap))
  cases o with
  | Violation => rw [result]; exact ofWrites pre
  | Val =>
    obtain ⟨_,_,_,_,_,_,_,put,_⟩ := result
    exact ofWrites (pre.trans (.intern put.1 trivial))

variable (env : DimensionEnv ctx)
    (dim : ctx.program.measures.val.length * dimBytes ≤ AddressWidth.w32.roomLimit)
include env dim

private theorem amountSizes {m sup n fs v os y}
    (size : (fs : Slice eval.request.ReqFactor).val.length ≤ 2^28)
    (count : fs.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (call : amount_sizes ctx h m sup n fs ⟨v,os⟩ = ok y)
    (work : AmountSizes ctx h m fs v os y.1 sup.frame n y.2) : SupplyWrites h y.2 := by
  obtain ⟨_,_,_,_,g,make,names,build,path,get,_,rest⟩ := work
  unfold eval.given.amount_sizes at call
  simp only [make,build,get,bind_ok,Std.uncurry_apply_pair] at call
  cases g with
  | Need => cases Result.ok_injective call; exact ofWrites (.sizes path)
  | Got extra =>
    obtain ⟨_,_,out,_,one,_,two,_,test,sources,after⟩ := rest
    cases out with
    | Violation =>
      simp only [one,two,test,bind_ok,Std.uncurry_apply_pair] at call
      cases Result.ok_injective call
      exact (ofWrites (.sizes path)).trans (strict sources)
    | Values vs =>
      cases s1_strict_values_heap test
      obtain ⟨_,pairs,d,_,_,measured,_,narrow,_,_,_,_,_,out⟩ := after vs rfl
      have cap := RangeWrites.narrowBound env (by simpa [measured.2.1] using size) narrow
      exact ofWrites ((RangeWrites.sizes path).trans (.suppliedOut out
        ((Nat.mul_le_mul_right _ cap).trans dim) (by simpa [names.2.2.1] using count)))

private theorem amount {m sup n fs y} (work : AmountRaw ctx h m sup n fs y)
    (count : fs.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    SupplyWrites h y.2 := by
  obtain ⟨size,path⟩ := work
  refine history Prod.fst Prod.snd path ?_
  rintro z r ⟨_,_,step⟩
  split at step
  · obtain ⟨_,x,_,_,_,_,_,factor,rest⟩ := step
    cases x with
    | Err => subst r; exact ofWrites (.supplyFactor factor)
    | Ok p =>
      obtain ⟨v,o⟩ := p
      obtain ⟨_,_,_,rfl,_⟩ := rest
      exact ofWrites (.supplyFactor factor)
  obtain ⟨_,rfl,call,sizes⟩ := step
  exact amountSizes env dim size count call sizes

private theorem leaf {m sup e i cost s} (work : LeafRaw ctx h m sup e i cost s hv)
    (cap : cost * idBytes ≤ AddressWidth.w32.roomLimit) :
    SupplyWrites h hv := by
  obtain ⟨_,_,rv,b,_,_,detail⟩ := work
  split at detail
  · cases rv <;> try contradiction
    case Bool => exact ofWrites (.intern detail.choose_spec.1.1 trivial)
    case Text => exact ofWrites (.intern detail.choose_spec.2.1.1 trivial)
    case Num => exact ofWrites (.supplyNumber detail.choose_spec.2.2.1)
    case Ratio => exact ratio detail
    case Amount =>
      exact amount env dim detail.2.2
        (by simpa using (Nat.mul_le_mul_right _ detail.2.1).trans cap)
  exact ofWrites (.supplyWrong detail)

private theorem rangeValue {m sup r i cost y} (work : RangeRaw ctx h m sup r i cost y)
    (cap : cost * idBytes ≤ AddressWidth.w32.roomLimit) :
    SupplyWrites h y.2 := by
  obtain ⟨⟨rv,b,get,shape⟩,wrong,good⟩ := work
  cases b with
  | false => exact ofWrites (.supplyWrong (wrong rv get shape.1))
  | true =>
    obtain ⟨_,_,_,_,_,left,_,_,_,sum,first,rest⟩ := good rv get shape.1
    have front := leaf env dim first ((Nat.mul_le_mul_right _ (by omega)).trans cap)
    cases left with
    | Need => rw [rest]; exact front
    | Done =>
      obtain ⟨right,_,second,done⟩ := rest
      have pre := front.trans (leaf env dim second ((Nat.mul_le_mul_right _ (by omega)).trans cap))
      cases right with
      | Need => rw [done]; exact pre
      | Done =>
        obtain ⟨_,_,_,call,_,push,push2,_,_,_,out,_,test,sources,last⟩ := done
        apply pre.trans
        cases out with
        | Violation =>
          unfold gvrRangeFin at call
          obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
          simp only [push,push2,test,bind_ok,Std.uncurry_apply_pair] at call
          cases Result.ok_injective call
          exact strict sources
        | Values vs =>
          cases s1_strict_values_heap test
          exact ofWrites (.range (last vs rfl).2)

private theorem element {m sup e i cost s} (work : ElementRaw ctx h m sup e i cost s hv)
    (cap : cost * idBytes ≤ AddressWidth.w32.roomLimit) :
    SupplyWrites h hv := by
  cases e <;> first | exact leaf env dim work.2.2 cap | exact rangeValue env dim work.2.2 cap

private theorem second {m sup e items xs y} (work : SecondRaw ctx h m sup e items xs y)
    (total : ReqVal.costs xs * idBytes ≤ AddressWidth.w32.roomLimit) :
    SupplyWrites h y.1 := by
  refine history Prod.fst Prod.fst work.1 ?_
  rintro z r ⟨_,_,step⟩
  rcases r with ⟨_,_,_,_⟩ | y
  · obtain ⟨_,_,_,_,_,atX,detail,_⟩ := step
    exact element env dim detail ((Nat.mul_le_mul_right _ (gs_mem_cost (List.mem_of_getElem? atX))).trans total)
  rw [step.2]
  exact ofWrites (.same _)

omit env dim in
private theorem listFinish {v os y}
    (cap : (os : OutcomeVec).val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (call : gvrListFin (γ := FirstCursor) h v os = ok (.done y))
    (work : ListFinish h os y) : SupplyWrites h y.2 := by
  obtain ⟨out,_,test,sources,after⟩ := work
  cases out with
  | Violation =>
    simp only [gvrListFin,test,bind_ok,Std.uncurry_apply_pair] at call
    cases Result.ok_injective call
    exact strict sources
  | Values vs =>
    cases s1_strict_values_heap test
    obtain ⟨values,⟨_,_⟩,_,path,put,_⟩ := after vs rfl
    refine ofWrites (.thunks path ?_ put ?_)
    · rintro _ _ _ _ ⟨_,_,draft⟩
      exact .intern draft.1 trivial
    simpa [values.2.1] using cap

private theorem list {m sup e items y} (work : ListRaw ctx h m sup e items y)
    (cap : items.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    {xs} (input : List.Forall₂ (ReqValRep ctx.request.values.val h) (ids items) xs)
    (total : ReqVal.costs xs * idBytes ≤ AddressWidth.w32.roomLimit) : SupplyWrites h y.2 := by
  obtain ⟨ys,rep,_,_,path⟩ := work
  cases Encode.forall₂_functional (R := ReqValRep ctx.request.values.val h) (fun _ _ _ a b => gv_reqValRep_fun a _ b) input rep
  refine history Prod.fst Prod.snd path ?_
  rintro z r ⟨_,step⟩
  split at step
  · obtain ⟨_,_,s,_,_,atX,item,rest⟩ := step
    have bound := (Nat.mul_le_mul_right _ (gs_mem_cost (List.mem_of_getElem? atX))).trans total
    cases s with
    | Need => subst r; exact element env dim item bound
    | Done =>
      obtain ⟨_,rfl,_⟩ := rest
      exact element env dim item bound
  obtain ⟨_,pass,call,_,rfl,done⟩ := step
  exact (second env dim pass total).trans (listFinish (by simpa [pass.2.2.1] using cap) call done)

private theorem top {m sup i y x} (work : TopRaw ctx h m sup i y)
    (input : ReqValRep ctx.request.values.val h i.val x)
    (cap : x.cost * idBytes ≤ AddressWidth.w32.roomLimit) : SupplyWrites h y.2 := by
  obtain ⟨_,value,rv,b,rep,-,get,_,_,_,detail⟩ := work
  cases gv_reqValRep_fun input value rep
  clear rep
  split at detail
  · cases ty : sup.ty with
    | Elem => rw [ty] at detail; exact element env dim detail cap
    | Keyed => rw [ty] at detail; contradiction
    | List e =>
      rw [ty] at detail
      cases input <;> rename_i slot
      all_goals rw [get] at slot; cases Option.some.inj slot
      all_goals try contradiction
      case list.refl =>
        rename_i items xs hit _ _
        have len : items.val.length = xs.length := by simpa [ids] using hit.length_eq
        exact list env dim detail ((Nat.mul_le_mul_right _ (by rw [len]; simp only [ReqVal.cost]; omega)).trans cap)
          hit ((Nat.mul_le_mul_right _ (by simp only [ReqVal.cost]; omega)).trans cap)
      case rows.refl =>
        rename_i n count rep _ _
        have len := rep.1
        have size : n.val * idBytes ≤ AddressWidth.w32.roomLimit :=
          (Nat.mul_le_mul_right _ (by simp only [ReqVal.cost]; omega)).trans cap
        cases e <;> try contradiction
        case Inst => exact ofWrites (.supplyRows detail.choose_spec.2 size)
        case Row => exact ofWrites (.supplyRows detail size)
  exact ofWrites (.supplyWrong detail)

end SupplyWrites

namespace RangeWrites

theorem givenAt {ctx h m p u fb y c L es Φ l cells}
    (work : GivenRaw ctx h m p u fb y) (env : StepEnv ctx h c L m es)
    (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val Φ) (label : NatRep u l)
    (small : CellsSmall y.2) (limit : y.2.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (request : c.RequestCostWithin cells)
    (measures : c.prog.measures.length * dimBytes ≤ AddressWidth.w32.roomLimit)
    (cap : cells * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h y.2 := by
  obtain ⟨call,inst,arg,read,get,work⟩ := work
  unfold step_given at call
  rw [read,bind_ok,get,bind_ok] at call
  cases arg with
  | some t =>
    obtain ⟨forced,force,_⟩ := work
    simp only [force,bind_ok] at call
    cases forced <;> cases Result.ok_injective call <;> exact same _
  | none =>
    obtain ⟨baseKey,key,h1,opt,baseEq,push,put,lookup,rest⟩ := work
    apply (intern put.1 trivial).trans
    cases opt with
    | none =>
      cases fb with
      | none =>
        obtain ⟨_,_,path⟩ := rest.1 rfl
        exact raise path (by intro rd eq; cases Result.ok_injective eq; simp [reqDraftIdLens])
      | some e => rw [(rest.2 e rfl).2.1]; exact same _
    | some id =>
      obtain ⟨_,_,_,_,_,_,top⟩ := rest
      have dims : DimensionEnv ctx := ⟨c,F1.envParts env.core⟩
      have dim : ctx.program.measures.val.length * dimBytes ≤ AddressWidth.w32.roomLimit := by
        rw [env.1.1.2.1.length_eq]
        exact measures
      have old := env.cellsSmall
      obtain ⟨⟨_,_,req⟩,⟨wp,_,wf,_⟩,_,_,_,_,_,room,_⟩ := env
      have := room.slack
      obtain ⟨_,read',ir⟩ := gv_spec_ok (gv_frame_instance frame)
      cases Result.ok_injective (read'.symm.trans read)
      obtain ⟨_,baseEq',br⟩ := gv_spec_ok (gv_instance_path ir)
      cases Result.ok_injective (baseEq'.symm.trans baseEq)
      obtain ⟨_,_,push',ext,_,_,wf1,kr,_⟩ := gv_path_push_small (gvInternAt_of wp.1) wf
        (by omega) br (show SegRep (.Label u) (.label l) from label) old
      cases Result.ok_injective (push'.symm.trans push)
      obtain ⟨_,look,found⟩ := gv_spec_ok (given_request_lookup wf1 (gv_requestRep_ext ext req) kr)
      cases Result.ok_injective (look.symm.trans lookup)
      rcases found with ⟨bad,_⟩ | ⟨_,x,eq,val,atKey⟩
      · cases bad
      cases Option.some.inj eq
      refine (SupplyWrites.top dims dim top val ?_).finish small limit
      obtain ⟨ks,keys,bound⟩ := request
      have mem := keys _ (by rw [atKey]; simp)
      have le := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun k => ((c.req k).map ReqVal.cost).getD 0) mem)
      simp only [atKey,Option.map_some,Option.getD_some] at le
      exact (Nat.mul_le_mul_right _ (le.trans bound)).trans cap

theorem given {ctx h m p u fb y c L es Φ l A N cells base}
    (work : GivenRaw ctx h m p u fb y) (env : StepEnv ctx h c L m es)
    (frame : FrameRep ctx.program.exprs.nodes.val h p.frame.val Φ) (label : NatRep u l)
    (small : CellsSmall y.2) (limit : y.2.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (request : c.RequestCostWithin cells)
    (admit : c.prog.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit)
    (mg : 0 < Mg c.prog) : RangeWrites h y.2 :=
  by
    refine givenAt work env frame label small limit request ?_ ?_
    · have v : c.prog.measures.length * bInteger ≤ c.prog.queryRoom A N cells base := by
        unfold Program.queryRoom
        exact le_foldr_max_of_mem (by simp)
      exact (Nat.mul_le_mul_left _ (show dimBytes ≤ bInteger by decide)).trans (v.trans admit)
    · apply Nat.le_trans _ (requestHeapCharge admit)
      apply Nat.mul_le_mul _ (show idBytes ≤ bCell by decide)
      unfold Hq Hsup
      rw [ite_eq_left mg]
      omega

end RangeWrites

end Lemma.Link.QuerySearch
