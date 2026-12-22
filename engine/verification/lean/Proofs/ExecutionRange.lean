module
public import Proofs.ExecutionInterval
public import Proofs.ExecutionSupplied
public import Proofs.Machine.SuppliedRange

/-! A supplied number range uses the same ordering and interval write
as an expression. The two endpoints can be heap hits independently. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h out : heap.Heap} {ctx : context.Ctx}
    {c : Ctx} {memo : outcome.Memo} {bound : Nat} {rv a d id : Usize}

abbrev RangeCost (bound : Nat) :=
  RangeWrites bound (ScalarWrites bound) (fun n => StrictWrites n 2)

theorem RangeCost.layout {bits events work} (record : RangeCost bound events) (le : bound ≤ work)
    (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  cases record with
  | left one => exact one.layout le cells items
  | right one two => exact (one.layout le cells items).append (two.layout le cells items)
  | ordered one two small both =>
    exact ((one.layout le cells items).append (two.layout le cells items)).append
      (both.layout (work := work) (by omega) (by omega) (by omega) (by omega))

theorem StrictHost.range_pair (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {x y : math.rationals.Rational}
    (valid : WfHeap ctx.program.exprs.nodes.val h)
    (room : h.cells.val.length + 4 ≤ Usize.max) (small : h.cells.val.length + 2 ≤ bound)
    (left : ctx.request.values.val[a.val]? = some (.Num x))
    (right : ctx.request.values.val[d.val]? = some (.Num y))
    (vx : Rational.Valid x) (vy : Rational.Valid y)
    (trace : NumberRange ctx.program.exprs.nodes.val h x y id out) :
    ∃ writes, RangeCost bound writes ∧ ∃ next,
      (paths.try_element host ctx h (.Range a d) state = ok (.Ok (some id),out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part, paths.try_element host ctx h (.Range a d) state = ok (.Err reason,part,next) ∧
        HeapExtends h part ∧ WfHeap ctx.program.exprs.nodes.val part ∧
        GrowthStop m (prior ++ writes) reason := by
  obtain ⟨i,h1,j,h2,xs,g1,ys,g2,v1,v2,ordered,_⟩ := trace
  have one := g1.2.2.1
  have two := g2.2.2.1
  simp only [paths.try_element,vec_index_ok left,vec_index_ok right,bind_ok]
  obtain ⟨_,c1,t,⟨call1,live1,pass1⟩ | ⟨reason,call1,stop⟩⟩ :=
    b.number (bound := bound) width here paid valid (by omega) (by omega) vx xs
  case inr =>
    refine ⟨_,.left c1,t,.inr ⟨reason,h,?_,heapExtends_refl _,valid,stop⟩⟩
    simp [call1,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only [call1,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨_,c2,u,⟨call2,live2,pass2⟩ | ⟨reason,call2,stop⟩⟩ :=
    b.number (bound := bound) width live1 pass1 g1.2.1 (by omega) (by omega) vy ys
  case inr =>
    refine ⟨_,.right c1 c2,u,.inr ⟨reason,h1,?_,g1.1,g1.2.1,by rwa [← List.append_assoc]⟩⟩
    simp [call2,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  rw [List.append_assoc] at live2 pass2
  obtain ⟨_,c3,w,grant⟩ :=
    b.ordered_range (count := 2) width live2 pass2 (by omega) v1 v2 ordered
  refine ⟨_,.ordered c1 c2 (by omega) c3,w,?_⟩
  rw [← List.append_assoc]
  rcases grant with ⟨finish,alive,pass⟩ | ⟨reason,finish,stop⟩
  · exact .inl ⟨by simp [call2,finish,uncurry],alive,pass⟩
  · exact .inr ⟨reason,h2,by simp [call2,finish,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from],(g1.trans g2).1,g2.2.1,stop⟩


inductive ElementCost (bound : Nat) : List Event → Prop where
  | scalar {writes} : ScalarWrites bound writes → ElementCost bound writes
  | range {writes} : RangeCost bound writes → ElementCost bound writes

theorem ElementCost.layout {bits events work} (record : ElementCost bound events)
    (le : bound ≤ work) (cells : (work + 4) * 96 < 2 ^ (bits - 1))
    (items : max 65536 (work + 1) * 16 < 2 ^ (bits - 1)) :
    Addressable bits events := by
  cases record with
  | scalar charge => exact charge.layout le cells items
  | range charge => exact RangeCost.layout charge le cells items

theorem StrictHost.element (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (env : GvPure ctx h c) (room : h.cells.val.length + 4 ≤ Usize.max)
    {d l : Nat} {e : ir.syntax.Elem} {E : Elem} {value : ReqVal} {src : given.Sup} {raw : request.ReqVal}
    (small : h.cells.val.length + 2 ≤ bound)
    (typed : ElemRep e E) (rep : ReqValRep ctx.request.values.val h rv.val value)
    (fit : value.index ≤ bound) (shape : Shape c d l (.elem E) value)
    (node : ctx.request.values.val[rv.val]? = some raw)
    (known : given.KnownPaths) (memo : outcome.Memo) :
    (¬ Independent E ∧ paths.try_element host ctx h raw state = ok (.Ok none,h,state)) ∨
    ∃ writes, ElementCost bound writes ∧ ∃ next,
      (∃ id out, paths.try_element host ctx h raw state = ok (.Ok (some id),out,next) ∧
        ItemRead ctx h memo known src e rv raw id out ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes)) ∨
      ∃ reason part, paths.try_element host ctx h raw state = ok (.Err reason,part,next) ∧
        HeapExtends h part ∧ WfHeap ctx.program.exprs.nodes.val part ∧
        GrowthStop m (prior ++ writes) reason := by
  by_cases pair : ∃ a b, raw = .Range a b
  · obtain ⟨a,y,rfl⟩ := pair
    cases rep with
    | bool get | num get | text get | amount get | ratio get | list get | rows get =>
      rw [node] at get
      cases Option.some.inj get
    | range get first second =>
      rw [node] at get
      cases Option.some.inj get
      cases shape with
      | @range r _ _ lhs rhs =>
        cases r with
        | measure m' =>
          obtain ⟨_,idx⟩ := reqValRep_node second
          cases lhs with
          | amount =>
            cases first with
            | amount rawLeft =>
              exact .inl ⟨(fun h => by cases h),by simp [paths.try_element,vec_index_ok rawLeft,vec_index_ok idx]⟩
          | ratio =>
            cases first with
            | ratio rawLeft =>
              exact .inl ⟨(fun h => by cases h),by simp [paths.try_element,vec_index_ok rawLeft,vec_index_ok idx]⟩
        | number =>
          cases lhs with | number fitsX =>
          cases rhs with | number fitsY =>
          cases first with | num left wfX eqX =>
          cases second with | num right wfY eqY =>
          have vx := Rational.valid_iff.mpr ⟨wfX,by rw [eqX]; exact fitsX⟩
          have vy := Rational.valid_iff.mpr ⟨wfY,by rw [eqY]; exact fitsY⟩
          cases e <;> try exact False.elim typed
          rename_i r
          cases r <;> try exact False.elim typed
          obtain ⟨id,out,trace,read⟩ := number_range
            (memo := memo) (known := known) (src := src) env node left right vx vy room
          obtain ⟨_,charge,next,call⟩ := b.range_pair (bound := bound)
            width here paid env.2.2.1 room (by omega) left right vx vy trace
          refine .inr ⟨_,.range charge,next,?_⟩
          rcases call with ⟨result,alive,pass⟩ | refusal
          · exact .inl ⟨id,out,result,read,alive,pass⟩
          · exact .inr refusal
  have simple : paths.try_element host ctx h raw state = paths.try_scalar host h raw state := by
    cases raw <;> first | rfl | exact (pair ⟨_,_,rfl⟩).elim
  rw [simple]
  obtain ⟨_,found,delivery⟩ := b.supplied_scalar (src := src) width here paid env.2.2.1 (by omega)
    (by omega : h.cells.val.length ≤ bound) typed rep fit shape known memo (by
      intro a b hit; rw [node] at hit; exact pair ⟨a,b,Option.some.inj hit⟩)
  rw [node] at found
  cases Option.some.inj found
  rcases delivery with other | ⟨_,charge,next,result⟩
  · exact .inl other
  refine .inr ⟨_,.scalar charge,next,?_⟩
  rcases result with done | ⟨reason,denied,stop⟩
  · exact .inl done
  · exact .inr ⟨reason,h,denied,heapExtends_refl _,env.2.2.1,stop⟩

end Lemma.Ir.Execution
