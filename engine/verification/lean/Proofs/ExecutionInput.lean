module
public import Proofs.ExecutionInputList
public import Proofs.ExecutionRatioList
public import Proofs.ExecutionMeasuredItem
public import Proofs.Machine.KnownValue
public import Proofs.Machine.TreeRoom
public import Proofs.Encode.Request

/-! The declaration determines whether a supplied list is independent.
For a numeric interval the cost of the pair covers both endpoint reads
as well as the ordered result on each visit. -/

@[expose] public section
open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution
open Lemma.eval PlanRoom Lists Lemma.Machine

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {h : heap.Heap} {ctx : context.Ctx} {c : Ctx}
    {memo : outcome.Memo} {e : ir.syntax.Elem} {E : Elem}
    {bound : Nat} {f i d l : Usize}

private theorem independent_list (typed : ElemRep e E) :
    (Independent E ∧ (gvrSup f i d l e).independent_list = ok true) ∨
    (gvrSup f i d l e).independent_list = ok false := by
  cases e <;> try exact .inr rfl
  case Range r =>
    cases r
    case Measure => exact .inr rfl
    cases E <;> try exact False.elim typed
    rename_i r
    cases r <;> first | exact .inl ⟨.range,rfl⟩ | exact False.elim typed
  all_goals
    cases E <;> first | exact False.elim typed | exact .inl ⟨by constructor,rfl⟩

private theorem ratio_list_type (typed : ElemRep e E) :
    (RatioItem E ∧ (gvrSup f i d l e).ratio_list = ok true) ∨
    (gvrSup f i d l e).ratio_list = ok false := by
  cases e <;> try exact .inr rfl
  case Measure m =>
    cases m <;> try exact .inr rfl
    cases E <;> try exact False.elim typed
    rename_i measure
    cases measure <;> first | exact .inl ⟨.scalar,rfl⟩ | exact False.elim typed
  case Range r =>
    cases r <;> try exact .inr rfl
    rename_i m
    cases m <;> try exact .inr rfl
    cases E <;> try exact False.elim typed
    rename_i rr
    cases rr <;> try exact False.elim typed
    rename_i measure
    cases measure <;> first | exact .inl ⟨.interval,rfl⟩ | exact False.elim typed

private theorem list_budget {vs : List ReqVal} {defId label : Nat}
    (typed : ElemRep e E) (shape : ∀ v ∈ vs, Shape c defId label (.elem E) v) :
    2 * (itemCells e * vs.length) ≤ ReqVal.costs vs := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have step : 2 * itemCells e ≤ v.cost := by
      have low := QueryWorld.cost_pos v
      have shaped := shape v (by simp)
      cases e <;> try (change 2 * 1 ≤ v.cost; omega)
      case Measure m =>
        cases m
        case Dimension => change 2 * 1 ≤ v.cost; omega
        cases E <;> try exact False.elim typed
        rename_i m
        cases m <;> try exact False.elim typed
        cases shaped
        exact (by decide : 2 * 11 ≤ 24)
      case Range r =>
        cases E <;> try exact False.elim typed
        rename_i rr
        cases r
        case Number =>
          cases shaped
          simp [itemCells,ReqVal.cost]; omega
        case Measure m =>
          cases m
          case Dimension => change 2 * 1 ≤ v.cost; omega
          cases rr <;> try exact False.elim typed
          rename_i m
          cases m <;> try exact False.elim typed
          cases shaped with
          | range left right =>
            cases left
            cases right
            exact (by decide : 2 * 23 ≤ 64)
    have tail := ih (fun x mem => shape x (List.mem_cons_of_mem _ mem))
    simp only [ReqVal.costs,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

def MeasuredType : Ty → Prop
  | .list E | .elem E => MeasuredItem E
  | .keyed _ _ => False

private theorem measured_list_type (typed : ElemRep e E) (data : E.NoInstance)
    (other : (gvrSup f i d l e).ratio_list = ok false)
    (off : (gvrSup f i d l e).independent_list = ok false) : MeasuredItem E := by
  have notIndependent : (gvrSup f i d l e).independent_list ≠ ok true := by simp [off]
  have notRatio : (gvrSup f i d l e).ratio_list ≠ ok true := by simp [other]
  cases e <;> try exact (notIndependent rfl).elim
  case Measure m =>
    cases m <;> try exact (notRatio rfl).elim
    cases E <;> try exact False.elim typed
    rename_i k
    cases k <;> first | exact .amount | exact False.elim typed
  case Range r =>
    cases r <;> try exact (notIndependent rfl).elim
    rename_i m
    cases m <;> try exact (notRatio rfl).elim
    cases E <;> try exact False.elim typed
    rename_i k
    cases k <;> try exact False.elim typed
    rename_i w
    cases w <;> first | exact .interval | exact False.elim typed
  all_goals cases E <;> first | exact False.elim typed | exact False.elim data

theorem StrictHost.input (b : StrictHost host m live)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {es : List Entry} (model : StepEnvCore ctx h c memo es) (small : CellsSmall h)
    {src : given.Sup} {rv : Usize} {known : given.KnownPaths} {raw : request.ReqVal}
    {Φ : Frame} {label : Nat} {t : Ty} {value : ReqVal} {key : Key}
    (room : HeapStepRoom h) (le : h.cells.val.length + value.cost ≤ bound)
    (member : SupRep ctx.program.exprs.nodes.val h src Φ Φ.instance label t)
    (decl : ∃ (D : Definition) (m : MemberDecl),
      c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member label = some m)
    (rep : ReqValRep ctx.request.values.val h rv.val value)
    (fit : ReqStepRoom value) (shape : Shape c Φ.instance.definition label t value)
    (node : ctx.request.values.val[rv.val]? = some raw)
    (found : c.req key = some value) (budget : c.requestIndex ≤ bound)
    (routes : KnownRep ctx.program.exprs.nodes.val h c (Memo.ofEntries es)
      (Shape c Φ.instance.definition label t value) known value)
    (ordinary : ¬ ∃ n, raw = .Rows n)
    (ratio : ¬ ∃ q k, raw = .Ratio q k)
    (interval : ¬ ∃ a d, raw = .Range a d ∧ src.ty = .Elem (.Range (.Measure .Ratio)))
    (cursor : Usize) :
    (∃ items, raw = .List items ∧ src.ratio_list = ok true ∧
      ∃ writes, InputListCost bound writes ∧ ∃ next,
        (∃ o out, paths.try_ratio_list host ctx h src items.deref cursor state = ok (.Ok o,out,next) ∧
          given.reads_top ctx h memo known src rv cursor = ok (.Done (alloc.vec.Vec.new _) o,out) ∧
          live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
        ∃ reason part, paths.try_ratio_list host ctx h src items.deref cursor state = ok (.Err reason,part,next) ∧
          HeapExtends h part ∧ WfHeap ctx.program.exprs.nodes.val part ∧
          GrowthStop m (prior ++ writes) reason) ∨
    (∀ items, raw = .List items → src.ratio_list = ok false) ∧
    let call := paths.try_input host ctx h src raw cursor state
    (MeasuredType t ∧ call = ok (.Ok none,h,state)) ∨
    ∃ writes, InputListCost bound writes ∧ ∃ next,
      (∃ id out, call = ok (.Ok (some id),out,next) ∧
        given.reads_top ctx h memo known src rv cursor = ok (.Done (alloc.vec.Vec.new _) (.Val id),out) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason part, call = ok (.Err reason,part,next) ∧
        HeapExtends h part ∧ WfHeap ctx.program.exprs.nodes.val part ∧
        GrowthStop m (prior ++ writes) reason := by
  dsimp only
  have typed := member.2.2.2.2.2
  obtain ⟨check,inspect,iff⟩ := gs_shape_top gvSizeRow_proof gvUnitRank_proof gvMemberRank_proof
    model src Φ.instance label t member.2.2.2.1.1 member.2.2.2.2.1.1 decl typed rv.val raw value
    rep node (model.2.2.1.2.2.1.2 _ _ found).2 routes
  obtain rfl := iff.mpr shape
  have valid : given.shape_top ctx known src raw = ok true := by
    simp [given.shape_top,inspect.direct,given.direct_shape,uncurry]
  have indexed : ∀ y, ReqVal.Sub y value → y.index ≤ bound := fun y sub =>
    ((Encode.requestIndex_spec model.2.2.1.2.2.1).2 y ⟨key,value,found,sub⟩).trans budget
  simp only [given.reads_top,vec_index_ok node,valid,bind_ok,ite_true]
  cases t with
  | keyed => cases shape
  | elem E =>
    obtain ⟨e,ty,element⟩ : ∃ e, src.ty = .Elem e ∧ ElemRep e E := by
      cases eq : src.ty <;> rw [eq] at typed
      case Elem e => exact ⟨e,rfl,typed⟩
      all_goals exact False.elim typed
    have slack := room.slack
    have low := QueryWorld.cost_pos value
    have eq : paths.try_input host ctx h src raw cursor state =
        paths.try_element host ctx h raw state := by
      cases raw <;> simp [paths.try_input,given.Sup.independent_list,ty]
    refine .inr ⟨fun _ _ => ?_,?_⟩
    · simp [given.Sup.ratio_list,ty]
    rw [eq,ty]
    obtain ⟨dependent,none⟩ | ⟨_,cost,next,read⟩ :=
      b.element (src := src) width here paid (ga_pure model small) (by omega)
        (by omega : h.cells.val.length + 2 ≤ bound) element rep (indexed _ .refl)
        shape node known memo
    · refine .inl ⟨?_,none⟩
      change MeasuredItem E
      cases shape with
      | boolean => exact (dependent .boolean).elim
      | number => exact (dependent .number).elim
      | text => exact (dependent .text).elim
      | amount => exact .amount
      | ratio =>
        cases rep with
        | ratio get _ _ => exact (ratio ⟨_,_,Option.some.inj (node.symm.trans get)⟩).elim
      | @range r x y left right =>
        cases r with
        | number => exact (dependent .range).elim
        | measure m =>
          cases m with
          | dimension => exact .interval
          | ratio =>
            cases rep with
            | range get _ _ =>
              refine (interval ⟨_,_,Option.some.inj (node.symm.trans get),?_⟩).elim
              rw [ty]
              cases e <;> try exact False.elim element
              rename_i r
              cases r <;> try exact False.elim element
              rename_i m
              cases m <;> first | rfl | exact False.elim element
    refine .inr ⟨_,.item (.plain cost),next,?_⟩
    rcases read with ⟨id,out,result,got,current,pass⟩ | denied
    · exact .inl ⟨id,out,result,got.read,current,pass⟩
    · exact .inr denied
  | list E =>
    cases shape with
    | rowsInst | rowsRow =>
      cases rep with
      | rows get => rw [node] at get; exact (ordinary ⟨_,Option.some.inj get⟩).elim
    | @list _ vs noInst each =>
      cases rep with
      | @list _ items _ get related =>
      rw [node] at get
      cases Option.some.inj get
      obtain ⟨f,i,d,l,ty⟩ := src
      cases ty <;> try exact False.elim typed
      rename_i e
      have element : ElemRep e E := typed
      have data : ∀ {K : Elem → Prop}, K E → IndependentList K ctx h c memo f i d l e items bound := by
        intro K ind
        refine ⟨⟨es,model⟩,small,Φ,label,E,ind,element,member,decl,?_⟩
        intro u mem
        obtain ⟨j,atItem⟩ := List.mem_iff_getElem?.mp mem
        have atBoth := given_forall₂_getElem? related j
        have atId : (ids items)[j]? = some u.val := by simp [ids,atItem]
        rw [atId] at atBoth
        cases atValue : vs[j]? with
        | none => rw [atValue] at atBoth; exact atBoth.elim
        | some x =>
          rw [atValue] at atBoth
          have included := List.mem_of_getElem? atValue
          exact ⟨x,atBoth,each x included,indexed x (.single included)⟩
      have length : items.val.length = vs.length := by simpa [ids] using related.length_eq
      have maxLen : vs.length ≤ stepRoom := (fit _ .refl).1
      have reserve := list_budget element each
      simp only [ReqVal.cost] at le
      have enough : h.cells.val.length + 2 * (itemCells e * items.val.length) +
          items.val.length + 64 ≤ Usize.max := by
        unfold HeapStepRoom at room
        have : 4294967295 ≤ Usize.max := by scalar_tac
        have maxCells : itemCells e ≤ 23 := by
          cases e <;> try (change 1 ≤ 23; decide)
          case Measure m => cases m <;> simp [itemCells]
          case Range r => cases r <;> simp [itemCells]; split <;> decide
        have := Nat.mul_le_mul_right items.val.length maxCells
        omega
      rcases ratio_list_type (f := f) (i := i) (d := d) (l := l) element with ⟨r,test⟩ | normal
      · refine .inl ⟨items,rfl,test,?_⟩
        exact b.ratio_list width here paid (data r) known cursor (by omega) enough (by rw [length]; omega)
      refine .inr ⟨fun _ _ => normal,?_⟩
      rcases independent_list (f := f) (i := i) (d := d) (l := l) element with ⟨ind,plain⟩ | off
      case inr =>
        refine .inl ⟨measured_list_type element noInst normal off,?_⟩
        change (given.Sup.mk f i d l (.List e)).independent_list = _ at off
        simp [paths.try_input,off,paths.try_element,paths.try_scalar]
      refine .inr ?_
      exact b.input_list width here paid (data ind) known cursor plain (by omega) enough (by rw [length]; omega)

end Lemma.Ir.Execution
