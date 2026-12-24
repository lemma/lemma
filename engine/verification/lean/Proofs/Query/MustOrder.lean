module
public import Specification.Ir.MustOrder
public import Proofs.Query.MustPublic

/-! **The keys of `must` at an inspection, as a list** (`Specification/Ir/MustOrder.lean`).
`MustCorrect` says which keys `must` returns. `MustScanOrdered` says in which order it returns them
at an inspection: it gives the path ids of `InspectionScan.met` of the memo up to the entry of the
place, in that order (`mustScanOrdered_holds`). The scan keeps the list in its loop: every visit
leaves the list of the keys as it is or adds one path id at its end (`Stepped`), and `Listed` holds
the list of the specification beside `Ready`. The order at any other place is not stated. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.InspectionScan

variable {P : Program} {π : Place} {e : Entry} {es : List Entry} {k : Key}

/-- A place is a leaf of one key. -/
theorem leaf_unique {π : Place} {k k' : Key} (a : Leaf π k) (b : Leaf π k') : k = k' := by
  obtain ⟨l,ea,-,rfl⟩ := a
  obtain ⟨l',eb,-,rfl⟩ := b
  rw [ea] at eb
  cases eb
  rfl

/-- An entry that is not waiting or is no leaf adds no key. -/
theorem met_skip (h : ¬ (e.place ∈ (run P es π).waiting ∧ ∃ k, Leaf e.place k)) :
    met P π (e :: es) = met P π es := by
  rw [met, dite_eq_right h]

/-- A waiting leaf whose key the list holds adds no key. -/
theorem met_seen (wait : e.place ∈ (run P es π).waiting) (leaf : Leaf e.place k)
    (old : k ∈ met P π es) : met P π (e :: es) = met P π es := by
  have h : e.place ∈ (run P es π).waiting ∧ ∃ k, Leaf e.place k := ⟨wait,k,leaf⟩
  have same : h.2.choose = k := leaf_unique h.2.choose_spec leaf
  rw [met, dite_eq_left h]
  simp only [same, ite_eq_left old]

/-- A waiting leaf whose key the list lacks adds its key at the end. -/
theorem met_new (wait : e.place ∈ (run P es π).waiting) (leaf : Leaf e.place k)
    (fresh : k ∉ met P π es) : met P π (e :: es) = met P π es ++ [k] := by
  have h : e.place ∈ (run P es π).waiting ∧ ∃ k, Leaf e.place k := ⟨wait,k,leaf⟩
  have same : h.2.choose = k := leaf_unique h.2.choose_spec leaf
  rw [met, dite_eq_left h]
  simp only [same, ite_eq_right fresh]

end Lemma.Ir.InspectionScan

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval PlanRoom query.inspection query.machine plan.occurrences.Direct.Insts QueryMust
open QueryGraph QueryTable

variable {ctx : eval.context.Ctx} {memo : outcome.Memo} {es : List Entry} {c : Ctx}
    {keys : Set Key} {bound : Nat} {nodes : List ir.program.Node}

/-- The entries from the cursor to the root, with the entry at the cursor in front. -/
theorem window_cons {m n : Nat} {e : Entry} (get : es[n]? = some e) (lt : n < m) :
    (es.take m).drop n = e :: (es.take m).drop (n+1) := by
  have taken : (es.take m)[n]? = some e := by rw [List.getElem?_take_of_lt lt, get]
  obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp taken
  rw [List.drop_eq_getElem_cons inside, eq]

/-- In a well formed heap a list of path ids holds an id exactly when the list of their keys holds
its key. -/
theorem forall₂_path_mem {heap : heap.Heap} (wf : WfHeap nodes heap) {xs : List Nat}
    {ks : List Key} (all : List.Forall₂ (fun i k => PathRep heap i k) xs ks) {i : Nat} {k : Key}
    (path : PathRep heap i k) : i ∈ xs ↔ k ∈ ks := by
  have inj := (wfHeap_iff.mp wf).2.1.path
  induction all with
  | nil => simp
  | @cons a b l l' hab _ ih =>
    simp only [List.mem_cons, ih]
    constructor
    · rintro (rfl | hit)
      · exact .inl (given_pathRep_functional path hab)
      · exact .inr hit
    · rintro (rfl | hit)
      · exact .inl (inj _ _ _ path hab)
      · exact .inr hit

/-- Two related lists stay related with one related pair more at their ends. -/
theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} {a : α} {b : β}
    (all : List.Forall₂ R xs ys) (last : R a b) : List.Forall₂ R (xs ++ [a]) (ys ++ [b]) := by
  induction all with
  | nil => exact .cons last .nil
  | cons head _ ih => exact .cons head ih

/-- The scan between the root and the cursor, as the specification has it: the front of the state
after the entries from the cursor to the root (the root is the last of the first `m` entries), and
the path ids of the keys of the scan as the list `met` of those entries, in its order. -/
def Listed (c : Ctx) (π : Place) (es : List Entry) (m n : Nat) (scan : query.inspection.Scan)
    (h : heap.Heap) : Prop :=
  InspectionMarks.Front es n (InspectionScan.run c.prog ((es.take m).drop n) π) scan h ∧
  List.Forall₂ (fun i k => PathRep h i k) (scan.keys.items.val.map (·.val))
    (InspectionScan.met c.prog π ((es.take m).drop n))

theorem Listed.initial {h : heap.Heap} {e : Entry} {root : Usize}
    {flags : alloc.vec.Vec Bool} {ids : query.table.IdSet}
    (answer : IsAnswer c es) (get : es[root.val]? = some e)
    (blank : flags.val = List.replicate (root.val+1) false) (empty : IdSetRep ids []) :
    Listed c e.place es (root.val+1) (root.val+1) ⟨flags.set root true,ids⟩ h := by
  have nothing : (es.take (root.val+1)).drop (root.val+1) = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
  unfold Listed
  rw [nothing]
  refine ⟨front_initial answer get blank empty,?_⟩
  change List.Forall₂ _ (ids.items.val.map (·.val)) _
  rw [empty.1, InspectionScan.met]
  exact .nil

theorem Listed.skip {m n : Nat} {π : Place} {scan : query.inspection.Scan} {h : heap.Heap}
    {e : Entry} (listed : Listed c π es m (n+1) scan h) (get : es[n]? = some e) (lt : n < m)
    (off : scan.marks.val[n]? = some false) : Listed c π es m n scan h := by
  obtain ⟨front,held⟩ := listed
  have absent : e.place ∉ (InspectionScan.run c.prog ((es.take m).drop (n+1)) π).waiting :=
    fun active => by
      have := (front.marked n e (by omega) get).mpr active
      simp [off] at this
  unfold Listed
  rw [window_cons get lt, InspectionScan.met_skip (P := c.prog) (π := π) (e := e)
    (es := (es.take m).drop (n+1)) (fun both => absent both.1)]
  exact ⟨front.skip get off c.prog,held⟩

theorem Listed.advance {m n : Nat} {π : Place} {scan dst : query.inspection.Scan}
    {h out : heap.Heap} {e : Entry} (listed : Listed c π es m (n+1) scan h)
    (get : es[n]? = some e) (lt : n < m) (onMark : scan.marks.val[n]? = some true)
    (wf : WfHeap nodes out) (ext : HeapExtends h out) (stepped : Stepped c es n scan dst h out) :
    Listed c π es m n dst out := by
  obtain ⟨front,held⟩ := listed
  obtain ⟨move,change⟩ := stepped e get
  have active := (front.marked n e (by omega) get).mp onMark
  have later : List.Forall₂ (fun i k => PathRep out i k) (scan.keys.items.val.map (·.val))
      (InspectionScan.met c.prog π ((es.take m).drop (n+1))) :=
    held.imp fun _ _ path => pathRep_mono ext path
  unfold Listed
  rw [window_cons get lt]
  refine ⟨move _ front,?_⟩
  rcases change with ⟨noLeaf,same⟩ | ⟨i,k,leaf,path,items⟩
  · rw [InspectionScan.met_skip (P := c.prog) (π := π) (e := e) (es := (es.take m).drop (n+1))
      (fun both => both.2.elim noLeaf), same]
    exact later
  · by_cases old : k ∈ InspectionScan.met c.prog π ((es.take m).drop (n+1))
    · have seen : i.val ∈ scan.keys.items.val.map (·.val) :=
        (forall₂_path_mem wf later path).mpr old
      rw [ite_eq_left seen] at items
      rw [InspectionScan.met_seen active leaf old, items]
      exact later
    · have fresh : i.val ∉ scan.keys.items.val.map (·.val) :=
        fun hit => old ((forall₂_path_mem wf later path).mp hit)
      rw [ite_eq_right fresh] at items
      rw [InspectionScan.met_new active leaf old, items]
      exact forall₂_snoc later path

/-- A successful scan returns the path ids of `met` of the first `m` entries, in its order. -/
def ScanListed (c : Ctx) (π : Place) (es : List Entry) (m : Nat) (r : ScanOutput Unit) : Prop :=
  match r.1 with
  | .Ok ids => List.Forall₂ (fun i k => PathRep r.2.1 i k) (ids.items.val.map (·.val))
      (InspectionScan.met c.prog π (es.take m))
  | .Err _ => True

theorem ordered_loop {n : Usize} {scan : query.inspection.Scan} {h : heap.Heap} {π : Place} {m : Nat}
    (valid : Ready ctx.program.exprs.nodes.val c es memo bound keys n.val scan h)
    (listed : Listed c π es m n.val scan h) (below : n.val ≤ m)
    (answer : IsAnswer c es) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (prog : ProgramRep ctx.program c.prog) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (small : ∀ a ∈ es, a.place.expr.strictParts.length ≤ Usize.max) :
    try_scan_loop Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
      Lemma_irEvalStepsApplicationBuffer ctx.program ctx.annotations ctx.tables ctx.request
      h memo () n scan ⦃ ScanListed c π es m ⦄ := by
  unfold try_scan_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases positive : n > 0#usize
  case neg =>
    have zero : n.val = 0 := by scalar_tac
    rw [zero] at listed
    simp only [try_scan_loop.body,positive,↓reduceIte,bind_ok,spec_ok]
    exact listed.2
  have pos : 1 ≤ n.val := by scalar_tac
  obtain ⟨j,sub,eq⟩ := gv_sub1 n pos
  have lower : j.val < n.val := by omega
  rw [show n.val = j.val + 1 by omega] at valid listed
  obtain ⟨index,entry⟩ := valid.size
  have inside : j.val < es.length := valid.1
  have mark := List.getElem?_eq_getElem (show j.val < scan.marks.val.length from index)
  have read := List.getElem?_eq_getElem (show j.val < memo.entries.val.length from entry)
  simp only [try_scan_loop.body,positive,↓reduceIte,sub,bind_ok,vec_index_ok mark]
  cases flag : scan.marks.val[j.val]
  case false =>
    rw [flag] at mark
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok]
    exact ordered_loop (n := j) (valid.skip mark)
      (listed.skip (List.getElem?_eq_getElem inside) (by omega) mark) (by omega)
      answer exprs prog tables small
  case true =>
    rw [flag] at mark
    obtain ⟨⟨⟨Φ,x⟩,res,rs⟩,he,link⟩ := Lemma.Ir.forall₂_getElem? valid.2.2.1.1 read
    obtain ⟨⟨r,dst,out,u⟩,run,okStep⟩ := spec_imp_exists (direct_step valid answer he mark exprs
      link.1 prog tables (small _ (List.mem_of_getElem? he)))
    cases u
    simp only [↓reduceIte,vec_index_ok read,bind_ok,run,uncurry]
    cases r with
    | Err reason =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
      exact trivial
    | Ok =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      obtain ⟨ext,next,stepped⟩ := okStep
      exact ordered_loop (n := j) next
        (listed.advance he (by omega) mark next.2.1 ext.1 stepped) (by omega)
        answer exprs prog tables small
termination_by n.val

theorem ordered_scan {h : heap.Heap} {root : Usize} {e : Entry} (answer : IsAnswer c es)
    (get : es[root.val]? = some e)
    (wf : WfHeap ctx.program.exprs.nodes.val h) (rep : MemoRep c ctx.program.exprs.nodes.val h memo es)
    (exprs : WfExprs ctx.program.exprs.nodes.val)
    (prog : ProgramRep ctx.program c.prog) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (small : ∀ a ∈ es, a.place.expr.strictParts.length ≤ Usize.max) :
    ∀ {amount : Nat}, Credit c.prog es (root.val+1) ⟨{e.place},∅⟩ h.cells.val.length amount →
    try_scan Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
      Lemma_irEvalStepsApplicationBuffer (Lemma_irPlanPremisesTableBuffer _)
      ctx h memo root () ⦃ ScanListed c e.place es (root.val+1) ⦄ := by
  intro amount credit
  have within := (List.getElem?_eq_some_iff.mp get).1
  have cap : es.length ≤ Usize.max := rep.1.length_eq ▸ memo.entries.property
  obtain ⟨len,inc,eq⟩ := ga_add_one root (by omega)
  obtain ⟨v,filled,blank⟩ := spec_imp_exists (unmarked_spec len)
  obtain ⟨ids,plain,empty⟩ := spec_imp_exists idSet_new_spec
  rw [eq] at blank
  have last : v.val[root.val]? = some false := by simp [blank]
  have init := Ready.initial answer get
    wf rep credit blank empty
  have start : Listed c e.place es (root.val+1) len.val ⟨v.set root true,ids⟩ h := by
    rw [eq]
    exact Listed.initial answer get blank empty
  rw [← eq] at init
  unfold try_scan
  simp only [inc,bind_ok,Lemma_irPlanPremisesTableBuffer.fresh,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,filled,direct_new_ids,plain,vec_index_mut_ok last]
  exact ordered_loop (n := len) init start (by omega) answer exprs prog tables small

/-- A successful inspection returns the path ids of `met` of the first `m` entries, in its order. -/
def KeysListed (c : Ctx) (π : Place) (es : List Entry) (m : Nat) (r : Output Unit) : Prop :=
  match r.1 with
  | .Ok output => ∃ ids : query.table.IdSet, output = .Keys ids.items ∧
      List.Forall₂ (fun i k => PathRep r.2.1 i k) (ids.items.val.map (·.val))
        (InspectionScan.met c.prog π (es.take m))
  | .Err _ => True

/-- **The inspection returns its keys in the order of the scan.** -/
theorem ordered {h : heap.Heap} {root : Usize} {e : Entry} (answer : IsAnswer c es)
    (get : es[root.val]? = some e)
    (wf : WfHeap ctx.program.exprs.nodes.val h) (rep : MemoRep c ctx.program.exprs.nodes.val h memo es)
    (exprs : WfExprs ctx.program.exprs.nodes.val)
    (prog : ProgramRep ctx.program c.prog) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (small : ∀ a ∈ es, a.place.expr.strictParts.length ≤ Usize.max) :
    ∀ {amount : Nat}, Credit c.prog es (root.val+1) ⟨{e.place},∅⟩ h.cells.val.length amount →
    try_inspection Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
      Lemma_irEvalStepsApplicationBuffer (Lemma_irPlanPremisesTableBuffer _)
      ctx h memo root () ⦃ KeysListed c e.place es (root.val+1) ⦄ := by
  intro amount credit
  unfold try_inspection
  refine spec_bind (ordered_scan answer get wf rep exprs prog tables small credit) ?_
  rintro ⟨r,out,⟨⟩⟩ result
  cases r with
  | Err reason =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact trivial
  | Ok ids =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,spec_ok]
    exact ⟨ids,rfl,result⟩

end Lemma.Ir.Execution.Inspection

namespace Lemma.Link.QueryContract

open Lemma.Ir Lemma.Size
open Lemma.Link.QueryTop Lemma.Link.HeapSpec Execution.Conditions

/-- **`must` at an inspection returns the keys of the scan, in its order.** -/
theorem must_scan_ordered {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) (inspects : probe π.expr = true) :
    eval.must ctx heap1 memo place ⦃ r => ∀ mk, r.1 = .Ok mk → ∃ ks n e, mk = .Keys ks ∧
      es[n]? = some e ∧ e.place = π ∧
      List.Forall₂ (fun (i : Usize) k => PathRep r.2 i.val k) ks.val
        (InspectionScan.met c.prog π (es.take (n+1))) ⦄ := by
  obtain ⟨i,e,found,get,eq⟩ := located hin
  rw [select_must hin.place found]
  rw [ite_eq_left inspects]
  have allowance := inspection_budget c π
  have count := Execution.Inspection.place_bound hin.setup hin.total hin.entry (i.val+1)
  have credit : Execution.Inspection.Credit c.prog es (i.val+1) ⟨{e.place},∅⟩
      heap1.cells.val.length (heap1.cells.val.length + mustCost c π) := by
    refine ⟨Execution.Inspection.Scope π.frame,Execution.Inspection.scope_closed _ _,?_,by omega⟩
    intro q hq
    have same : q = e.place := hq
    rw [same,eq]
    exact .inl .refl
  obtain ⟨⟨r,h,t⟩,run,res⟩ := spec_imp_exists (Execution.Inspection.ordered hin.total.1 get
    hin.wf.2.2.1 hin.memo hin.wf.1.1 hin.rep.1 hin.wf.2.2.2.2 (entry_small hin) credit)
  simp only [run,uncurry,bind_ok,spec_ok]
  intro mk hit
  cases r with
  | Err reason => cases hit
  | Ok output =>
    obtain ⟨ids,rfl,held⟩ := res
    cases hit
    rw [← eq]
    exact ⟨ids.items,i.val,e,rfl,get,rfl,List.forall₂_map_left_iff.mp held⟩

/-- **The keys of `must` at an inspection, as a list**: the path ids that `must` returns stand, in
their order, for `InspectionScan.met` of the memo up to the entry of the place. -/
def MustScanOrdered : Prop :=
  ∀ ctx heap c memo es place π, QueryInputs ctx heap c memo es place π → probe π.expr = true →
    ∀ mk heap2, eval.must ctx heap memo place = .ok (.Ok mk, heap2) →
      ∃ ks n e, mk = .Keys ks ∧ es[n]? = some e ∧ e.place = π ∧
        List.Forall₂ (fun (i : Usize) k => PathRep heap2 i.val k) ks.val
          (InspectionScan.met c.prog π (es.take (n+1)))

theorem mustScanOrdered_holds : MustScanOrdered := by
  intro ctx heap c memo es place π hin inspects mk heap2 call
  exact (post_spec (must_scan_ordered hin inspects)).out call mk rfl

/-- The keys of `InspectionScan.met` are the keys of `RequiredKey`: the membership that `MustGood`
states, from the list. -/
theorem must_scan_members {c : Ctx} {π : Place}
    {ks : alloc.vec.Vec Usize} {heap2 : eval.heap.Heap} {xs : List Key}
    (good : MustGood c π heap2 (.Keys ks))
    (listed : List.Forall₂ (fun (i : Usize) k => PathRep heap2 i.val k) ks.val xs) :
    ∀ k, RequiredKey c c.ann π k ↔ k ∈ xs :=
  good.2 xs listed

end Lemma.Link.QueryContract
