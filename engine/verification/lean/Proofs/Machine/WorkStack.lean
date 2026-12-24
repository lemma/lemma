module
public import Proofs.Machine.PlaceRoom
public import Proofs.Machine.ReferenceStep
public import Proofs.ExecutionApplication
public import Proofs.ExecutionJunctionStep
public import Proofs.ExecutionStrictStep
public import Proofs.ExecutionComparisonStep
public import Proofs.ExecutionEnd
public import Proofs.ExecutionSize
public import Proofs.ExecutionUnitStep
public import Proofs.ExecutionQuantifier
public import Proofs.ExecutionFilter
public import Proofs.ExecutionFind
public import Proofs.Machine.Interval
public import Proofs.Memo.Checked
public import Proofs.Reasons.BinderHost

/-! A checked work stack and a bounded work stack run the same machine. The
checked machine records stack, memo and expression storage in a single history. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.eval Lemma.Ir.Execution
open Lemma.Link Lemma.Ir

/-- A push that returns was of a stack below what a `usize` counts: it adds one to its height. -/
theorem stack_push_top {s r : stacks.PlaceStack} {p : stacks.Pending}
    (h : stacks.PlaceStack.push s p = ok r) : s.top.val < Usize.max := by
  unfold stacks.PlaceStack.push at h
  obtain ⟨v, _, h⟩ := (Lemma.Link.HeapSpec.bind_eq_ok ..).mp h
  obtain ⟨i1, hadd, _⟩ := (Lemma.Link.HeapSpec.bind_eq_ok ..).mp h
  have := UScalar.add_equiv s.top 1#usize
  rw [hadd] at this
  simp at this
  scalar_tac

private theorem not_literal {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    {node : ir.program.Node} (expression : ExprRep nodes i e) (read : nodes[i]? = some node)
    (missing : ¬ ∃ n, literalWords e = some n) :
    (∀ b, node ≠ .Boolean b) ∧ (∀ r, node ≠ .Number r) ∧ (∀ t, node ≠ .Text t) := by
  cases expression <;> simp_all [literalWords] <;> subst node <;> simp

private theorem not_reference {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    {node : ir.program.Node} (expression : ExprRep nodes i e) (read : nodes[i]? = some node)
    (missing : ¬ References e) :
    node ≠ .SelfInstance ∧ (∀ l, node ≠ .Name l) ∧ (∀ k, node ≠ .Binder k) ∧
      (∀ e l ds ty, node ≠ .Project e l ds ty) ∧ (∀ d bs ty, node ≠ .Choose d bs ty) := by
  cases expression <;> simp_all [References,forwardLimit] <;> subst node <;> simp

private theorem application_operand {nodes : List ir.program.Node} {i : Nat} {e : Expr} {f n v}
    (expression : ExprRep nodes i e) (node : nodes[i]? = some (.Apply f n v)) :
    ∃ fl nl xs, e = .apply fl nl xs ∧ NatRep f fl ∧ NatRep n nl ∧ ArgsRep nodes v.val xs := by
  cases expression with
  | apply h hf hn he => rw [node] at h; cases h; exact ⟨_,_,_,rfl,hf,hn,he⟩
  | _ => simp_all

private theorem junction_operand {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    {v : alloc.vec.Vec Usize} {node} (expression : ExprRep nodes i e)
    (atNode : nodes[i]? = some node) (junction : node = .And v ∨ node = .Or v) :
    junctionLength e = some v.deref.val.length ∧
    ∃ xs, List.Forall₂ (fun (x : Usize) (e : Expr) => ExprRep nodes x.val e) v.deref.val xs := by
  cases expression with
  | @and _ _ xs found rep | @or _ _ xs found rep =>
    rw [atNode] at found
    cases found
    have same := rep.length_eq
    simp only [ids,List.length_map] at same
    rcases junction with eq | eq <;> cases eq
    exact ⟨by simp [junctionLength,deref_val,same],xs,by
      simpa [ids,s1_forall₂_map_left,deref_val] using rep⟩
  | _ => rcases junction with rfl | rfl <;> simp_all

private theorem lookup_operands {nodes : List ir.program.Node} {i : Nat} {e : Expr} {t v}
    (expression : ExprRep nodes i e) (node : nodes[i]? = some (.Lookup t v)) :
    ∃ x keys, e = .lookup x keys ∧ ExprRep nodes t.val x ∧
      List.Forall₂ (ExprRep nodes) (v.deref.val.map (·.val)) keys := by
  cases expression with
  | lookup h table keys =>
    rw [node] at h
    cases h
    exact ⟨_,_,rfl,table,by rw [deref_val]; exact keys⟩
  | _ => simp_all

private theorem violate_operands {nodes : List ir.program.Node} {i : Nat} {e : Expr} {g v t}
    (expression : ExprRep nodes i e) (node : nodes[i]? = some (.Violate g v t)) :
    strictArity e = some v.deref.val.length ∧
    ∃ xs, List.Forall₂ (ExprRep nodes) (v.deref.val.map (·.val)) xs := by
  cases expression with
  | violate h _ he _ =>
    rw [node] at h
    cases h
    have len := he.length_eq
    simp only [ids,List.length_map] at len
    exact ⟨by simp [strictArity,deref_val,len],_,by rw [deref_val]; exact he⟩
  | _ => simp_all

private theorem end_operand {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a}
    (expression : ExprRep nodes i e)
    (node : nodes[i]? = some (.First a) ∨ nodes[i]? = some (.Last a)) :
    strictArity e = some 2 ∧ ∃ x, ExprRep nodes a.val x := by
  rcases node with node | node
  · cases expression with
    | first hn hx => rw [hn] at node; cases node; exact ⟨rfl,_,hx⟩
    | _ => simp_all
  · cases expression with
    | last hn hx => rw [hn] at node; cases node; exact ⟨rfl,_,hx⟩
    | _ => simp_all

private theorem find_operands {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b}
    (expression : ExprRep nodes i e) (node : nodes[i]? = some (.Find a b)) :
    ∃ x y, e = .find x y ∧ ExprRep nodes a.val x ∧ ExprRep nodes b.val y := by
  cases expression with
  | find hn ha hb => rw [hn] at node; cases node; exact ⟨_,_,rfl,ha,hb⟩
  | _ => simp_all

private theorem map_operands {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b}
    (expression : ExprRep nodes i e) (node : nodes[i]? = some (.Map a b)) :
    ∃ x y, e = .map x y ∧ ExprRep nodes a.val x ∧ ExprRep nodes b.val y := by
  cases expression with
  | map hn ha hb => rw [hn] at node; cases node; exact ⟨_,_,rfl,ha,hb⟩
  | _ => simp_all

private theorem selection_operands {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b}
    (expression : ExprRep nodes i e)
    (node : nodes[i]? = some (.Filter a b) ∨ ∃ d, nodes[i]? = some (.Sort a b d)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧
      (e = .filter x y ∨ ∃ d, e = .sort x y d) := by
  rcases node with node | ⟨d,node⟩
  · cases expression with
    | filter hn ha hb => rw [hn] at node; cases node; exact ⟨_,_,ha,hb,.inl rfl⟩
    | _ => simp_all
  · cases expression with
    | sort hn ha hb => rw [hn] at node; cases node; exact ⟨_,_,ha,hb,.inr ⟨_,rfl⟩⟩
    | _ => simp_all

private theorem fold_operands {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b}
    {kind : steps_lists.Kind}
    (expression : ExprRep nodes i e)
    (node : (nodes[i]? = some (.Product a b) ∧ kind = .Product) ∨
      ∃ t, nodes[i]? = some (.Sum a b t) ∧ kind = .Sum t) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧
      (e = .product x y ∨ ∃ t, e = .sum x y t) ∧ FoldExpression kind e x y := by
  rcases node with ⟨node,rfl⟩ | ⟨t,node,rfl⟩
  · cases expression with
    | product hn ha hb => rw [hn] at node; cases node; exact ⟨_,_,ha,hb,.inl rfl,rfl⟩
    | _ => simp_all
  · cases expression with
    | sum hn ha hb ht =>
      rw [hn] at node
      cases node
      exact ⟨_,_,ha,hb,.inr ⟨_,rfl⟩,_,rfl,ht⟩
    | _ => simp_all

private theorem quantifier_operands {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b}
    (expression : ExprRep nodes i e)
    (node : nodes[i]? = some (.Any a b) ∨ nodes[i]? = some (.All a b)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧
      (e = .any x y ∧ nodes[i]? = some (.Any a b) ∨
       e = .all x y ∧ nodes[i]? = some (.All a b)) := by
  rcases node with node | node
  · cases expression with
    | any hn ha hb => rw [hn] at node; cases node; exact ⟨_,_,ha,hb,.inl ⟨rfl,hn⟩⟩
    | _ => simp_all
  · cases expression with
    | all hn ha hb => rw [hn] at node; cases node; exact ⟨_,_,ha,hb,.inr ⟨rfl,hn⟩⟩
    | _ => simp_all

private theorem keyed_operand {nodes : List ir.program.Node} {i : Nat} {e : Expr}
    {a : Usize} {index : Bool} (expression : ExprRep nodes i e)
    (node : nodes[i]? = some (if index then .Index a else .Unique a)) :
    ∃ x, e = Lists.keyedExpr index x ∧ ExprRep nodes a.val x := by
  cases index
  · cases expression with
    | unique hn hx => rw [hn] at node; cases node; exact ⟨_,rfl,hx⟩
    | _ => simp_all
  · cases expression with
    | index hn hx => rw [hn] at node; cases node; exact ⟨_,rfl,hx⟩
    | _ => simp_all

private theorem key_width {c : Ctx} {W : Nat} (setup : Setup c c.ann)
    (room : planWork c.prog c.ann ≤ W) : c.prog.maxKey ≤ W := by
  unfold Program.maxKey
  unfold planWork at room
  suffices ∀ ds : List Definition, ds ⊆ c.prog.definitions →
      (ds.map (·.key.length)).foldr max 0 ≤ W from this _ (by simp)
  intro ds
  induction ds with
  | nil => simp
  | cons d ds ih =>
    intro sub
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (sub (List.mem_cons_self (a := d) (l := ds)))
    have := key_count setup.planned.htyped hi
    exact max_le (show d.key.length ≤ W by omega) (ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)))

private theorem pair_operands {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a b}
    (expression : ExprRep nodes i e)
    (node : nodes[i]? = some (.Append a b) ∨ nodes[i]? = some (.Top a b)) :
    ∃ x y, ExprRep nodes a.val x ∧ ExprRep nodes b.val y ∧
      (e = .append x y ∧ nodes[i]? = some (.Append a b) ∨
       e = .top x y ∧ nodes[i]? = some (.Top a b)) := by
  rcases node with node | node
  · cases expression with
    | append hn ha hb => rw [hn] at node; cases node; exact ⟨_,_,ha,hb,.inl ⟨rfl,hn⟩⟩
    | _ => simp_all
  · cases expression with
    | top hn ha hb => rw [hn] at node; cases node; exact ⟨_,_,ha,hb,.inr ⟨rfl,hn⟩⟩
    | _ => simp_all

private theorem comparison_decision (op : ir.syntax.Op) :
    steps.compares op = ok (compares op.toIr) := by
  cases op <;> rfl

private theorem primitive_operands {nodes : List ir.program.Node} {i : Nat} {e : Expr} {v op}
    (expression : ExprRep nodes i e) (node : nodes[i]? = some (.Prim op v)) :
    ∃ xs, e = .prim op.toIr xs ∧ xs.length = v.deref.val.length ∧
      List.Forall₂ (ExprRep nodes) (v.deref.val.map (·.val)) xs := by
  cases expression with
  | @prim _ _ _ xs h he =>
    rw [node] at h
    cases h
    refine ⟨xs,by rw [F1.opIr_eq],?_,by rw [deref_val]; exact he⟩
    simpa [ids,deref_val] using he.length_eq.symm
  | _ => simp_all

private theorem list_operand {nodes : List ir.program.Node} {i : Nat} {e : Expr} {v t}
    (expression : ExprRep nodes i e) (node : nodes[i]? = some (.List v t)) :
    ∃ xs ty, e = .list xs ty ∧ List.Forall₂ (ExprRep nodes) (ids v) xs := by
  cases expression with
  | list h he _ => rw [node] at h; cases h; exact ⟨_,_,rfl,he⟩
  | _ => simp_all

private theorem unit_operand {nodes : List ir.program.Node} {i : Nat} {e : Expr} {v}
    (expression : ExprRep nodes i e) (node : nodes[i]? = some (.Unit v)) :
    ∃ fl, e = .unit fl ∧ FactorsRep nodes v.val fl := by
  cases expression with
  | unit h hf => rw [node] at h; cases h; exact ⟨_,rfl,hf⟩
  | _ => simp_all

private theorem scale_operand {nodes : List ir.program.Node} {i : Nat} {e : Expr} {m u : Usize}
    (expression : ExprRep nodes i e) (node : nodes[i]? = some (.SizeOf m u)) :
    strictArity e = some 1 ∧ ∃ x y, NatRep m x ∧ NatRep u y := by
  cases expression with
  | sizeOf hn hm hu => rw [hn] at node; cases node; exact ⟨rfl,_,_,hm,hu⟩
  | _ => simp_all

private theorem inspection_operand {nodes : List ir.program.Node} {i : Nat} {e : Expr} {a : Usize}
    (expression : ExprRep nodes i e) (node : nodes[i]? = some (.IsVeto a)) :
    ∃ x, e = .isVeto x ∧ ExprRep nodes a.val x := by
  cases expression with
  | isVeto h hx => rw [node] at h; cases h; exact ⟨_,rfl,hx⟩
  | _ => simp_all

structure WorkModel {S : Type} (ops : stacks.WorkStack S) where
  view : S → stacks.PlaceStack
  live : S → Prop
  stopped : Nat → storage.Stop → Prop
  startup : Nat → storage.Stop → Prop
  failed : List Entry → Nat → storage.Stop → Prop
  failed_of_stop : ∀ {E W reason}, stopped E.length reason → failed E W reason
  advance : ∀ (s : S) (ctx : context.Ctx) (h : heap.Heap) (memo : outcome.Memo)
    (np : paths.NamedPaths) (p : stacks.Pending) (keep : Bool) (es E : List Entry) (π : Place)
    (W : Nat) r named out, live s → ∀ {c : Ctx}, StepEnvCore ctx h c memo es →
    StepSide c (Memo.ofEntries es) π → IsAnswer c E →
    Encode.CtxAgree ctx c.prog c.ann → (∃ ps, PathsSpec.PathsInv ctx h c np.paths ps) →
    (Memo.ofEntries es).Le (Memo.ofEntries E) →
    (∃ qs As, FoundRep ctx.program.exprs.nodes.val h c (Memo.ofEntries es) np.index np.found.val qs As) →
    Lists.MemoReads ctx.program.exprs.nodes.val h memo es →
    PlaceRep ctx.program.exprs.nodes.val h p.place π → HeapStepRoom h →
    CellsSmall h → (∀ q o, Memo.ofEntries es q = some o → o.listLen * (c.prog.maxKey + 1) ≤ W) →
    suppliedCost c π ≤ W → π.expr.parts.length ≤ stepRoom → h.cells.val.length ≤ W →
    h.cells.val.length + suppliedCost c π + c.requestPaths ≤ W + np.found.val.length →
    c.requestIndex ≤ W → planWork c.prog c.ann ≤ W → NumsFit E → (∃ e ∈ E, e.place = π) →
    np.step ctx h memo p.place p.cursor keep = ok (r,named,out) →
    (∃ t, ops.step s ctx h memo np p keep = ok (r,t,out,named) ∧ live t ∧ view t = view s) ∨
      ∃ reason t partialHeap cache, ops.step s ctx h memo np p keep = ok (.Err reason,t,partialHeap,cache) ∧
        HeapExtends h partialHeap ∧ WfHeap ctx.program.exprs.nodes.val partialHeap ∧ failed E W reason
  places : ∀ s (n : Usize) B, live s → n.val ≤ B →
    ops.places s n ⦃ r => match r.1 with
      | .Err reason => startup B reason
      | .Ok v => v = alloc.vec.Vec.new outcome.Place ∧ live r.2 ∧ view r.2 = view s ⦄
  beginMemo : ∀ s (n : Usize) B memo, live s → n.val ≤ B → outcome.Memo.with_capacity n = ok memo →
    ops.memo s n ⦃ r => match r.1 with
      | .Err reason => startup B reason
      | .Ok out => out = memo ∧ live r.2 ∧ view r.2 = view s ⦄
  record : ∀ s (memo : outcome.Memo) (entry : outcome.Entry) B out,
    live s → memo.entries.val.length < B → memo.index_of entry.place = ok none →
    memo.push entry = ok out →
    ops.record s memo entry ⦃ r => match r.1 with
      | .Err reason => stopped B reason
      | .Ok _ => live r.2.1 ∧ view r.2.1 = view s ∧ r.2.2 = out ⦄
  weaken : ∀ a b reason, a ≤ b → stopped a reason → stopped b reason
  idle : ∀ s, ops.is_idle s = stacks.PlaceStack.is_empty (view s)
  remove : ∀ s p t, live s → stacks.PlaceStack.pop (view s) = ok (p,t) →
    ∃ next, ops.take s = ok (p,next) ∧ live next ∧ view next = t
  add : ∀ s p B, live s → (view s).top.val ≤ (view s).items.val.length → (view s).top.val < B →
    ops.schedule s p ⦃ r => match r.1 with
      | .Err reason => stopped B reason
      | .Ok _ => live r.2 ∧ stacks.PlaceStack.push (view s) p = ok (view r.2) ⦄

namespace WorkModel

variable {S : Type} {ops : stacks.WorkStack S} (model : WorkModel ops)

theorem is_idle (s : S) :
    ops.is_idle s ⦃ b => b = decide ((model.view s).top.val = 0) ⦄ := by
  rw [model.idle]
  exact stack_is_empty _

theorem take (s : S) (B : Nat) (active : model.live s)
    (valid : StackOk (model.view s) B) (nonempty : (model.view s).top.val ≠ 0) :
    ops.take s ⦃ r => model.live r.2 ∧ (model.view r.2).items = (model.view s).items ∧
      (model.view r.2).top.val + 1 = (model.view s).top.val ∧
      stackOf (model.view s) = stackOf (model.view r.2) ++ [r.1] ⦄ := by
  obtain ⟨⟨p,t⟩,call,post⟩ := spec_imp_exists (stack_pop _ B valid nonempty)
  obtain ⟨next,run,alive,eq⟩ := model.remove s p t active call
  rw [run,spec_ok]
  simpa only [eq] using And.intro alive post

theorem schedule (s : S) (B : Nat) (p : stacks.Pending) (active : model.live s)
    (valid : StackOk (model.view s) B) (lt : (model.view s).top.val < B) :
    ops.schedule s p ⦃ r => match r.1 with
      | .Err reason => model.stopped B reason
      | .Ok _ => model.live r.2 ∧ StackOk (model.view r.2) B ∧
          (model.view r.2).top.val = (model.view s).top.val + 1 ∧
          stackOf (model.view r.2) = stackOf (model.view s) ++ [p] ⦄ := by
  refine spec_mono (model.add s p B active valid.1 lt) ?_
  rintro ⟨result,next⟩ post
  cases result with
  | Err reason => exact post
  | Ok =>
    obtain ⟨alive,call⟩ := post
    have facts := stack_push_room _ B p valid lt (stack_push_top call)
    rw [call,spec_ok] at facts
    exact ⟨alive,facts⟩

end WorkModel

/-- The work stack of the machine: scheduling stops for the indices when the stack holds more than
an eighth of them (`storage::room`), which a stack below `B` does only when `B` is above it. -/
def boundedWork : WorkModel stacks.PlaceStack.Insts.Lemma_irEvalStacksWorkStack where
  view := id
  live := fun _ => True
  stopped := fun B reason => reason = .Index ∧ heapRoom < B
  startup := fun _ _ => False
  failed := fun E _ reason => reason = .Index ∧ heapRoom < E.length
  failed_of_stop := fun h => h
  advance := by
    intro s ctx h memo np p keep es E π W r named out active c model side answer agree cached hle foundCache stored operand room small rows supply parts le budget requestIndex programRoom nums mem call
    refine .inl ⟨s,?_,trivial,rfl⟩
    simp [stacks.PlaceStack.Insts.Lemma_irEvalStacksWorkStack.step,plan.occurrences.Direct.Insts.Lemma_irEvalStacksVisitBuffer.visit,call,uncurry]
  places := by
    intro s n B active le
    simp [stacks.PlaceStack.Insts.Lemma_irEvalStacksWorkStack.places,alloc.vec.Vec.with_capacity]
  beginMemo := by
    intro s n B memo active lt call
    simp [stacks.PlaceStack.Insts.Lemma_irEvalStacksWorkStack.memo,plan.occurrences.Direct.Insts.Lemma_irEvalStacksVisitBuffer.begin_memo,call]
  record := by
    intro s memo entry B out active lt absent call
    simp [stacks.PlaceStack.Insts.Lemma_irEvalStacksWorkStack.record,plan.occurrences.Direct.Insts.Lemma_irEvalStacksVisitBuffer.publish,call]
  weaken := by intro a b reason le stop; exact ⟨stop.1, lt_of_lt_of_le stop.2 le⟩
  idle := by intro s; rfl
  remove := by
    intro s p t active run
    exact ⟨t,run,trivial,rfl⟩
  add := by
    intro s p B active valid lt
    simp only [stacks.PlaceStack.Insts.Lemma_irEvalStacksWorkStack.schedule, storage.room]
    step as ⟨i, hi⟩
    have hmax : i.val = heapRoom := by scalar_tac
    by_cases hroom : s.top > i
    · have : i.val < s.top.val := by scalar_tac
      have lt' : s.top.val < B := lt
      have hB : heapRoom < B := by omega
      simp [hroom, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, hB]
    · have hle : s.top.val ≤ i.val := by scalar_tac
      have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
      obtain ⟨t,run,_⟩ := spec_imp_exists
        (stack_push_room s Usize.max p ⟨valid,s.items.property⟩ (by omega) (by omega))
      simp [hroom, core.result.Result.Insts.CoreOpsTry.branch, run]

set_option maxHeartbeats 600000 in
/-- A checked operator extends the caller's actual prefix. The evaluation
stack and search use different memo histories but the same operator writes. -/
theorem checked_operation_live {M : Type} {host : storage.Storage M}
    {m : Lemma.Ir.Execution.Machine} {state : M} {events : List Event}
    {resume : M → List Event → Prop} (physical : StepSupply host m state events resume)
    (width : m.bits = Usize.numBits)
    (granted : Passed m events) (s : stacks.PlaceStack)
    {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo} {np : paths.NamedPaths}
    {p : stacks.Pending} {keep : Bool} {es : List Entry} {π : Place} {W : Nat}
    {r : core.result.Result outcome.Stepped storage.Stop} {named : paths.NamedPaths}
    {out : heap.Heap} {c : Ctx} (model : StepEnvCore ctx h c memo es)
    (side : StepSide c (Memo.ofEntries es) π)
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo es)
    (operand : PlaceRep ctx.program.exprs.nodes.val h p.place π) (room : HeapStepRoom h)
    (small : CellsSmall h)
    (weighted : ∀ q o, Memo.ofEntries es q = some o → o.listLen * (c.prog.maxKey + 1) ≤ W)
    (parts : π.expr.parts.length ≤ stepRoom) (le : h.cells.val.length ≤ W)
    (programRoom : planWork c.prog c.ann ≤ W)
    (numeric : ∀ q, π.expr = .number q → Fits q)
    (nonGiven : ¬ ∃ l fb, ctx.program.exprs.nodes.val[p.place.expr.val]? = some (.Given l fb))
    (call : np.step ctx h memo p.place p.cursor keep = ok (r,named,out)) :
    let attempt := stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step host
      ⟨s,state⟩ ctx h memo np p keep
    (∃ next, attempt = ok (r,⟨s,next⟩,out,named) ∧ (next = state ∨
      ∃ n writes, n ≤ W ∧ StepAction host m state events next π n writes none ∧
        resume next (events ++ writes) ∧ Passed m (events ++ writes))) ∨
    ∃ reason next partialHeap cache, attempt = ok (.Err reason,⟨s,next⟩,partialHeap,cache) ∧
      HeapExtends h partialHeap ∧ WfHeap ctx.program.exprs.nodes.val partialHeap ∧
      ∃ n writes, n ≤ W ∧ StepAction host m state events next π n writes (some reason) ∧
        PlanRoom.GrowthStop m (events ++ writes) reason := by
    dsimp only
    have rows : ∀ q o, Memo.ofEntries es q = some o → o.listLen ≤ W := by
      intro q o hit
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (weighted q o hit)
    have env := model.1
    have wf := model.2.1
    have program := wf.1.1
    have valid := wf.2.2.1
    by_cases literal : ∃ n, literalWords π.expr = some n
    · obtain ⟨limit,size⟩ := literal
      have slack : h.cells.val.length + 2 ≤ Usize.max := by have := room.slack; omega
      obtain ⟨d,length,id,dst,shape,ordinary,plain,checked⟩ :=
        literal_step host state s ctx h memo np p keep valid slack operand.2
          numeric size
      rw [plain] at call
      cases Result.ok_injective call
      obtain ⟨b,back⟩ := physical.literal h slack shape
      obtain ⟨next,⟨run,alive,paid⟩ | ⟨reason,run,stop⟩⟩ := literal_same b shape width granted
        (HeapSpec.ChunksFew.room valid.inv.few (by omega)).2.1 ordinary
      · exact .inl ⟨next,checked _ _ _ run,
          .inr ⟨_,_,le,.literal size shape valid.inv.few b run,back alive,paid⟩⟩
      · exact .inr ⟨reason,next,h,np,checked _ _ _ run,HeapSpec.heapExtends_refl _,valid,⟨_,_,le,.literal size shape valid.inv.few b run,stop⟩⟩
    by_cases reference : References π.expr
    · have slack : h.cells.val.length + 2 ≤ Usize.max := by have := room.slack; omega
      obtain ⟨rfl,result,rfl,writes,cost,next,⟨run,pass⟩ | ⟨reason,run,stop⟩⟩ :=
        reference_step s (physical.reference h slack) width granted valid slack
          stored operand reference call
      · exact .inl ⟨next,run,.inr ⟨_,_,le,.reference cost run,pass⟩⟩
      · exact .inr ⟨reason,next,h,named,run,HeapSpec.heapExtends_refl _,valid,⟨_,_,le,.reference cost run,stop⟩⟩
    obtain ⟨node,hn⟩ := operand.2.node
    simp only [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,stacks.VisitBuffer.Blanket.visit,stacks.try_operation,
      HeapSpec.vec_index_ok hn,bind_ok]
    have input : ¬ ∃ l fb, node = .Given l fb := by
      rintro ⟨l,fb,rfl⟩
      exact nonGiven ⟨l,fb,hn⟩
    by_cases measured : ∃ v, node = .Unit v
    · obtain ⟨v,rfl⟩ := measured
      obtain ⟨fl,expr,factors⟩ := unit_operand operand.2 hn
      have fs : FactorsRep ctx.program.exprs.nodes.val v.deref.val fl := by
        simpa [deref_val] using factors
      have len := (Apply.factors_forall₂ fs).length_eq
      have fit : fl.length ≤ stepRoom := by simpa [expr,Expr.parts] using parts
      have conditions : StepSide c (Memo.ofEntries es) ⟨π.frame,.unit fl⟩ := by
        rw [← expr]
        exact side
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      simp only [paths.NamedPaths.step,steps.step_with_reads,HeapSpec.vec_index_ok hn,bind_ok] at call
      obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
      cases ok_injective eq
      obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
        b.unit_step width here granted model stored operand.1 conditions fs room fit plain
      · refine .inl ⟨next,?_,.inr ⟨_,_,le,.unit expr len.symm bill run,back pass.1,pass.2⟩⟩
        simp [run,uncurry]
      · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le,.unit expr len.symm bill run,stop⟩⟩
        simp [run,uncurry]
    by_cases size : ∃ m u, node = .SizeOf m u
    · obtain ⟨measure,unit,rfl⟩ := size
      obtain ⟨arity,_,_,hm,hu⟩ := scale_operand operand.2 hn
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      simp only [paths.NamedPaths.step,steps.step_with_reads,HeapSpec.vec_index_ok hn,bind_ok] at call
      obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
      cases ok_injective eq
      obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
        b.size_step width here granted env wf operand.1 stored
          (by have := room.slack; omega) small hm hu plain
      · refine .inl ⟨next,?_,.inr ⟨_,_,le,.unitScale arity bill run,back pass.1,pass.2⟩⟩
        simp [run,uncurry]
      · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le,.unitScale arity bill run,stop⟩⟩
        simp [run,uncurry]
    by_cases ends : ∃ a, node = .First a ∨ node = .Last a
    · obtain ⟨a,choice⟩ := ends
      obtain ⟨arity,x,src⟩ := end_operand (a := a) operand.2 (by rw [hn]; simpa using choice)
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      rcases choice with rfl | rfl
      all_goals
        simp only [paths.NamedPaths.step,steps.step_with_reads,steps_lists.step_list_operator,
          HeapSpec.vec_index_ok hn,bind_ok] at call
        obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
        cases ok_injective eq
        obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
          b.endpoint width here granted env wf stored operand.1 src room small plain
        · refine .inl ⟨next,?_,.inr ⟨_,_,le,.endpoint arity bill run,back pass.1,pass.2⟩⟩
          simp [run,uncurry]
        · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le,.endpoint arity bill run,stop⟩⟩
          simp [run,uncurry]
    by_cases quant : ∃ a b, node = .Any a b ∨ node = .All a b
    · obtain ⟨a,d,choice⟩ := quant
      obtain ⟨x,y,src,body,shape⟩ := quantifier_operands (a := a) (b := d) operand.2 (by
        rw [hn]; simpa using choice)
      have form : π.expr = .any x y ∨ π.expr = .all x y :=
        shape.imp And.left And.left
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      rcases choice with rfl | rfl
      all_goals
        simp only [paths.NamedPaths.step,steps.step_with_reads,steps_lists.step_list_operator,
          HeapSpec.vec_index_ok hn,bind_ok] at call
        obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
        cases ok_injective eq
        obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
          b.quantifier width here granted valid program stored operand.1 src body
            operand.2 room small rows plain
        · refine .inl ⟨next,?_,.inr ⟨_,_,le_rfl,.quantifier form le bill run,back pass.1,pass.2⟩⟩
          simp [run,uncurry]
        · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le_rfl,.quantifier form le bill run,stop⟩⟩
          simp [run,uncurry]
    by_cases selected : ∃ a b, node = .Filter a b ∨ ∃ d, node = .Sort a b d
    · obtain ⟨a,d,choice⟩ := selected
      obtain ⟨x,y,src,body,form⟩ := selection_operands (a := a) (b := d) operand.2 (by
        rw [hn]; simpa using choice)
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      rcases choice with rfl | ⟨dir,rfl⟩
      case' inl => let mode := steps_lists.Kind.Filter
      case' inr =>
        let mode := steps_lists.Kind.Sort (match dir with | .Asc => false | .Desc => true)
        cases dir
      all_goals
        simp only [paths.NamedPaths.step,steps.step_with_reads,steps_lists.step_list_operator,
          HeapSpec.vec_index_ok hn,bind_ok] at call
        obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
        cases ok_injective eq
        obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
          b.elementwise_step (kind := mode) width here granted valid program stored operand.1
            src body operand.2 model side (by trivial) room small rows plain
        · refine .inl ⟨next,?_,.inr ⟨_,_,le_rfl,.selection form le bill run,back pass.1,pass.2⟩⟩
          simp only [mode] at run
          simp [run,uncurry]
        · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le_rfl,.selection form le bill run,stop⟩⟩
          simp only [mode] at run
          simp [run,uncurry]
    by_cases folded : ∃ a b, node = .Product a b ∨ ∃ ty, node = .Sum a b ty
    · obtain ⟨a,d,choice⟩ := folded
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      rcases choice with rfl | ⟨ty,rfl⟩
      case' inl => let mode := steps_lists.Kind.Product
      case' inr => let mode := steps_lists.Kind.Sum ty
      all_goals
        obtain ⟨x,y,src,body,form,shape⟩ := fold_operands (a := a) (b := d)
          (kind := mode) operand.2 (by first | exact .inl ⟨hn,rfl⟩ | exact .inr ⟨_,hn,rfl⟩)
        simp only [paths.NamedPaths.step,steps.step_with_reads,steps_lists.step_list_operator,
          HeapSpec.vec_index_ok hn,bind_ok] at call
        obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
        cases ok_injective eq
        obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
          b.elementwise_step width here granted valid program stored operand.1
            src body operand.2 model side shape room small rows plain
        · refine .inl ⟨next,?_,.inr ⟨_,_,le_rfl,.fold width form le bill run,back pass.1,pass.2⟩⟩
          simp only [mode] at run
          simp [run,uncurry]
        · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le_rfl,.fold width form le bill run,stop⟩⟩
          simp only [mode] at run
          simp [run,uncurry]
    by_cases found : ∃ a b, node = .Find a b
    · obtain ⟨a,d,rfl⟩ := found
      obtain ⟨x,y,form,src,body⟩ := find_operands operand.2 hn
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      simp only [paths.NamedPaths.step,steps.step_with_reads,steps_lists.step_list_operator,
        HeapSpec.vec_index_ok hn,bind_ok] at call
      obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
      cases ok_injective eq
      obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
        b.find_step width here granted env wf stored operand.1 src body operand.2
          room small rows plain
      · refine .inl ⟨next,?_,.inr ⟨_,_,le_rfl,.find form le bill run,back pass.1,pass.2⟩⟩
        simp [run,uncurry]
      · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le_rfl,.find form le bill run,stop⟩⟩
        simp [run,uncurry]
    by_cases mapped : ∃ a b, node = .Map a b
    · obtain ⟨a,d,rfl⟩ := mapped
      obtain ⟨x,y,form,src,body⟩ := map_operands operand.2 hn
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      simp only [paths.NamedPaths.step,steps.step_with_reads,steps_lists.step_list_operator,
        HeapSpec.vec_index_ok hn,bind_ok] at call
      obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
      cases ok_injective eq
      obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
        b.map_step width here granted valid program stored operand.1 src body
          (form ▸ operand.2) room small rows plain
      · refine .inl ⟨next,?_,.inr ⟨_,_,le_rfl,by rw [show π = ⟨π.frame,.map x y⟩ by rw [← form]]; exact .map le bill run,back pass.1,pass.2⟩⟩
        simp [run,uncurry]
      · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le_rfl,by rw [show π = ⟨π.frame,.map x y⟩ by rw [← form]]; exact .map le bill run,stop⟩⟩
        simp [run,uncurry]
    by_cases join : ∃ a b, node = .Append a b ∨ node = .Top a b
    · obtain ⟨a,d,choice⟩ := join
      obtain ⟨x,y,first,second,shape⟩ := pair_operands (a := a) (b := d) operand.2 (by
        rw [hn]; simpa using choice)
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      let args := Array.to_slice (Array.make 2#usize [a,d])
      have elements : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val)
          (args.val.map (·.val)) [x,y] := .cons first (.cons second .nil)
      rcases shape with ⟨form,tag⟩ | ⟨form,tag⟩
      case' inl =>
        let action := steps.StrictAction.Append
        have pair : π.expr = .append x y ∧ action = .Append ∨ π.expr = .top x y ∧ action = .Top :=
          .inl ⟨form,rfl⟩
      case' inr =>
        let action := steps.StrictAction.Top
        have pair : π.expr = .append x y ∧ action = .Append ∨ π.expr = .top x y ∧ action = .Top :=
          .inr ⟨form,rfl⟩
      all_goals
        rw [hn] at tag
        cases Option.some.inj tag
        simp only [paths.NamedPaths.step,steps.step_with_reads,steps_lists.step_list_operator,
          HeapSpec.vec_index_ok hn,bind_ok] at call
        obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
        cases ok_injective eq
        have execute : ∀ ps, reads.places_of p.place.frame args = ok ps →
            S1Phase memo ps h (strictFinish ctx p.place.frame action) = ok (step,out) := by
          intro ps formed
          obtain ⟨v,read,content⟩ := s1_spec_exists (s1_two_ids a d)
          have ids : v.deref = args := Slice.ext _ _ (by rw [deref_val,content]; rfl)
          first
          | simp only [steps_lists.step_append,read,bind_ok,ids,formed] at plain
          | simp only [steps_lists.step_top,read,bind_ok,ids,formed] at plain
          exact plain
        obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
          b.step (action := action) (p := p.place) (result := step) (out := out)
            width here granted env wf operand.1 (by have := room.slack; omega)
            stored elements (fun _ => ⟨room,small,rows⟩) (by simp [action]) (by simp [action]) execute
        · refine .inl ⟨next,?_,.inr ⟨_,_,le_rfl,.pair pair le rfl bill run,back pass.1,pass.2⟩⟩
          dsimp [args,action] at run
          simp [lift,run,uncurry]
        · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le_rfl,.pair pair le rfl bill run,stop⟩⟩
          dsimp [args,action] at run
          simp [lift,run,uncurry]
    by_cases interval : ∃ kind args, intervalOp node = some (kind,args)
    · obtain ⟨kind,args,selected⟩ := interval
      obtain ⟨length,⟨xs,elements⟩,read⟩ := interval_read (ctx := ctx) (p := p.place)
        (atPos := p.cursor) (keep := keep) (h := h) (memo := memo) operand.2 hn selected
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      have initial := call
      simp only [paths.NamedPaths.step,HeapSpec.vec_index_ok hn,bind_ok,read] at initial
      have direct : (do
          let (step,dst) ← steps.step_strict h memo p.place kind args
          ok (core.result.Result.Ok step,np,dst) :
          Result (core.result.Result outcome.Stepped storage.Stop × paths.NamedPaths × heap.Heap)) =
        ok (r,named,out) := by
        cases node <;> simp only [intervalOp,reduceCtorEq] at selected
        all_goals exact initial
      obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp direct
      cases ok_injective eq
      obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
        b.step (action := .Interval kind) (limit := W) (p := p.place) (result := step) (out := out)
          width here granted env wf operand.1 (by have := room.slack; omega)
          stored elements (by simp) (by simp) (by simp)
          (fun ps formed => (s1_strict_exec h memo p.place kind args ps formed).symm.trans plain)
      · refine .inl ⟨next,?_,.inr ⟨_,_,le,.strict length (bill.plain (by simp)) run,back pass.1,pass.2⟩⟩
        cases node <;> simp only [intervalOp,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at selected
        all_goals obtain ⟨rfl,rfl⟩ := selected; simp [lift,run,uncurry]
      · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le,.strict length (bill.plain (by simp)) run,stop⟩⟩
        cases node <;> simp only [intervalOp,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at selected
        all_goals obtain ⟨rfl,rfl⟩ := selected; simp [lift,run,uncurry]
    by_cases keyed : ∃ (l : Usize) (index : Bool), node = if index then .Index l else .Unique l
    · obtain ⟨l,index,rfl⟩ := keyed
      obtain ⟨x,form,src⟩ := keyed_operand (index := index) operand.2 hn
      have keyPlace : π = ⟨π.frame,Lists.keyedExpr index x⟩ := by rw [← form]
      have full : StepEnv ctx h c memo es :=
        ⟨env,wf,model.2.2.1,model.2.2.2.1,model.2.2.2.2.1,model.2.2.2.2.2.1,model.2.2.2.2.2.2,room,small⟩
      obtain ⟨live,here,back,⟨buf⟩,⟨b⟩⟩ := physical.keyed
      have widthBound := key_width model.2.2.2.2.1 programRoom
      cases index
      all_goals
        simp only [Bool.false_eq_true,↓reduceIte] at hn ⊢
        simp only [paths.NamedPaths.step,steps.step_with_reads,steps_lists.step_list_operator,
          HeapSpec.vec_index_ok hn,bind_ok] at call
        obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
        cases ok_injective eq
        obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
          b.step_keyed buf width here granted full (keyPlace ▸ operand) src
            (keyPlace ▸ side) le widthBound weighted plain
        · refine .inl ⟨next,?_,.inr ⟨_,_,le_rfl,.keyed form bill run,back pass.1,pass.2⟩⟩
          simp [run,uncurry]
        · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le_rfl,.keyed form bill run,stop⟩⟩
          simp [run,uncurry]
    by_cases lookup : ∃ t v, node = .Lookup t v
    · obtain ⟨t,v,rfl⟩ := lookup
      obtain ⟨x,keys,form,table,elements⟩ := lookup_operands operand.2 hn
      have count : v.deref.val.length = keys.length := by simpa using elements.length_eq
      have fits : v.deref.val.length < Usize.max := by
        rw [form] at parts
        simp only [Expr.parts,List.length_cons] at parts
        omega
      have length : strictArity π.expr = some (v.deref.val.length + 1) := by
        rw [form,count]; rfl
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      simp only [paths.NamedPaths.step,steps.step_with_reads,steps_lists.step_list_operator,HeapSpec.vec_index_ok hn,bind_ok] at call
      obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
      cases ok_injective eq
      obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
        b.lookup_step (p := p.place) (result := step) (out := out)
          width here granted env wf operand.1 (by have := room.slack; omega)
          stored table elements fits small (side.lookupDistinct x keys form _ (by simp))
          (side.lookupParts x keys form) plain
      · refine .inl ⟨next,?_,.inr ⟨_,_,le,.lookup length bill run,back pass.1,pass.2⟩⟩
        simp [run,uncurry]
      · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le,.lookup length bill run,stop⟩⟩
        simp [run,uncurry]
    by_cases violation : ∃ g v t, node = .Violate g v t
    · obtain ⟨g,v,t,rfl⟩ := violation
      obtain ⟨length,xs,elements⟩ := violate_operands operand.2 hn
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      simp only [paths.NamedPaths.step,steps.step_with_reads,HeapSpec.vec_index_ok hn,bind_ok] at call
      obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
      cases ok_injective eq
      obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
        b.step (action := .Stated g) (limit := W) (p := p.place) (result := step) (out := out)
          width here granted env wf operand.1 (by have := room.slack; omega)
          stored elements (by simp) (by simp) (by simp)
          (fun ps formed => (stated_phase formed).symm.trans plain)
      · refine .inl ⟨next,?_,.inr ⟨_,_,le,.strict length (bill.plain (by simp)) run,back pass.1,pass.2⟩⟩
        simp [run,uncurry]
      · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le,.strict length (bill.plain (by simp)) run,stop⟩⟩
        simp [run,uncurry]
    by_cases primitive : ∃ (op : ir.syntax.Op) (v : alloc.vec.Vec Usize), node = .Prim op v ∧
        (arithmeticArity op.toIr v.len.val ∨ compares op.toIr ∧ v.len = 2#usize)
    · obtain ⟨op,v,rfl,active⟩ := primitive
      obtain ⟨xs,form,length,elements⟩ := primitive_operands operand.2 hn
      have sideOp := primitive_side (op := op) model.2.2.2.1 side form
      have size : xs.length = v.len.val := by simpa [deref_val] using length
      have eligible : arithmeticArity op.toIr xs.length ∨ compares op.toIr ∧ xs.length = 2 := by
        rw [size]
        exact active.imp_right (fun ⟨cmp,eq⟩ => ⟨cmp,by rw [eq]; rfl⟩)
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      simp only [paths.NamedPaths.step,steps.step_with_reads,HeapSpec.vec_index_ok hn,bind_ok] at call
      obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
      cases ok_injective eq
      by_cases two : v.len = 2#usize
      · have n : v.deref.val.length = 2 := by simpa [deref_val] using congrArg UScalar.val two
        let kind := if compares op.toIr then steps.PairKind.Compare op else .Arithmetic ctx op
        have mode : PairMode ctx es π.frame op xs kind := by
          unfold kind
          split
          · exact .comparison (by assumption)
          · exact .arithmetic (by simpa [two] using active.resolve_right (by tauto)) sideOp
        obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
          b.binary (op := op) (p := p.place) (keep := keep) (answer := step) (dst := out)
            width here granted env wf (by have := room.slack; omega)
            operand.1 stored elements n mode plain
        case' inl => refine .inl ⟨next,?_,.inr ⟨_,_,le,.binary width form length eligible bill run,back pass.1,pass.2⟩⟩
        case' inr => refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le,.binary width form length eligible bill run,stop⟩⟩
        all_goals
          by_cases cmp : compares op.toIr = true
          · simp [kind,cmp] at run
            simp [two,comparison_decision,cmp,run,uncurry]
          · have arity := active.resolve_right (by tauto)
            rw [two] at arity
            simp [kind,cmp] at run
            simp only [two,ite_true,comparison_decision,bind_ok,cmp,Bool.false_eq_true,ite_false,arithmetic_step_arity,arity,
              run,uncurry]
      have arity := active.resolve_right (by tauto)
      have sameLen : v.deref.len = v.len := by apply HeapSpec.usize_ext; simp [deref_val]
      have unary : v.deref.len ≠ 2#usize := by rwa [sameLen]
      have same : steps.step_prim ctx h memo p.place op v.deref true = ok (step,out) := by
        simpa only [steps.step_prim,steps.prim_inputs,unary,ite_false] using plain
      obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf',stop⟩⟩ :=
        b.step (action := .Primitive op) (limit := 0) (p := p.place) (result := step) (out := out)
          width here granted env wf operand.1 (by have := room.slack; omega)
          stored elements (by simp) (by
            intro other eq
            cases eq
            exact ⟨by rw [sameLen,arithmetic_step_arity,arity],sideOp,by have := room.slack; omega⟩) (by simp)
          (fun ps formed => (prim_inputs_eq ctx h memo p.place op _ ps formed).symm.trans same)
      · refine .inl ⟨next,?_,.inr ⟨_,_,le,.unary width form length eligible bill run,back pass.1,pass.2⟩⟩
        simp only [two,ite_false,arithmetic_step_arity,arity,bind_ok,ite_true,run,uncurry]
      · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf',⟨_,_,le,.unary width form length eligible bill run,stop⟩⟩
        simp only [two,ite_false,arithmetic_step_arity,arity,bind_ok,ite_true,run,uncurry]
    by_cases junction : ∃ v, node = .And v ∨ node = .Or v
    · obtain ⟨v,nodeForm⟩ := junction
      obtain ⟨length,xs,elements⟩ := junction_operand operand.2 hn nodeForm
      have places := s1_places_rep (frame := p.place.frame) operand.1 elements
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      have slack : h.cells.val.length + 2 ≤ Usize.max := by have := room.slack; omega
      rcases nodeForm with rfl | rfl
      all_goals
        simp only [paths.NamedPaths.step,steps.step_with_reads,HeapSpec.vec_index_ok hn,bind_ok] at call
        obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
        cases ok_injective eq
        obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,run,stop⟩⟩ :=
          b.toJunctionHost.step width here granted valid program slack stored (p := p.place) places plain
        · refine .inl ⟨next,?_,.inr ⟨_,_,le,.junction length bill run,back pass.1,pass.2⟩⟩
          simp [run,uncurry]
        · refine .inr ⟨reason,next,h,np,?_,HeapSpec.heapExtends_refl _,valid,⟨_,_,le,.junction length bill run,stop⟩⟩
          simp [run,uncurry]
    by_cases app : ∃ f n v, node = .Apply f n v
    · obtain ⟨f,n,v,rfl⟩ := app
      obtain ⟨fl,nl,xs,expr,defn,site,args⟩ := application_operand operand.2 hn
      have es : ArgsRep ctx.program.exprs.nodes.val v.deref.val xs := by
        simpa [deref_val] using args
      have len := (Apply.argsRep_forall₂ es).length_eq
      have fit : v.deref.val.length ≤ stepRoom := by rw [len]; simpa [expr,Expr.parts] using parts
      have depth : π.frame.positions.length ≤ p.place.frame.val := by
        simpa [Frame.positions] using s1_frame_bound_le valid.2.1 _ operand.1
      have space : h.cells.val.length + v.deref.val.length + π.frame.positions.length + 4 <
          Usize.max := by
        have := FrameRep.lt operand.1
        have : 4294967295 ≤ Usize.max := by scalar_tac
        unfold HeapStepRoom at room
        omega
      simp only [paths.NamedPaths.step,steps.step_with_reads,HeapSpec.vec_index_ok hn,bind_ok] at call
      obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
      cases ok_injective eq
      obtain ⟨live,cell,word,header,stride,here,back,b⟩ := physical.application
      obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf,stop⟩⟩ :=
        application_step b width here granted valid program operand.1 defn site es space
          (by have := partRoom_eq; omega) plain
      all_goals rw [len] at bill
      · refine .inl ⟨next,?_,.inr ⟨_,_,le,by
              rw [show π = ⟨π.frame,.apply fl nl xs⟩ by rw [← expr]]
              exact .application len bill run,back pass.1,pass.2⟩⟩
        simp [run,uncurry]
      · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf,⟨_,_,le,by
              rw [show π = ⟨π.frame,.apply fl nl xs⟩ by rw [← expr]]
              exact .application len bill run,stop⟩⟩
        simp [run,uncurry]
    by_cases list : ∃ v t, node = .List v t
    · obtain ⟨v,t,rfl⟩ := list
      obtain ⟨xs,ty,expr,items⟩ := list_operand operand.2 hn
      have es : List.Forall₂ (ExprRep ctx.program.exprs.nodes.val)
          (v.deref.val.map (·.val)) xs := by simpa [ids,deref_val] using items
      have len : v.deref.val.length = xs.length := by simpa using es.length_eq
      have fit : v.deref.val.length ≤ stepRoom := by rw [len]; simpa only [expr,Expr.parts] using parts
      have space : h.cells.val.length + v.deref.val.length + 2 ≤ Usize.max := by
        have := room.slack; omega
      simp only [paths.NamedPaths.step,steps.step_with_reads,HeapSpec.vec_index_ok hn,bind_ok] at call
      obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
      cases ok_injective eq
      obtain ⟨live,cell,word,header,stride,here,back,b⟩ := physical.list
      obtain ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,run,ext,wf,stop⟩⟩ :=
        list_step b width here granted valid program operand.1 es space fit plain
      all_goals rw [len] at bill
      · refine .inl ⟨next,?_,.inr ⟨_,_,le,by rw [show π = ⟨π.frame,.list xs ty⟩ by rw [← expr]]; exact .list len bill run,back pass.1,pass.2⟩⟩
        simp [run,uncurry]
      · refine .inr ⟨reason,next,partialHeap,np,?_,ext,wf,⟨_,_,le,by rw [show π = ⟨π.frame,.list xs ty⟩ by rw [← expr]]; exact .list len bill run,stop⟩⟩
        simp [run,uncurry]
    by_cases inspect : ∃ a, node = .IsVeto a
    · obtain ⟨a,rfl⟩ := inspect
      obtain ⟨x,expr,child⟩ := inspection_operand operand.2 hn
      have hp : PlaceRep ctx.program.exprs.nodes.val h {p.place with expr := a} ⟨π.frame,x⟩ :=
        ⟨operand.1,child⟩
      obtain ⟨b,back⟩ := physical.inspect h (by have := room.slack; omega) keep
        (Memo.ofEntries es ⟨π.frame,x⟩)
      obtain ⟨next, ⟨step,dst,run,_,agrees,pass⟩ | ⟨reason,run,stop⟩⟩ :=
        inspect_veto_step_checked width b.here granted valid program stored hp b.room
      · have plain := named_step_plain (n := np) hn (by intros; contradiction)
          (agrees ctx p.place p.cursor rfl hn)
        rw [plain] at call
        cases Result.ok_injective call
        refine .inl ⟨next,?_,.inr ⟨_,_,le,by cases π; simp only at expr; subst_vars; exact .run stored hp b run,back pass.1,pass.2⟩⟩
        simp [run,uncurry]
      · refine .inr ⟨reason,next,h,np,?_,HeapSpec.heapExtends_refl _,valid,⟨_,_,le,by cases π; simp only at expr; subst_vars; exact .run stored hp b run,stop⟩⟩
        simp [run,uncurry]
    · refine .inl ⟨state,?_,.inl rfl⟩
      clear programRoom
      obtain ⟨boolean,number,text⟩ := not_literal operand.2 hn literal
      obtain ⟨noSelf,noName,noBinder,noProject,noChoice⟩ := not_reference operand.2 hn reference
      cases node
      · exact False.elim (boolean _ rfl)
      · exact False.elim (number _ rfl)
      · exact False.elim (text _ rfl)
      · exact False.elim (input ⟨_,_,rfl⟩)
      · exact False.elim (noSelf rfl)
      · exact False.elim (noName _ rfl)
      · exact False.elim (noBinder _ rfl)
      · exact False.elim (noProject _ _ _ _ rfl)
      · exact False.elim (app ⟨_,_,_,rfl⟩)
      · exact False.elim (measured ⟨_,rfl⟩)
      · rename_i op args
        simp only [paths.NamedPaths.step,HeapSpec.vec_index_ok hn,bind_ok] at call
        obtain ⟨⟨step,dst⟩,plain,eq⟩ := (HeapSpec.bind_eq_ok ..).mp call
        cases ok_injective eq
        have inactive : arithmeticArity op.toIr args.len.val = false := Bool.eq_false_iff.mpr
          (fun yes => primitive ⟨op,args,rfl,.inl yes⟩)
        by_cases two : args.len = 2#usize
        · have direct : compares op.toIr = false := Bool.eq_false_iff.mpr
            (fun yes => primitive ⟨op,args,rfl,.inr ⟨yes,two⟩⟩)
          rw [two] at inactive
          simp only [two,ite_true,comparison_decision,bind_ok,direct,Bool.false_eq_true,ite_false,
            arithmetic_step_arity,inactive,plain,uncurry_apply_pair]
        simp only [two,ite_false,arithmetic_step_arity,inactive,plain,uncurry_apply_pair,bind_ok,Bool.false_eq_true]
      · exact False.elim (interval ⟨_,_,rfl⟩)
      · exact False.elim (interval ⟨_,_,rfl⟩)
      · exact False.elim (interval ⟨_,_,rfl⟩)
      · exact False.elim (interval ⟨_,_,rfl⟩)
      · exact False.elim (junction ⟨_,.inl rfl⟩)
      · exact False.elim (junction ⟨_,.inr rfl⟩)
      · exact False.elim (noChoice _ _ _ rfl)
      · exact False.elim (violation ⟨_,_,_,rfl⟩)
      · exact False.elim (list ⟨_,_,rfl⟩)
      · exact False.elim (join ⟨_,_,.inl rfl⟩)
      · exact False.elim (mapped ⟨_,_,rfl⟩)
      · exact False.elim (selected ⟨_,_,.inl rfl⟩)
      · exact False.elim (selected ⟨_,_,.inr ⟨_,rfl⟩⟩)
      · exact False.elim (found ⟨_,_,rfl⟩)
      · exact False.elim (quant ⟨_,_,.inl rfl⟩)
      · exact False.elim (quant ⟨_,_,.inr rfl⟩)
      · exact False.elim (folded ⟨_,_,.inr ⟨_,rfl⟩⟩)
      · exact False.elim (folded ⟨_,_,.inl rfl⟩)
      · exact False.elim (join ⟨_,_,.inr rfl⟩)
      · exact False.elim (ends ⟨_,.inl rfl⟩)
      · exact False.elim (ends ⟨_,.inr rfl⟩)
      · exact False.elim (keyed ⟨_,false,rfl⟩)
      · exact False.elim (keyed ⟨_,true,rfl⟩)
      · exact False.elim (lookup ⟨_,_,rfl⟩)
      · exact False.elim (size ⟨_,_,rfl⟩)
      · exact False.elim (inspect ⟨_,rfl⟩)

theorem checked_operation {M : Type} {host : storage.Storage M}
    {m : Lemma.Ir.Execution.Machine} {state : M} {events : List Event}
    (physical : StepBuffers host m state events) (width : m.bits = Usize.numBits)
    (granted : Passed m events) (s : stacks.PlaceStack)
    {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo} {np : paths.NamedPaths}
    {p : stacks.Pending} {keep : Bool} {es : List Entry} {π : Place} {W : Nat}
    {r : core.result.Result outcome.Stepped storage.Stop} {named : paths.NamedPaths}
    {out : heap.Heap} {c : Ctx} (model : StepEnvCore ctx h c memo es)
    (side : StepSide c (Memo.ofEntries es) π)
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo es)
    (operand : PlaceRep ctx.program.exprs.nodes.val h p.place π) (room : HeapStepRoom h)
    (small : CellsSmall h)
    (weighted : ∀ q o, Memo.ofEntries es q = some o → o.listLen * (c.prog.maxKey + 1) ≤ W)
    (parts : π.expr.parts.length ≤ stepRoom) (le : h.cells.val.length ≤ W)
    (programRoom : planWork c.prog c.ann ≤ W)
    (numeric : ∀ q, π.expr = .number q → Fits q)
    (nonGiven : ¬ ∃ l fb, ctx.program.exprs.nodes.val[p.place.expr.val]? = some (.Given l fb))
    (call : np.step ctx h memo p.place p.cursor keep = ok (r,named,out)) :
    let attempt := stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step host
      ⟨s,state⟩ ctx h memo np p keep
    (∃ next, attempt = ok (r,⟨s,next⟩,out,named) ∧ (next = state ∨
      ∃ n writes, n ≤ W ∧ StepAction host m state events next π n writes none ∧ Passed m (events ++ writes))) ∨
    ∃ reason next partialHeap cache, attempt = ok (.Err reason,⟨s,next⟩,partialHeap,cache) ∧
      HeapExtends h partialHeap ∧ WfHeap ctx.program.exprs.nodes.val partialHeap ∧
      ∃ n writes, n ≤ W ∧ StepAction host m state events next π n writes (some reason) ∧
        PlanRoom.GrowthStop m (events ++ writes) reason := by
  simpa only [true_and] using checked_operation_live physical.supply width granted s model side
    stored operand room small weighted parts le programRoom numeric nonGiven call

/-- A visit may use a memo that contains just the places read so far. The
rule in its extension suffices for checking a supplied input. -/
theorem checked_visit_live {M : Type} {host : storage.Storage M}
    {m : Lemma.Ir.Execution.Machine} {state : M} {events : List Event}
    {resume : M → List Event → Prop} (physical : StepSupply host m state events resume)
    (width : m.bits = Usize.numBits)
    (granted : Passed m events) (s : stacks.PlaceStack)
    {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo} {np : paths.NamedPaths}
    {p : stacks.Pending} {keep : Bool} {es : List Entry} {π : Place} {W : Nat}
    {r : core.result.Result outcome.Stepped storage.Stop} {named : paths.NamedPaths}
    {out : heap.Heap} {c : Ctx} (model : StepEnvCore ctx h c memo es)
    (side : StepSide c (Memo.ofEntries es) π)
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo es)
    (operand : PlaceRep ctx.program.exprs.nodes.val h p.place π) (room : HeapStepRoom h)
    (small : CellsSmall h)
    (weighted : ∀ q o, Memo.ofEntries es q = some o → o.listLen * (c.prog.maxKey + 1) ≤ W)
    (parts : π.expr.parts.length ≤ stepRoom) (le : h.cells.val.length ≤ W)
    (programRoom : planWork c.prog c.ann ≤ W)
    (numeric : ∀ q, π.expr = .number q → Fits q)
    {seen : Memo} {reads : List Place} {result : Outcome} (rule : Step c seen π reads result)
    (agree : Encode.CtxAgree ctx c.prog c.ann)
    (cached : ∃ ps, PathsSpec.PathsInv ctx h c np.paths ps)
    (hle : (Memo.ofEntries es).Le seen)
    (foundCache : ∃ qs As, FoundRep ctx.program.exprs.nodes.val h c
      (Memo.ofEntries es) np.index np.found.val qs As)
    (supply : suppliedCost c π ≤ W)
    (budget : h.cells.val.length + suppliedCost c π + c.requestPaths ≤ W + np.found.val.length)
    (requestIndex : c.requestIndex ≤ W)
    (call : np.step ctx h memo p.place p.cursor keep = ok (r,named,out)) :
    let attempt := stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step host
      ⟨s,state⟩ ctx h memo np p keep
    (∃ next, attempt = ok (r,⟨s,next⟩,out,named) ∧ (next = state ∨
      ∃ n writes, n ≤ W ∧ StepAction host m state events next π n writes none ∧
        resume next (events ++ writes) ∧ Passed m (events ++ writes))) ∨
    ∃ reason next partialHeap cache, attempt = ok (.Err reason,⟨s,next⟩,partialHeap,cache) ∧
      HeapExtends h partialHeap ∧ WfHeap ctx.program.exprs.nodes.val partialHeap ∧
      ∃ n writes, n ≤ W ∧ StepAction host m state events next π n writes (some reason) ∧
        PlanRoom.GrowthStop m (events ++ writes) reason := by
    by_cases input : ∃ l fb, ctx.program.exprs.nodes.val[p.place.expr.val]? = some (.Given l fb)
    · obtain ⟨lu,fb,hn⟩ := input
      simp only [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step,stacks.VisitBuffer.Blanket.visit,HeapSpec.vec_index_ok hn,bind_ok]
      obtain ⟨l,fallback,form,hl⟩ := exprRep_given_node operand.2 hn
      obtain ⟨live,here,back,⟨b⟩⟩ := physical.strict
      rcases b.given_step width here granted model (side.pending l fallback form) stored.2
          rule agree cached hle foundCache room operand hl form supply le budget requestIndex programRoom
          (by have := room.slack; omega) small hn call with
        ⟨writes,bill,next,⟨run,pass⟩ | ⟨reason,partialHeap,cache,run,ext,wf',stop⟩⟩
      · refine .inl ⟨next,?_,.inr ⟨W,writes,le_rfl,.given form le bill run (by simp),back pass.1,pass.2⟩⟩
        simp [run,uncurry]
      · refine .inr ⟨reason,next,partialHeap,cache,?_,ext,wf',W,writes,le_rfl,
          .given form le bill run (by simp),stop⟩
        simp [run,uncurry]
    exact checked_operation_live physical width granted s model side stored operand room small
      weighted parts le programRoom numeric input call

theorem checked_visit {M : Type} {host : storage.Storage M}
    {m : Lemma.Ir.Execution.Machine} {state : M} {events : List Event}
    (physical : StepBuffers host m state events) (width : m.bits = Usize.numBits)
    (granted : Passed m events) (s : stacks.PlaceStack)
    {ctx : context.Ctx} {h : heap.Heap} {memo : outcome.Memo} {np : paths.NamedPaths}
    {p : stacks.Pending} {keep : Bool} {es : List Entry} {π : Place} {W : Nat}
    {r : core.result.Result outcome.Stepped storage.Stop} {named : paths.NamedPaths}
    {out : heap.Heap} {c : Ctx} (model : StepEnvCore ctx h c memo es)
    (side : StepSide c (Memo.ofEntries es) π)
    (stored : Lists.MemoReads ctx.program.exprs.nodes.val h memo es)
    (operand : PlaceRep ctx.program.exprs.nodes.val h p.place π) (room : HeapStepRoom h)
    (small : CellsSmall h)
    (weighted : ∀ q o, Memo.ofEntries es q = some o → o.listLen * (c.prog.maxKey + 1) ≤ W)
    (parts : π.expr.parts.length ≤ stepRoom) (le : h.cells.val.length ≤ W)
    (programRoom : planWork c.prog c.ann ≤ W)
    (numeric : ∀ q, π.expr = .number q → Fits q)
    (strict : ∃ live : M → List Event → Prop, live state events ∧ Nonempty (StrictHost host m live))
    {seen : Memo} {reads : List Place} {result : Outcome} (rule : Step c seen π reads result)
    (agree : Encode.CtxAgree ctx c.prog c.ann)
    (cached : ∃ ps, PathsSpec.PathsInv ctx h c np.paths ps)
    (hle : (Memo.ofEntries es).Le seen)
    (foundCache : ∃ qs As, FoundRep ctx.program.exprs.nodes.val h c
      (Memo.ofEntries es) np.index np.found.val qs As)
    (supply : suppliedCost c π ≤ W)
    (budget : h.cells.val.length + suppliedCost c π + c.requestPaths ≤ W + np.found.val.length)
    (requestIndex : c.requestIndex ≤ W)
    (call : np.step ctx h memo p.place p.cursor keep = ok (r,named,out)) :
    let attempt := stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.step host
      ⟨s,state⟩ ctx h memo np p keep
    (∃ next, attempt = ok (r,⟨s,next⟩,out,named) ∧ (next = state ∨
      ∃ n writes, n ≤ W ∧ StepAction host m state events next π n writes none ∧ Passed m (events ++ writes))) ∨
    ∃ reason next partialHeap cache, attempt = ok (.Err reason,⟨s,next⟩,partialHeap,cache) ∧
      HeapExtends h partialHeap ∧ WfHeap ctx.program.exprs.nodes.val partialHeap ∧
      ∃ n writes, n ≤ W ∧ StepAction host m state events next π n writes (some reason) ∧
        PlanRoom.GrowthStop m (events ++ writes) reason := by
  simpa only [true_and] using checked_visit_live ({physical with strict := strict} : StepBuffers
    host m state events).supply width granted s model side stored operand room small weighted
    parts le programRoom numeric rule agree cached hle foundCache supply budget requestIndex call

def checkedWorkLive {M : Type} {tracing : Bool} (host : storage.Storage M) (m : Lemma.Ir.Execution.Machine)
    (initial : M) {live : M → List Event → Prop}
    {running : M → stacks.PlaceStack → List Event → Prop}
    (physical : EvalSupply host m initial tracing live running) (width : m.bits = Usize.numBits) :
    WorkModel (stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host) where
  view := fun s => s.stack
  live := fun s => ∃ events, running s.host s.stack events
  stopped := fun B reason => StackStop host m initial B reason tracing ∨ MemoStop host m initial B reason tracing
  startup := fun B reason => MemoStop host m initial B reason tracing
  failed := fun E W reason => StackStop host m initial E.length reason tracing ∨
    MemoStop host m initial E.length reason tracing ∨ StepStop host m initial E W reason tracing
  failed_of_stop := fun h => h.imp_right Or.inl
  advance := by
    rintro ⟨s,state⟩ ctx h memo np p keep es E π W r named out ⟨events,ready⟩
      c model side answer agree cached hle foundCache stored operand room small weighted supply parts le budget requestIndex programRoom nums ⟨e,mem,place⟩ call
    have hist := (physical.active.mp ready).1
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
    have rule := Lemma.Ir.step_full answer atIndex
    rw [place] at rule
    obtain ⟨next,run,rfl | ⟨n,writes,_,action,alive,pass⟩⟩ |
        ⟨reason,next,part,cache,run,ext,wf,n,writes,fits,action,stop⟩ :=
      checked_visit_live (physical.buffers ready) width hist.passed s model side stored operand
        room small weighted parts le programRoom (by rw [← place]; exact nums e mem)
        rule agree cached hle foundCache supply budget requestIndex call
    · exact .inl ⟨⟨s,next⟩,run,⟨events,ready⟩,rfl⟩
    · exact .inl ⟨⟨s,next⟩,run,⟨_,physical.active.mpr ⟨hist.step action pass,alive⟩⟩,rfl⟩
    · exact .inr ⟨reason,⟨s,next⟩,part,cache,run,ext,wf,.inr (.inr
        ⟨state,s,events,next,n,writes,hist,fits,⟨e,mem,place.symm ▸ action⟩,stop⟩)⟩
  places := by
    rintro ⟨s,state⟩ n B ⟨events,ready⟩ le
    have hist := (physical.active.mp ready).1
    obtain ⟨b,back⟩ := physical.start ready
    obtain ⟨next,⟨run,alive,pass⟩ | ⟨reason,run,bytes,failed⟩⟩ :=
      Lemma.Link.CopyTrace.checked_fresh b.places width ⟨b.here,hist.passed⟩ n
    · change Lemma.plan.premises.TableBuffer.Blanket.fresh outcome.Place host state n = _ at run
      simp only [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.places,run,bind_ok,uncurry,spec_ok]
      exact ⟨trivial,⟨_,physical.active.mpr ⟨hist.memo (.places b run) pass,back alive⟩⟩,trivial⟩
    · change Lemma.plan.premises.TableBuffer.Blanket.fresh outcome.Place host state n = _ at run
      simp only [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.places,run,bind_ok,uncurry,spec_ok]
      refine ⟨_,_,_,_,_,_,hist,le,.places b run,?_⟩
      rcases failed with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  beginMemo := by
    rintro ⟨s,state⟩ n B memo ⟨events,ready⟩ le call
    have hist := (physical.active.mp ready).1
    obtain ⟨b,back⟩ := physical.start ready
    obtain ⟨next,⟨run,alive,pass⟩ | ⟨reason,run,stop⟩⟩ :=
      Lemma.Link.MemoSpec.checked_new width b.entries b.slots b.here hist.passed n call
    · simp only [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.memo,stacks.VisitBuffer.Blanket.begin_memo,run,bind_ok,uncurry,spec_ok]
      exact ⟨trivial,⟨_,physical.active.mpr ⟨hist.memo (.start b run) pass,back alive⟩⟩,trivial⟩
    · simp only [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.memo,stacks.VisitBuffer.Blanket.begin_memo,run,bind_ok,uncurry,spec_ok]
      exact ⟨_,_,_,_,_,_,hist,le,.start b run,stop⟩
  record := by
    rintro ⟨s,state⟩ memo entry B out ⟨events,ready⟩ lt absent call
    have hist := (physical.active.mp ready).1
    obtain ⟨b,capacity,observed,back⟩ := physical.write ready memo
    obtain ⟨next,⟨run,alive,pass⟩ | ⟨reason,run,stop⟩⟩ :=
      Lemma.Link.MemoSpec.checked_push width b.slots observed b.here hist.passed absent call
    · simp only [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.record,stacks.VisitBuffer.Blanket.publish,run,bind_ok,uncurry,spec_ok]
      exact ⟨⟨_,physical.active.mpr ⟨hist.memo (.write b observed run) pass,back alive⟩⟩,trivial,trivial⟩
    · simp only [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.record,stacks.VisitBuffer.Blanket.publish,run,bind_ok,uncurry,spec_ok]
      exact .inr ⟨_,_,_,_,_,_,hist,lt,.write b observed run,stop⟩
  weaken := by
    intro a b reason le stop
    refine stop.imp ?_ (MemoStop.mono le)
    rintro ⟨state,s,events,buf,hist,lt,observed,failed⟩
    exact ⟨state,s,events,buf,hist,lt.trans_le le,observed,failed⟩
  idle := by intro s; rfl
  remove := by
    rintro ⟨s,state⟩ p t ⟨events,ready⟩ run
    obtain ⟨hist,here⟩ := physical.active.mp ready
    refine ⟨⟨t,state⟩,?_,⟨events,physical.active.mpr ⟨hist.pop run,here⟩⟩,rfl⟩
    simp [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.take,run]
  add := by
    rintro ⟨s,state⟩ p B ⟨events,ready⟩ valid lt
    simp only [stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack.schedule]
    refine spec_bind (physical.schedule ready width valid lt p) ?_
    rintro ⟨result,t,next⟩ post
    apply (spec_ok _).mpr
    cases result with
    | Err => exact .inl post.2
    | Ok => exact ⟨post.2,post.1⟩

def checkedWork {M : Type} {tracing : Bool} (host : storage.Storage M) (m : Lemma.Ir.Execution.Machine)
    (initial : M) (physical : EvalHost host m initial tracing) (width : m.bits = Usize.numBits) :
    WorkModel (stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host) :=
  checkedWorkLive host m initial physical.supply width

end Lemma.Machine
