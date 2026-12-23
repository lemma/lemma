module
public import Proofs.Query.LookupDecision
public import Proofs.Query.GatherReads
public import Proofs.Query.LookupPositions
public import Proofs.Query.LookupWrites
public import Proofs.Query.RustLists2LookupSpec

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Merge QueryLists QuerySearch QueryDecide Lemma.eval PlanRoom QueryTable
open Lemma.eval.query.table Lemma.eval.query.astep Lemma.eval.query.astep.lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry place stride : Usize} {bound : Nat}
    {w : Late.World} {A : Annotations} {look : Look} {loc : outcome.Place}
    {h : heap.Heap} {gv : List Place} {R : Place → ARec}
    {Φ : Frame} {t : Expr} {ks : List Expr}

open AbsStep QueryDepthW QueryDepthW.Family RecordJoin

/-- The lookup dispatch starts with the caller's history. A concrete
search is a continuation, not a second evaluation of the key list. -/
theorem MergeHost.lookup_dispatch
    (b : MergeHost host m live word entry)
    (slots : SlotsAt outcome.Place host m live place) (reps : SlotsAt Rep host m live stride)
    (limbs : FreshHost U32 host m live 4#usize)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (fam : FamWorld w A) (env : RepsAt w A look h gv R)
    (atPlace : PlaceAt w A look.ctx.program.exprs.nodes.val h loc ⟨Φ,.lookup t ks⟩)
    (cap : h.cells.val.length ≤ heapRoom)
    (layout : LookupRoom m place stride w gv R Φ t ks bound) :
    DecisionTrace m live prior
      (lookup_decision (table.IndexBuffer.Blanket host)
        (plan.typing.Slot.Blanket outcome.Place host) (plan.typing.Slot.Blanket Rep host)
        (plan.premises.TableBuffer.Blanket U32 host) look.ctx h look loc state)
      (lookup_decision directIds (lookupDirectSlot outcome.Place) directReps SortHost.direct.limbs
        look.ctx h look loc ()) := by
  classical
  set nodes := look.ctx.program.exprs.nodes.val
  have hn : WfExprs nodes := env.env.wf.1.1
  have hw : WfHeap nodes h := env.env.wf.2.2.1
  have room := layout.index
  have bytes := layout.items
  have start : 16 * 8 < 2 ^ (m.bits - 1) := by omega
  have keyCount := layout.keys
  have hΦ := atPlace.rep.1
  cases atPlace.rep.2 with
  | lookup hnode htI hes =>
  rename_i tI ksV
  unfold lookup_decision
  simp only [HeapSpec.vec_index_ok hnode,bind_ok]
  have htp : PlaceRep nodes h {loc with expr := tI} ⟨Φ,t⟩ := ⟨hΦ,htI⟩
  obtain ⟨r0,hr0,err0,ok0⟩ := spec_imp_exists (rep_of_spec (look := look) hn hw env.reps htp)
  simp only [hr0,bind_ok]
  cases r0 with
  | Err q =>
    obtain ⟨rfl,_⟩ := (err0 q).mp rfl
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err']
    exact .done here paid fun reason e => by cases e
  | Ok val =>
  obtain ⟨seen,rep⟩ := ok0 val rfl
  obtain ⟨empty,emptyCall,_⟩ := spec_imp_exists (rep_is_empty_spec rep)
  simp only [QueryWorld.branch_ok',bind_ok,emptyCall]
  cases empty
  case true =>
    obtain ⟨xs,cost,s,⟨g,call,active,pass,direct⟩ | ⟨reason,call,denied⟩⟩ :=
      b.gather_start width here paid
    · apply DecisionTrace.extend (cost.layout (by omega) start)
      simp only [ite_true,call,direct_gather,direct,uncurry,bind_ok,allocated,
        QueryWorld.branch_ok',Gathered.into_result]
      exact .done active pass fun reason e => by cases e
    · apply DecisionTrace.stop (state := s) (cost.layout (by omega) start) denied
      simp [call,uncurry,allocated,QueryWorld.branch_err',QueryWorld.from_residual_err']
  have keyRep : List.Forall₂ (fun (x : Usize) e => ExprRep nodes x.val e)
      (alloc.vec.Vec.deref ksV).val ks := by
    simpa [alloc.vec.Vec.deref,Link.ids,List.forall₂_map_left_iff] using hes
  have len := keyRep.length_eq
  have pbytes : (alloc.vec.Vec.deref ksV).val.length * place.val < 2 ^ (m.bits - 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) layout.places
  have wbytes : (alloc.vec.Vec.deref ksV).val.length * word.val < 2 ^ (m.bits - 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by have := b.wordSize; omega)) bytes
  obtain ⟨_,keysCall,distinct,keys,rfl,hd,hk⟩ := spec_imp_exists (lookup_keys_spec hn hΦ keyRep)
  have loopCall := keysCall
  unfold lookup_keys at loopCall
  obtain ⟨xs,space,s,⟨call,active,pass⟩ | ⟨reason,call,denied⟩⟩ :=
    key_positions_loop slots b.ids width here paid pbytes wbytes _ _ _ (by simp) (by simp) loopCall
  case inr =>
    apply DecisionTrace.stop (state := s) space denied
    simp [lookup_keys,call,uncurry,allocated,QueryWorld.branch_err',QueryWorld.from_residual_err']
  apply DecisionTrace.extend space
  simp only [Bool.false_eq_true,ite_false,lookup_keys,call,loopCall,uncurry,bind_ok,allocated,
    QueryWorld.branch_ok']
  let ps := (lookupKeys ks).1.map fun e => (⟨Φ,e⟩ : Place)
  have hp : List.Forall₂ (PlaceRep nodes h) (alloc.vec.Vec.deref distinct).val ps := by
    rw [deref_val]
    exact hd
  have pslen : ps.length ≤ ks.length := lookup_places_le Φ ks
  have size : (alloc.vec.Vec.deref distinct).val.length * stride.val < 2 ^ (m.bits - 1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by rw [hp.length_eq]; omega)) layout.inputs
  obtain ⟨ys,bill,u,⟨out,copy,alive,passed,direct⟩ | ⟨reason,copy,denied⟩⟩ :=
    b.key_prefix reps width active pass hn hw env.reps layout.count (by omega) layout.cells
      start hp size (alloc.vec.Vec.new Rep) false 0#usize (by simp)
  case inr =>
    apply DecisionTrace.stop (state := u) bill denied
    simp [reps_in_order,copy,uncurry,QueryWorld.branch_err',QueryWorld.from_residual_err']
  apply DecisionTrace.extend bill
  have summary := reps_in_order_spec (look := look) hn hw env.reps
    (fun ρ mem => Nat.le_trans (Nat.add_le_add_right (layout.count ρ mem) 2) (by omega)) hp
  unfold reps_in_order at summary
  rw [direct,spec_ok] at summary
  simp only [reps_in_order,copy,direct,uncurry,bind_ok]
  cases out with
  | Err e =>
    obtain ⟨q,_,_,rfl,_⟩ := summary.1 e rfl
    simp only [QueryWorld.branch_err',bind_ok,QueryWorld.from_residual_err']
    exact .done alive passed fun reason eq => by cases eq
  | Ok input =>
  obtain ⟨n,_,_,hr,_,_⟩ := summary.2 input rfl
  have sources : List.Forall₂ (RepRep nodes h) (alloc.vec.Vec.deref input).val
      ((ps.take n).map fun ρ => (R ρ).rep) := by rw [deref_val]; exact hr
  obtain ⟨flags,fc,rfl⟩ := spec_imp_exists (lookup_flags_spec sources false)
  obtain ⟨top,tc,_⟩ := spec_imp_exists (rep_is_top_spec rep)
  simp only [QueryWorld.branch_ok',bind_ok,lookup_flags,fc,uncurry,tc]
  rw [ite_ite_same,ite_ite_same]
  split
  case isFalse => exact .done alive passed fun reason e => by cases e
  obtain ⟨zs,init,v,⟨g,make,ready,grants,ordinary⟩ | ⟨reason,make,denied⟩⟩ :=
    b.gather_start width alive passed
  case inr =>
    apply DecisionTrace.stop (state := v) (init.layout (by omega) start) denied
    simp [make,uncurry,QueryWorld.branch_err',QueryWorld.from_residual_err']
  apply DecisionTrace.extend (init.layout (by omega) start)
  simp only [make,direct_gather,ordinary,uncurry,bind_ok,QueryWorld.branch_ok']
  split
  case isTrue =>
    simp only [Gathered.into_result,bind_ok]
    exact .done ready grants fun reason e => by cases e
  have hg := gathered_new_spec nodes h
  rw [ordinary,spec_ok] at hg
  obtain ⟨us,spaceRead,w1,⟨g1,first,live1,pass1,ord1⟩ | ⟨reason,discard,first,stop⟩⟩ :=
    b.gather_read slots width ready grants hn hw hg htp (by simp; omega) (by omega)
      layout.cells start layout.places
  case inr =>
    apply DecisionTrace.stop (state := w1) spaceRead stop
    simp [first,uncurry,QueryWorld.branch_err',QueryWorld.from_residual_err']
  apply DecisionTrace.extend spaceRead
  simp only [first,direct_read,ord1,uncurry,bind_ok,QueryWorld.branch_ok']
  have hg1 := gathered_read_spec hn hw hg htp (by simp; omega)
  rw [ord1,spec_ok] at hg1
  simp only [List.not_mem_nil,ite_false,List.nil_append] at hg1
  obtain ⟨vs,cost,w2,⟨g2,rest,live2,pass2,ord2⟩ | ⟨reason,discard,rest,stop⟩⟩ :=
    b.gather_loop (rs := [⟨Φ,t⟩]) (a := ARep.empty) (any := false) slots width live1 pass1
      hn hw hp g1 0#usize (by simpa [readsAdd] using hg1.1) (by simp only [List.length_singleton]; omega)
      (by omega) layout.cells start layout.places
  case inr =>
    apply DecisionTrace.stop (state := w2) cost stop
    simp [try_read_places,rest,uncurry,QueryWorld.branch_err',QueryWorld.from_residual_err']
  apply DecisionTrace.extend cost
  obtain ⟨tables,read,_⟩ := spec_imp_exists (lists_of_spec rep)
  obtain ⟨tabs,htabs,small⟩ := layout.tables fam env atPlace seen rep read
  have fit : tabRows tabs + 3 ≤ Usize.max := by omega
  obtain ⟨⟨result,⟨⟩⟩,directCall,fail,_⟩ := spec_imp_exists
    (lookup_tables_loop_spec h (alloc.vec.Vec.deref keys) (alloc.vec.Vec.deref input)
      sources tables htabs hw fit)
  simp only [try_read_places,rest,ord2,uncurry,bind_ok,QueryWorld.branch_ok',read]
  cases result with
  | Err reason => exact False.elim (Nat.not_lt_of_ge cap (fail _ rfl).2)
  | Ok answer =>
  obtain ⟨costs,bills,last,⟨run,lastLive,allPaid⟩ | ⟨reason,run,stop⟩⟩ :=
    b.lookup_candidates_return limbs width live2 pass2 sources htabs hw fit directCall
  all_goals
    have fits := conflict_layout bills b.wordSize le_rfl
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) layout.cells)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) bytes)
  · apply DecisionTrace.extend fits
    simp only [run,directCall,uncurry,bind_ok,QueryWorld.branch_ok']
    exact .done lastLive allPaid fun reason e => by cases e
  · apply DecisionTrace.stop (state := last) fits stop
    simp [run,uncurry,QueryWorld.branch_err',QueryWorld.from_residual_err']

end Lemma.Ir.Execution
