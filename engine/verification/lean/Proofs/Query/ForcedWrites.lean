module
public import Proofs.Query.OutcomeWrites
public import Proofs.Query.RustLists1Elem

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch Lemma.eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Link.Lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word entry : Usize} {bound : Nat}
    {nodes : List ir.program.Node} {h : heap.Heap} {look : Look}
    {seen : List Place} {R : Place → ARec}

/-- Forcing a ready row creates its set of outcomes. A suspended row needs
    its own place, and copies a set only when that place has outcomes. -/
theorem MergeHost.checked_force (b : MergeHost host m live word entry)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (given : ReadRepsRep nodes h look.reps seen R)
    (count : ∀ ρ ∈ seen, (R ρ).rep.size ≤ bound)
    (space : h.cells.val.length ≤ bound) (pos : 0 < bound) (room : bound + 2 ≤ Usize.max)
    {t : Usize} {thunk : Thunk} (ht : ThunkRep nodes h t.val thunk) :
    ∃ writes, MergeWrites bound writes ∧ ∃ next,
      let checked := lists.try_forced_of (table.IndexBuffer.Blanket host) h look t state
      (∃ result, checked = ok (result,next) ∧ live next (prior ++ writes) ∧
        Passed m (prior ++ writes) ∧ lists.try_forced_of directIds h look t () = ok (result,())) ∨
      ∃ reason, checked = ok (.Err (.Stop reason),next) ∧ GrowthStop m (prior ++ writes) reason := by
  cases thunk with
  | ready u =>
    obtain ⟨_,read,v,rfl,hv⟩ := spec_imp_exists (thunk_read_ready ht)
    obtain ⟨xs,ax,next,result⟩ := b.outcome width hw (OutcomeRep.val hv) space pos here paid
    refine ⟨_,ax,next,?_⟩
    rcases result with ⟨dst,call,active,grants,direct⟩ | ⟨reason,call,stop⟩
    · refine .inl ⟨.Ok (some (dst,none)),?_,active,grants,?_⟩ <;>
        simp only [lists.try_forced_of,read,call,direct,uncurry,bind_ok,lists.allocated,
          QueryWorld.branch_ok']
    · refine .inr ⟨_,?_,stop⟩
      simp only [lists.try_forced_of,read,call,uncurry,bind_ok,lists.allocated,
        QueryWorld.branch_err',QueryWorld.from_residual_err']
  | pending e Φ =>
    obtain ⟨_,read,p,rfl,hp⟩ := spec_imp_exists (thunk_read_pending ht)
    obtain ⟨r,get,_,someRep⟩ := spec_imp_exists (rep_of_spec hn hw given hp)
    simp only [lists.try_forced_of,read,bind_ok,get]
    cases r with
    | Err reason =>
      exact ⟨[],.empty,state,.inl ⟨.Err reason,by simp [QueryWorld.branch_err',
        QueryWorld.from_residual_err'],by simpa using here,by simpa using paid,
        by simp [QueryWorld.branch_err',QueryWorld.from_residual_err']⟩⟩
    | Ok val =>
      obtain ⟨seenAt,rep⟩ := someRep val rfl
      obtain ⟨empty,test,_⟩ := spec_imp_exists (rep_isEmptyB_spec rep)
      simp only [QueryWorld.branch_ok',bind_ok,test]
      cases empty with
      | true => exact ⟨[],.empty,state,.inl ⟨_,rfl,by simpa using here,by simpa using paid,rfl⟩⟩
      | false =>
        obtain ⟨xs,ax,next,result⟩ := b.replica width here paid rep (count _ seenAt) room
        refine ⟨_,ax,next,?_⟩
        rcases result with ⟨dst,call,active,grants,direct⟩ | ⟨reason,call,stop⟩
        · refine .inl ⟨.Ok (some (dst,some p)),?_,active,grants,?_⟩ <;>
            simp only [Bool.false_eq_true,↓reduceIte,call,direct,uncurry,bind_ok,lists.allocated,
              QueryWorld.branch_ok']
        · refine .inr ⟨_,?_,stop⟩
          simp only [Bool.false_eq_true,↓reduceIte,call,uncurry,bind_ok,lists.allocated,
            QueryWorld.branch_err',QueryWorld.from_residual_err']

end Lemma.Ir.Execution
