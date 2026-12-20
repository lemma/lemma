module
public import Proofs.Machine.Eval
public import Proofs.Sites.U4RowEdge

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine
open Lemma.Link Lemma.Ir

/-- Lookup by the resolved Core label. The first index selects the member's
place in the root vector. The second selects its answer in the memo. -/
def RootLookup (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (roots : List eval.outcome.Place) (memo : eval.outcome.Memo) (es : List Entry) : Prop :=
  ∀ (D : Definition), c.prog.definitions[c.prog.root]? = some D →
    ∀ label : Usize, ∃ position, ctx.member_index ctx.program.root label = ok position ∧
      match position with
      | none => D.member label.val = none
      | some i => ∃ m place idx stored e,
        D.member label.val = some m ∧ D.members[i.val]? = some m ∧
        roots[i.val]? = some place ∧ PlaceRep ctx.program.exprs.nodes.val heap place
          ⟨c.rootInstance.frame m.label,m.expr⟩ ∧
        memo.index_of place = ok (some idx) ∧ memo.entries.val[idx.val]? = some stored ∧
        es[idx.val]? = some e ∧ e.place = ⟨c.rootInstance.frame m.label,m.expr⟩ ∧
        OutcomeRep ctx.program.exprs.nodes.val heap stored.outcome e.outcome

theorem root_lookup {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {roots : List eval.outcome.Place} {memo : eval.outcome.Memo} {es : List Entry}
    {ps : List Place} (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap)
    (order : ∃ D, c.prog.definitions[c.prog.root]? = some D ∧
      ps = memberPlaces (.mk c.prog.root [] []) D.members)
    (places : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap) roots ps)
    (mem : MemoRep c ctx.program.exprs.nodes.val heap memo es)
    (cover : ∀ π, c.RootPlace π → HasEntry es π) :
    RootLookup ctx heap c roots memo es := by
  intro D hD label
  obtain ⟨D',other,rfl⟩ := order
  rw [hD] at other
  cases other
  obtain ⟨defs,-,root,-⟩ := rep.1
  obtain ⟨d,hd,dr⟩ := scan_forall₂_get? defs _ _ hD
  obtain ⟨pos,call,found⟩ := spec_imp_exists
    (TableSpec.member_index_find wf.2.2.2.2 ctx.program.root label)
  rw [root.1,hd] at found
  dsimp only at found
  have same : d.members.val.findIdx? (fun x => decide (x.label = label)) =
      D.members.findIdx? (fun x => decide (x.label = label.val)) := by
    refine RoomUnit.findIdx?_forall₂ (R := MemberRep ctx.program.exprs.nodes.val) ?_ dr.1
    intro x y rel
    have eq : x.label.val = y.label := rel.1.1
    rw [decide_eq_decide,← eq]
    exact ⟨fun h => congrArg (·.val) h,fun h => UScalar.eq_of_val_eq h⟩
  rw [same] at found
  refine ⟨pos,call,?_⟩
  cases pos with
  | none => exact TableSpec.find?_none_of_findIdx? found.symm
  | some i =>
    obtain ⟨m,atMember,first⟩ := TableSpec.find?_of_findIdx? (k := i.val) found.symm
    let π : Place := ⟨c.rootInstance.frame m.label,m.expr⟩
    have rootPlace : c.RootPlace π := ⟨D,m,hD,List.mem_of_getElem? atMember,rfl⟩
    obtain ⟨place,atPlace,pr⟩ := scan_forall₂_get? places i.val π
      (by simp [memberPlaces,List.getElem?_map,atMember,π,Ctx.rootInstance])
    obtain ⟨o,lookup,absent,hit⟩ := spec_imp_exists (index_of_spec wf.1.1 wf.2.2.1 mem pr)
    cases o with
    | none =>
      obtain ⟨e,he,eq⟩ := cover π rootPlace
      exact False.elim (absent.mp rfl e he eq)
    | some idx =>
      obtain ⟨e,atEntry,eq⟩ := hit idx rfl
      obtain ⟨stored,read,er⟩ := (memoRep_get mem).2 _ _ atEntry
      exact ⟨m,place,idx,stored,e,first,atMember,atPlace,pr,lookup,read,atEntry,eq,er.2⟩

end Lemma.Machine
