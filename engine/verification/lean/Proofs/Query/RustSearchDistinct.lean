module
public import Proofs.Query.DirectKeyOps

public import Proofs.Query.RustLists2Small
public import Proofs.Query.RustSearchJunction

/-! `distinct` of `astep.rs` gives the places of a list
each once, in the order of their first occurrences: `List.eraseDups` (`andOrPlaces` for the
operands of `and` and `or`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QuerySearch

open Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir
open Lemma.Ir.AbsStep

open Classical in
theorem eraseDups_snoc (l : List Place) (x : Place) :
    (l ++ [x]).eraseDups = if x ∈ l then l.eraseDups else l.eraseDups ++ [x] := by
  rw [List.eraseDups_append]
  by_cases h : x ∈ l
  · simp [h, List.removeAll]
  · simp [h, List.removeAll, List.eraseDups_cons]

open Classical in
/-- Each new operand enters the index before the vector. A refusal at
either point discards the unfinished result. -/
theorem distinct_with_storage {M : Type} (ix : eval.table.IndexBuffer M)
    (buf : plan.typing.Slot M eval.outcome.Place) {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {ps : Slice eval.outcome.Place}
    {πs : List Place} (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs)
    (hroom : πs.length + 2 ≤ Usize.max) (state : M)
    (active : M → Prop) (denied : M → eval.storage.Stop → Prop)
    (start : ∀ t, eval.table.KeyTable.new = ok t → ∃ next,
      (ix.index state = ok (.Ok t,next) ∧ active next) ∨
      ∃ reason, ix.index state = ok (.Err reason,next) ∧ denied next reason)
    (mark : ∀ s (t : eval.table.KeyTable) key value added dst, active s →
      t.entries.val.length < πs.length → t.insert key value = ok (added,dst) →
      ∃ next, (ix.remember s t key value = ok (.Ok added,next,dst) ∧ active next) ∨
        ∃ reason, ix.remember s t key value = ok (.Err reason,next,t) ∧ denied next reason)
    (write : ∀ s (v : alloc.vec.Vec eval.outcome.Place) p dst, active s →
      v.val.length < πs.length → v.push p = ok dst →
      ∃ next, (buf.store s v p = ok (.Ok (),next,dst) ∧ active next) ∨
        ∃ reason, buf.store s v p = ok (.Err reason,next,v) ∧ denied next reason) :
    eval.query.astep.try_distinct ix buf ps state ⦃ r =>
      (active r.2 ∧ ∃ v, r.1 = .Ok v ∧ List.Forall₂ (PlaceRep nodes heap) v.val πs.eraseDups) ∨
      ∃ reason, r.1 = .Err reason ∧ denied r.2 reason ⦄ := by
  have hlen : ps.val.length = πs.length := hp.length_eq
  unfold eval.query.astep.try_distinct
  obtain ⟨t0, ht0, he0, hw0⟩ := spec_imp_exists new_spec
  obtain ⟨mid,⟨call,live⟩ | ⟨reason,call,stop⟩⟩ := start t0 ht0
  case inr =>
    simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from,spec_ok,stop]
  simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  unfold eval.query.astep.try_distinct_loop
  apply loop.spec_decr_nat
    (measure := fun q : M × alloc.vec.Vec eval.outcome.Place × eval.table.KeyTable × Usize =>
      πs.length - q.2.2.2.val)
    (inv := fun q => active q.1 ∧ q.2.2.2.val ≤ πs.length ∧
      SeenRep nodes heap q.2.1.val q.2.2.1 (πs.take q.2.2.2.val).eraseDups)
  · rintro ⟨s,v,t,k⟩ ⟨ready,hk,hs⟩
    dsimp only at ready hk hs ⊢
    unfold eval.query.astep.try_distinct_loop.body
    by_cases hlt : ¬ k ≥ Slice.len ps
    · have hlt' : k.val < πs.length := by
        have := Slice.len_val ps
        rw [← hlen]; scalar_tac
      obtain ⟨ρ, hρ⟩ : ∃ ρ, πs[k.val]? = some ρ := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨p, hpe, hpr⟩ := Lemma.Link.forall₂_getElem?' hp hρ
      have htake : πs.take (k.val + 1) = πs.take k.val ++ [ρ] := by
        rw [List.take_add_one, hρ]; rfl
      have hel : (πs.take k.val).eraseDups.length ≤ k.val := by
        have := ((nodup_eraseDups (πs.take k.val)).subperm
          (fun x hx => List.mem_eraseDups.mp hx)).length_le
        simp only [List.length_take] at this
        omega
      have hvl : v.val.length = (πs.take k.val).eraseDups.length := hs.1.length_eq
      simp only [hlt, ↓reduceIte, Lemma.Link.typ_slice_index _ _ _ hpe, bind_ok]
      obtain ⟨⟨b, t1⟩, hins, hin, hnin⟩ := spec_imp_exists (seen_insert_spec hn hw hs hpr
        (alloc.vec.Vec.len v) (alloc.vec.Vec.len_val _) (by omega))
      obtain ⟨next,⟨found,active'⟩ | ⟨reason,found,stop⟩⟩ :=
        mark s t _ _ b t1 ready ((seenRep_entries hs).trans_lt (by omega)) hins
      case inr =>
        simp [found,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,spec_ok,stop]
      simp only [found,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; scalar_tac)
      have hk1' : k1.val = k.val + 1 := by simpa using hk1v
      by_cases hm : ρ ∈ (πs.take k.val).eraseDups
      · obtain ⟨rfl, rfl⟩ := hin hm
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hk1, spec_ok]
        rw [hk1']
        refine ⟨⟨active',by omega, ?_⟩, by omega⟩
        rw [htake, eraseDups_snoc, ite_eq_left (List.mem_eraseDups.mp hm)]
        exact hs
      · obtain ⟨rfl, hs'⟩ := hnin hm
        obtain ⟨v1, hv1, hv1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v p (by omega))
        obtain ⟨out,⟨save,valid⟩ | ⟨reason,save,stop⟩⟩ := write next v p v1 active' (by omega) hv1
        case inr =>
          simp [save,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from,spec_ok,stop]
        simp only [↓reduceIte,save,bind_ok,uncurry,hk1,spec_ok]
        rw [hk1']
        refine ⟨⟨valid,by omega, ?_⟩, by omega⟩
        rw [htake, eraseDups_snoc, ite_eq_right (fun h => hm (List.mem_eraseDups.mpr h)), hv1v]
        exact hs'
    · simp only [not_not.mp hlt, ↓reduceIte, spec_ok]
      have hge : πs.length ≤ k.val := by
        have := Slice.len_val ps
        rw [← hlen]; scalar_tac
      rw [List.take_of_length_le hge] at hs
      exact .inl ⟨ready,v,rfl,hs.1⟩
  · exact ⟨live,by simp, seenRep_nil he0 hw0⟩

open Classical in
/-- **`distinct`**: the places each once, in the order of their first occurrences. -/
theorem distinct_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) {ps : Slice eval.outcome.Place}
    {πs : List Place} (hp : List.Forall₂ (PlaceRep nodes heap) ps.val πs)
    (hroom : πs.length + 2 ≤ Usize.max) :
    Lemma.Link.QueryLists.directDistinct ps ⦃ r => List.Forall₂ (PlaceRep nodes heap) r.val πs.eraseDups ⦄ := by
  unfold Lemma.Link.QueryLists.directDistinct
  refine spec_bind (distinct_with_storage QueryTable.directIds
    (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place)
    hn hw hp hroom () (fun _ => True) (fun _ _ => False) ?_ ?_ ?_) ?_
  · intro t call
    exact ⟨(),.inl ⟨by simp [plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,call],trivial⟩⟩
  · intro s t key value added dst _ _ call
    exact ⟨s,.inl ⟨by cases s; simp [plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,call,uncurry],trivial⟩⟩
  · intro s row p dst _ _ push
    exact ⟨s,.inl ⟨by simp [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,push],trivial⟩⟩
  · rintro ⟨r,⟨⟩⟩ (⟨_,v,eq,rep⟩ | ⟨_,_,bad⟩)
    · cases eq
      simpa only [uncurry,plan.types.copied,spec_ok] using rep
    · exact False.elim bad

end Lemma.Link.QuerySearch
