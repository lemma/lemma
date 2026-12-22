module
public import Proofs.Machine.TreeRoom
public import Proofs.Steps.GivenContext

/-! `Request::amounts`: the amounts of a supplied value that the rule of its `given` may read, in
the order in which it reads their paths (`ReqVal.pathsRead`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- The value `a` of the table of a request is the amount `y`. -/
def AmRep (vals : List eval.request.ReqVal) (heap : eval.heap.Heap) (a : Usize) (y : ReqVal) :
    Prop :=
  ReqValRep vals heap a.val y ∧ ∃ n fs, y = .amount n fs

/-- The units that a value names when it is an amount, in order. -/
def amountFactors : ReqVal → List (Key × Nat × Nat × Int)
  | .amount _ fs => fs
  | _ => []

/-- The units that an item of a list names: those of an amount, or of the ends of a range. -/
def itemFactors : ReqVal → List (Key × Nat × Nat × Int)
  | .range a b => amountFactors a ++ amountFactors b
  | v => amountFactors v

/-- The units that reading a supplied value reads, in order (`ReqVal.pathsRead` gives their paths). -/
def _root_.Lemma.Ir.ReqVal.factorsRead : ReqVal → List (Key × Nat × Nat × Int)
  | .list items => items.flatMap itemFactors
  | v => itemFactors v

theorem amountFactors_paths (v : ReqVal) : (amountFactors v).map (·.1) = amountPaths v := by
  cases v <;> rfl

theorem itemFactors_paths (v : ReqVal) : (itemFactors v).map (·.1) = itemPaths v := by
  cases v <;> simp [itemFactors, itemPaths, amountFactors_paths]

theorem factorsRead_paths (v : ReqVal) : v.factorsRead.map (·.1) = v.pathsRead := by
  cases v <;> simp [ReqVal.factorsRead, ReqVal.pathsRead, itemFactors_paths, List.map_flatMap]

/-- Whether a value of the table of a request is an amount. -/
def isAmount : eval.request.ReqVal → Bool
  | .Amount _ _ => true
  | _ => false

theorem rep_isAmount {vals : List eval.request.ReqVal} {heap : eval.heap.Heap} {i : Nat}
    {x : ReqVal} (h : ReqValRep vals heap i x) :
    ∃ r, vals[i]? = some r ∧
      ((isAmount r = true ∧ ∃ n fs, x = .amount n fs) ∨
        (isAmount r = false ∧ amountFactors x = [])) := by
  cases h with
  | amount h _ _ _ => exact ⟨_, h, .inl ⟨rfl, _, _, rfl⟩⟩
  | bool h => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  | num h _ _ => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  | text h _ => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  | ratio h _ _ => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  | range h _ _ => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  | list h _ => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩
  | rows h _ => exact ⟨_, h, .inr ⟨rfl, rfl⟩⟩

abbrev amountDirect := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot Usize

/-- A range endpoint contributes one ID exactly when it is an amount. -/
theorem record_amount_ok {rq : eval.request.Request} {heap : eval.heap.Heap} {a : Usize}
    {x : ReqVal} (found : alloc.vec.Vec Usize)
    (hx : ReqValRep rq.values.val heap a.val x) (hroom : found.val.length + 1 ≤ Usize.max) :
    ∃ f am ys, rq.record_amount amountDirect a found () = ok (.Ok (),f,()) ∧
      f.val = found.val ++ am ∧ List.Forall₂ (AmRep rq.values.val heap) am ys ∧
      ys.flatMap amountFactors = amountFactors x ∧ am.length ≤ 1 := by
  obtain ⟨r,hr,hc⟩ := rep_isAmount hx
  unfold eval.request.Request.record_amount
  rw [scan_vec_index_ok _ _ _ hr]
  simp only [bind_ok]
  rcases hc with ⟨h,n,fs,rfl⟩ | ⟨h,none⟩
  · cases r <;> try contradiction
    obtain ⟨f,call,len⟩ := spec_imp_exists (alloc.vec.Vec.push_spec found a hroom)
    exact ⟨f,[a],[.amount n fs],by simp [
      plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,call,uncurry],
      len,.cons ⟨hx,n,fs,rfl⟩ .nil,by simp,by simp⟩
  · refine ⟨found,[],[],?_,by simp,.nil,by simp [none],by simp⟩
    cases r <;> first | rfl | contradiction

/-- Amount IDs of a list item, preserving both endpoints even when equal. -/
theorem amounts_of_item_spec {rq : eval.request.Request} {heap : eval.heap.Heap} {v : Usize}
    {x : ReqVal} (found : alloc.vec.Vec Usize)
    (hrep : ReqValRep rq.values.val heap v.val x) (hroom : found.val.length + 2 ≤ Usize.max) :
    ∃ f am ys, rq.amounts_of_item amountDirect v found () = ok (.Ok (),f,()) ∧
      f.val = found.val ++ am ∧ List.Forall₂ (AmRep rq.values.val heap) am ys ∧
      ys.flatMap amountFactors = itemFactors x ∧ am.length ≤ 2 := by
  obtain ⟨f,am,ys,call,len,rep,facts,count⟩ := record_amount_ok found hrep (by omega)
  unfold eval.request.Request.amounts_of_item
  unfold eval.request.Request.record_amount at call
  cases hrep with
  | range eq first last =>
    rename_i a b lo hi
    obtain ⟨f₁,leftIds,xs,one,len₁,rep₁,facts₁,count₁⟩ := record_amount_ok found first (by omega)
    have small : f₁.val.length ≤ found.val.length + 1 := by rw [len₁,List.length_append]; omega
    obtain ⟨f₂,bs,zs,two,len₂,rep₂,facts₂,count₂⟩ := record_amount_ok f₁ last (by omega)
    rw [scan_vec_index_ok _ _ _ eq]
    exact ⟨f₂,leftIds ++ bs,xs ++ zs,
      by simp [one,two,uncurry,core.result.Result.Insts.CoreOpsTry.branch],
      by rw [len₂,len₁,List.append_assoc], List.rel_append rep₁ rep₂,
      by rw [List.flatMap_append,facts₁,facts₂,itemFactors],
      by rw [List.length_append]; omega⟩
  | bool h | text h _ | num h _ _ | ratio h _ _ | list h _ | rows h _ | amount h _ _ _ =>
    rw [scan_vec_index_ok _ _ _ h] at call ⊢
    simp only [bind_ok] at call ⊢
    exact ⟨f,am,ys,call,len,rep,facts,by omega⟩

theorem flatMap_take_succ {α β : Type} (f : α → List β) (xs : List α) {i : Nat}
    (hi : i < xs.length) :
    (xs.take (i + 1)).flatMap f = (xs.take i).flatMap f ++ f xs[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.flatMap_append]
  simp

theorem scan_items_spec {rq : eval.request.Request} {heap : eval.heap.Heap}
    {items : Slice Usize} {ys : List ReqVal}
    (hi : List.Forall₂ (ReqValRep rq.values.val heap) (items.val.map (·.val)) ys)
    (hl64 : ys.length ≤ stepRoom) :
    eval.request.Request.scan_items amountDirect rq items (alloc.vec.Vec.new Usize) () ⦃ r =>
      r.1 = .Ok () ∧ ∃ zs, List.Forall₂ (AmRep rq.values.val heap) r.2.1.val zs ∧
        zs.flatMap amountFactors = ys.flatMap itemFactors ⦄ := by
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hlen : items.val.length = ys.length := by simpa using List.Forall₂.length_eq hi
  unfold eval.request.Request.scan_items eval.request.Request.scan_items_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × plan.occurrences.Direct × Usize) =>
      items.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ items.val.length ∧ q.1.val.length ≤ 2 * q.2.2.val ∧
      ∃ zs, List.Forall₂ (AmRep rq.values.val heap) q.1.val zs ∧
        zs.flatMap amountFactors = (ys.take q.2.2.val).flatMap itemFactors)
  · rintro ⟨found,⟨⟩,i⟩ ⟨hi0,hf,zs,hzs,hzp⟩
    simp only at hi0 hf hzs hzp ⊢
    unfold eval.request.Request.scan_items_loop.body
    by_cases hlt : i < Slice.len items
    · have hil : i.val < items.val.length := by simpa using hlt
      have hyi : i.val < ys.length := by omega
      let id := items.val[i.val]
      have row : Slice.index_usize items i = ok id := HeapSpec.slice_index_ok (List.getElem?_eq_getElem hil)
      have hR : ReqValRep rq.values.val heap id.val ys[i.val] := by
        have := given_forall₂_getElem? hi i.val
        simp only [List.getElem?_map, List.getElem?_eq_getElem hil, Option.map_some,
          List.getElem?_eq_getElem hyi] at this
        exact this
      obtain ⟨f1,am,ys1,call,hf1,hr1,hp1,hl1⟩ := amounts_of_item_spec found hR (by omega)
      simp only [hlt,ite_true,row,call,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      step as ⟨i1, hi1⟩
      have hl2 : f1.val.length ≤ 2 * i1.val := by rw [hf1,List.length_append]; omega
      refine ⟨by omega, hl2, ⟨zs ++ ys1, ?_, ?_⟩, by omega⟩
      · rw [hf1]; exact List.rel_append hzs hr1
      · rw [hi1,flatMap_take_succ _ _ hyi,List.flatMap_append,hzp,hp1]
    · simp only [hlt, ite_false, spec_ok]
      have hil : items.val.length ≤ i.val := by simpa using hlt
      have hie : i.val = ys.length := by omega
      refine ⟨trivial,zs,hzs,?_⟩
      rw [hzp,hie,List.take_length]
  · exact ⟨by simp, by simp, [], .nil, by simp⟩

theorem try_amounts_ok {rq : eval.request.Request} {heap : eval.heap.Heap} {v : Usize}
    {rv : ReqVal} (hrep : ReqValRep rq.values.val heap v.val rv) (hroom : ReqStepRoom rv) :
    ∃ am ys, rq.try_amounts amountDirect v () = ok (.Ok am,()) ∧
      List.Forall₂ (AmRep rq.values.val heap) am.val ys ∧
      ys.flatMap amountFactors = rv.factorsRead := by
  have word : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hnew : (alloc.vec.Vec.new Usize).val = [] := rfl
  have keep := hrep
  unfold eval.request.Request.try_amounts
  cases hrep with
  | list h hi =>
    rename_i vi ys
    have vals : List.Forall₂ (ReqValRep rq.values.val heap)
        ((alloc.vec.Vec.deref vi).val.map (·.val)) ys := by
      simpa [ids, alloc.vec.Vec.deref] using hi
    obtain ⟨⟨r,am,u⟩,call,hr,zs,seen,facts⟩ :=
      spec_imp_exists (scan_items_spec vals (hroom _ .refl).1)
    rw [scan_vec_index_ok _ _ _ h]
    simp only at hr seen facts
    subst r
    exact ⟨am,zs,by simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch],seen,facts⟩
  | bool h | text h _ | num h _ _ | ratio h _ _ | range h _ _ | rows h _ | amount h _ _ _ =>
    obtain ⟨f,am,ys,call,len,rep,facts,_⟩ :=
      amounts_of_item_spec (alloc.vec.Vec.new Usize) keep (by rw [hnew]; simp; omega)
    rw [scan_vec_index_ok _ _ _ h]
    rw [hnew,List.nil_append] at len
    exact ⟨f,ys,by simp [call,uncurry,core.result.Result.Insts.CoreOpsTry.branch],
      by rw [len]; exact rep, facts⟩

/-- The factor list retains the source order, including repeated unit paths. -/
theorem amounts_factors_spec {rq : eval.request.Request} {heap : eval.heap.Heap} {v : Usize}
    {rv : ReqVal} (hrep : ReqValRep rq.values.val heap v.val rv) (hroom : ReqStepRoom rv) :
    eval.request.Request.amounts rq v ⦃ am => ∃ ys,
      List.Forall₂ (AmRep rq.values.val heap) am.val ys ∧
      ys.flatMap amountFactors = rv.factorsRead ⦄ := by
  obtain ⟨am,ys,call,rep,facts⟩ := try_amounts_ok hrep hroom
  unfold eval.request.Request.amounts
  simp only [call,uncurry,bind_ok,spec_ok]
  exact ⟨ys,rep,facts⟩

/-- `Request::amounts` gives the amounts of a value that one step can read, in the order of the
paths that reading the value reads. -/
theorem amounts_spec {rq : eval.request.Request} {heap : eval.heap.Heap} {v : Usize}
    {rv : ReqVal} (hrep : ReqValRep rq.values.val heap v.val rv) (hroom : ReqStepRoom rv) :
    eval.request.Request.amounts rq v ⦃ am => ∃ ys,
      List.Forall₂ (AmRep rq.values.val heap) am.val ys ∧
      ys.flatMap amountPaths = rv.pathsRead ⦄ := by
  refine spec_mono (amounts_factors_spec hrep hroom) ?_
  rintro am ⟨ys, h1, h2⟩
  refine ⟨ys, h1, ?_⟩
  rw [← factorsRead_paths, ← h2, List.map_flatMap]
  simp only [amountFactors_paths]

end Lemma.Machine
