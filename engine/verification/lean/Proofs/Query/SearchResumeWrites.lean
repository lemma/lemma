module
public import Proofs.Query.ChoiceWrites
public import Proofs.Query.RustSearchMember
public import Proofs.Query.RustSearchAdd

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open QuerySearch PlanRoom Lemma.eval Lemma.eval.query.astep
open Lemma.plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {word place entry witness : Usize}

theorem SlotsAt.append_place (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (prior : List Event)
    {count : Nat} (room : count ≤ Usize.max) (layout : count * place.val < 2 ^ (m.bits - 1)) :
    ∀ s (v : alloc.vec.Vec outcome.Place) p dst,
      (∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs)) →
      v.val.length < count → v.push p = ok dst →
      ∃ next, ((Lemma.plan.typing.Slot.Blanket outcome.Place host).store s v p = ok (.Ok (),next,dst) ∧
        ∃ xs, Addressable m.bits xs ∧ live next (prior ++ xs) ∧ Passed m (prior ++ xs)) ∨
        ∃ reason, (Lemma.plan.typing.Slot.Blanket outcome.Place host).store s v p = ok (.Err reason,next,v) ∧
          ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason := by
  rintro s v p dst ⟨xs,cx,alive,pass⟩ lt push
  obtain ⟨g,next,res⟩ := SlotsAt.write slots width alive pass (v := v) p (lt_of_lt_of_le lt room)
  have bill := cx.append (Growth.push_layout g
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt lt)) layout))
  refine ⟨next,?_⟩
  rcases res with ⟨out,save,pushed,ready,passed⟩ | ⟨reason,save,stop⟩
  · cases ok_injective (push.symm.trans pushed)
    exact .inl ⟨save,_,bill,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
  · exact .inr ⟨reason,save,_,bill,by rwa [← List.append_assoc]⟩

open Classical HeapSpec QueryTable in
/-- Each extra missing projected member has one checked insertion. A
refusal occurs before the store and carries the caller's paid prefix. -/
theorem SlotsAt.projection (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {h : heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes h) {rr : ReadReps}
    {qs : List Place} {R : Place → ARec} (read : ReadRepsRep nodes h rr qs R)
    {ps : Slice outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes h) ps.val πs) (more : alloc.vec.Vec outcome.Place)
    (room : more.val.length + πs.length ≤ Usize.max)
    (layout : (more.val.length + πs.length) * place.val < 2 ^ (m.bits - 1)) :
    try_need_all (Lemma.plan.typing.Slot.Blanket outcome.Place host) rr ps more state ⦃ r =>
      ∃ xs, Addressable m.bits xs ∧
        ((live r.2.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
          eval.query.astep.try_need_all (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot eval.outcome.Place) rr ps more () = ok (r.1,r.2.1,()) ∧
          ∃ miss : List outcome.Place,
            List.Forall₂ (PlaceRep nodes h) miss (πs.filter fun π => π ∉ qs) ∧
            (r.1 = .Ok () ↔ miss = []) ∧ (∀ q, r.1 = .Err (.Need q) ↔ miss.head? = some q) ∧
            (∀ reason, r.1 ≠ .Err (.Stop reason)) ∧ r.2.1.val = more.val ++ miss.drop 1) ∨
        ∃ reason, r.1 = .Err (.Stop reason) ∧ GrowthStop m (prior ++ xs) reason ∧
          reason = .Refused ∧ ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
            m.grants (prior ++ before) bytes = false) ⦄ := by
  let active (s : M) := ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs)
  let denied (_ : M) (reason : storage.Stop) :=
    ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason
  have start : active state := ⟨[],by simp [Addressable],by simpa using here,by simpa using paid⟩
  refine spec_mono (projection_misses _ hn hw read hp more room active denied
    (SlotsAt.append_place slots width prior room layout) state start) ?_
  rintro r (⟨⟨xs,space,a,g⟩,misses⟩ | ⟨reason,eq,xs,space,stop⟩)
  · exact ⟨xs,space,.inl ⟨a,g,misses⟩⟩
  · exact ⟨xs,space,.inr ⟨reason,eq,stop,stop.denied paid space⟩⟩

open Classical HeapSpec QueryTable Lemma.Ir.AbsStep in
/-- An empty set ends strict demand. Earlier misses, including repeated
places, retain their order and the full history of the caller. -/
theorem SlotsAt.ordered (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    {nodes : List ir.program.Node} {h : heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes h) {rr : ReadReps}
    {qs : List Place} {R : Place → ARec} (read : ReadRepsRep nodes h rr qs R)
    {ps : Slice outcome.Place} {πs : List Place}
    (hp : List.Forall₂ (PlaceRep nodes h) ps.val πs) (more : alloc.vec.Vec outcome.Place)
    (room : more.val.length + πs.length ≤ Usize.max)
    (layout : (more.val.length + πs.length) * place.val < 2 ^ (m.bits - 1)) :
    try_need_in_order (Lemma.plan.typing.Slot.Blanket outcome.Place host) rr ps more state ⦃ r =>
      ∃ xs, Addressable m.bits xs ∧
        ((live r.2.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
          ∃ miss : List outcome.Place,
            List.Forall₂ (PlaceRep nodes h) miss ((readPrefix qs R πs).filter fun π => π ∉ qs) ∧
            (∀ q, r.1 = .Err (.Need q) ↔ miss.head? = some q) ∧ (∀ s, r.1 ≠ .Err (.Stop s)) ∧
            (∀ q, r.1 = .Err (.Need q) → ∃ k : Nat, ps.val[k]? = some q ∧ FirstMissing qs πs k ∧
              ∀ j < k, ∀ ρ, πs[j]? = some ρ → (R ρ).rep.isEmptyB = false) ∧
            (r.1 = .Ok true → ∀ ρ ∈ πs, ρ ∈ qs ∧ (R ρ).rep.isEmptyB = false) ∧
            (r.1 = .Ok false → ∃ ρ ∈ πs, Stops qs R ρ) ∧
            r.2.1.val = more.val ++ miss.drop 1) ∨
        ∃ reason, r.1 = .Err (.Stop reason) ∧ GrowthStop m (prior ++ xs) reason ∧
          reason = .Refused ∧ ∃ before bytes after, xs = before ++ .allocate bytes :: after ∧
            m.grants (prior ++ before) bytes = false) ⦄ := by
  let active (s : M) := ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs)
  let denied (_ : M) (reason : storage.Stop) :=
    ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason
  have start : active state := ⟨[],by simp [Addressable],by simpa using here,by simpa using paid⟩
  refine spec_mono (ordered_misses _ hn hw read hp more room active denied
    (SlotsAt.append_place slots width prior room layout) state start) ?_
  rintro r (⟨⟨xs,space,a,g⟩,misses⟩ | ⟨reason,eq,xs,space,stop⟩)
  · exact ⟨xs,space,.inl ⟨a,g,misses⟩⟩
  · exact ⟨xs,space,.inr ⟨reason,eq,stop,stop.denied paid space⟩⟩

theorem ChoiceHost.remaining (b : ChoiceHost host m live word place entry witness)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (more missing : alloc.vec.Vec outcome.Place)
    (room : more.val.length + missing.val.length ≤ Usize.max)
    (layout : (more.val.length + missing.val.length) * place.val < 2 ^ (m.bits - 1)) :
    remaining_needs (Lemma.plan.typing.Slot.Blanket outcome.Place host) (alloc.vec.Vec.deref missing) more state
      ⦃ r => ∃ xs, Addressable m.bits xs ∧ match r.1 with
        | .Ok _ => live r.2.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
            r.2.1.val = more.val ++ missing.val.drop 1
        | .Err reason => GrowthStop m (prior ++ xs) reason ⦄ := by
  let active (s : M) := ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs)
  let denied (_ : M) (reason : storage.Stop) :=
    ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason
  have start : active state := ⟨[],by simp [Addressable],by simpa using here,by simpa using paid⟩
  refine spec_mono (needs_tail (Lemma.plan.typing.Slot.Blanket outcome.Place host) more missing active denied
    (SlotsAt.append_place b.places width prior room layout) room state start) ?_
  · rintro ⟨r,out,next⟩ h
    cases r with
    | Err => exact h
    | Ok =>
      obtain ⟨⟨xs,cx,alive,pass⟩,eq⟩ := h
      exact ⟨xs,cx,alive,pass,eq⟩

theorem ChoiceHost.initial_memo (b : ChoiceHost host m live word place entry witness)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (entries : FreshHost outcome.Entry host m live entry) (fixed : Slice outcome.Entry)
    (distinct : (fixed.val.map (·.place)).Nodup) (room : fixed.val.length + 2 ≤ Usize.max)
    (dense : fixed.val.length * entry.val < 2 ^ (m.bits - 1))
    (index : max 16 (4 * fixed.val.length) * word.val < 2 ^ (m.bits - 1)) :
    search_memo (ChoiceBuffer.Blanket host) fixed state ⦃ r =>
      ∃ xs, Addressable m.bits xs ∧ match r.1 with
        | .Ok memo => live r.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
          search_memo Lemma_irEvalQueryAstepChoiceBuffer fixed () = ok (.Ok memo,()) ∧
          MemoAt memo fixed.val []
        | .Err reason => GrowthStop m (prior ++ xs) reason ⦄ := by
  let active (s : M) := ∃ xs, Addressable m.bits xs ∧ live s (prior ++ xs) ∧ Passed m (prior ++ xs)
  let denied (_ : M) (reason : storage.Stop) :=
    ∃ xs, Addressable m.bits xs ∧ GrowthStop m (prior ++ xs) reason
  obtain ⟨m0,new,h0⟩ := spec_imp_exists MemoSpec.new_ord_spec
  unfold outcome.Memo.new at new
  have space := memoStart_layout (roots := (0#usize).val) (entry := entry.val)
    (by simp : (0#usize).val * entry.val < 2 ^ (m.bits - 1))
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left _ _)) index)
  unfold search_memo
  obtain ⟨s,⟨call,alive,pass⟩ | ⟨reason,call,stop⟩⟩ :=
    MemoSpec.checked_new width entries b.index here paid 0#usize new
  · have start : active s := ⟨_,space,alive,pass⟩
    simp only [ChoiceBuffer.Blanket,ChoiceBuffer.Blanket.begin,call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch]
    refine spec_mono (fixed_entries (ChoiceBuffer.Blanket host) fixed active denied
      ?_ distinct room h0 s start) ?_
    · rintro src memo e out ⟨xs,cx,ready,passed⟩ lt ord fresh ordinary
      obtain ⟨i,find,found⟩ := spec_imp_exists (MemoSpec.index_of_spec memo e.place ord.1)
      have absent : memo.index_of e.place = ok none := by
        cases i with
        | none => exact find
        | some i =>
          obtain ⟨x,hx,eq⟩ := found
          exact absurd eq (fresh _ x hx)
      obtain ⟨g,observed⟩ := b.entries memo.entries ready
      have bill := cx.append (memoWrite_layout (capacity := g.capacity memo.entries.val.length)
        (slots := memo.slots.val.length) (used := memo.entries.val.length)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) dense)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) index))
      obtain ⟨next,⟨save,okLive,okPass⟩ | ⟨reason,save,stop⟩⟩ :=
        MemoSpec.checked_push width b.index observed ready passed absent ordinary
      · exact ⟨next,.inl ⟨by simp [ChoiceBuffer.Blanket.publish,save,uncurry],
          _,bill,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩⟩
      · exact ⟨next,.inr ⟨reason,by simp [ChoiceBuffer.Blanket.publish,save,uncurry],
          _,bill,by rwa [← List.append_assoc]⟩⟩
    · rintro ⟨r,next⟩ h
      cases r with
      | Err => exact h
      | Ok =>
        obtain ⟨⟨xs,cx,ready,passed⟩,same,atFixed⟩ := h
        refine ⟨xs,cx,ready,passed,?_,atFixed⟩
        simp only [Lemma_irEvalQueryAstepChoiceBuffer.begin,outcome.Memo.new,new,bind_ok,uncurry,
          same]
  · simp only [ChoiceBuffer.Blanket,ChoiceBuffer.Blanket.begin,call,uncurry,bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [spec_ok]
    exact ⟨_,space,stop⟩

end Lemma.Ir.Execution
