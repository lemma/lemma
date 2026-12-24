module
public import Proofs.Machine.ExplainReads

/-! The record of a place seen (`Lemma.Machine.VisitModel.publish`) and the visit of the reads of
an entry (`Lemma.Machine.walk_reads_spec`), on a work stack and a statement of its stops. Neither
has a stop for the indices of its own, so neither names the work of an answer: a stop is one of
the work stack, which `failure` reports. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Unbounded

open Lemma.Link Lemma.Link.Lists Lemma.Link.HeapSpec Lemma.Ir Lemma.Machine Lemma.Machine.OrderKeys

variable {S : Type} {ops : eval.stacks.WorkStack S}

open Lemma.Link.MemoSpec Lemma.Bytes in
/-- The record of a place that the memo of the places seen does not hold: the memo gains the
entry, or the work stack stops. -/
theorem publish_held (work : WorkModel ops) {es : List Entry} {W : Nat}
    {blocked : eval.storage.Stop → Prop}
    (failure : ∀ {reason}, work.failed es W reason → blocked reason)
    (s : S) (active : work.live s)
    (memo : eval.outcome.Memo) (entry : eval.outcome.Entry) (indexed : MemoIndexAgrees memo)
    (fresh : ∀ (i : Nat) (e : eval.outcome.Entry), memo.entries.val[i]? = some e →
      e.place ≠ entry.place)
    (room : memo.entries.val.length + 2 ≤ Usize.max) (lt : memo.entries.val.length < es.length) :
    ops.record s memo entry ⦃ r => match r.1 with
      | .Err reason => blocked reason
      | .Ok _ => work.live r.2.1 ∧ work.view r.2.1 = work.view s ∧
        r.2.2.entries.val = memo.entries.val ++ [entry] ∧ MemoIndexAgrees r.2.2 ∧
        SlotsAdd memo.entries.val.length memo.slots.val.length r.2.2.slots.val.length ⦄ := by
  obtain ⟨o,call,post⟩ := spec_imp_exists (MemoSpec.index_of_spec memo entry.place indexed)
  cases o with
  | some i =>
    obtain ⟨e,he,eq⟩ := post
    exact absurd eq (fresh _ e he)
  | none =>
    obtain ⟨out,push,placed⟩ := spec_imp_exists (push_slots_spec memo entry indexed fresh room)
    refine spec_mono (work.record s memo entry es.length out active lt call push) ?_
    rintro ⟨result,next,stored⟩ saved
    cases result with
    | Err reason => exact failure (work.failed_of_stop saved)
    | Ok =>
      obtain ⟨available,aligned,eq⟩ := saved
      change stored = out at eq
      subst stored
      exact ⟨available,aligned,placed⟩

/-- The visit of the reads of the entry `e`: every read gets an index seen, and those not seen
before go on the stack. -/
theorem walk_reads_held {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {h0 heap1 : eval.heap.Heap} {π : Place} {named : NamedModel} {W : Nat}
    (F : WalkFix named ctx c memo es h0 W) (work : WorkModel ops)
    {blocked : eval.storage.Stop → Prop}
    (failure : ∀ {reason}, work.failed es W reason → blocked reason)
    (hsmall : es.length ≤ stepRoom)
    (hext : HeapExtends h0 heap1) (hw1 : WfHeap ctx.program.exprs.nodes.val heap1)
    {j : Nat} {e : Entry} (hj : es[j]? = some e) (hreach : Reached es π e.place)
    (rs : alloc.vec.Vec eval.outcome.Place)
    (hrs : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) rs.val e.reads)
    (D S0 : List Nat) (seen : eval.outcome.Memo) (stack : S) (active : work.live stack)
    (hWk0 : Lemma.Machine.Walk memo.entries.val es.length seen (work.view stack) D S0) :
    eval.machine.schedule_reads ops memo seen stack (alloc.vec.Vec.deref rs) ⦃ r =>
      match r.1 with
      | .Err reason => blocked reason
      | .Ok _ => work.live r.2.2 ∧ ∃ N,
        Lemma.Machine.Walk memo.entries.val es.length r.2.1 (work.view r.2.2) D (S0 ++ N) ∧
        (∀ ρ ∈ e.reads, ∃ i ∈ D ++ (S0 ++ N), ∃ e', es[i]? = some e' ∧ e'.place = ρ) ∧
        ∀ i ∈ N, ∀ e', es[i]? = some e' → Reached es π e'.place ⦄ := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hn : WfExprs ctx.program.exprs.nodes.val := F.env.2.1.1.1
  have hm := walk_memo F hext
  have hA : IsAnswer c es := F.env.2.2.2.2.2.2.1
  have hvl : memo.entries.val.length = es.length := List.Forall₂.length_eq hm.1
  have hrl : rs.val.length = e.reads.length := List.Forall₂.length_eq hrs
  unfold eval.machine.schedule_reads eval.machine.schedule_reads_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.outcome.Memo × S × Usize =>
      rs.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ rs.val.length ∧ work.live q.2.1 ∧ ∃ N,
      Lemma.Machine.Walk memo.entries.val es.length q.1 (work.view q.2.1) D (S0 ++ N) ∧
      (∀ ρ ∈ e.reads.take q.2.2.val, ∃ i ∈ D ++ (S0 ++ N), ∃ e', es[i]? = some e' ∧ e'.place = ρ) ∧
      ∀ i ∈ N, ∀ e', es[i]? = some e' → Reached es π e'.place)
  · rintro ⟨sn, st, k⟩ ⟨hk, live, N, hWk, hcov, hreachN⟩
    dsimp only at hk live hWk hcov hreachN ⊢
    unfold eval.machine.schedule_reads_loop.body
    have hlen : (Slice.len (alloc.vec.Vec.deref rs)).val = rs.val.length := by rw [Slice.len_val]; exact congrArg List.length (deref_val _)
    by_cases hlt : k < Slice.len (alloc.vec.Vec.deref rs)
    · have hlt' : k.val < rs.val.length := by rw [← hlen]; exact hlt
      simp only [hlt, ↓reduceIte]
      obtain ⟨r, hrk⟩ : ∃ r, rs.val[k.val]? = some r := ⟨_, List.getElem?_eq_getElem hlt'⟩
      obtain ⟨ρ, hρk, hr⟩ := Lemma.Ir.forall₂_getElem? hrs hrk
      have hρmem : ρ ∈ e.reads := List.mem_of_getElem? hρk
      have htake : e.reads.take (k.val + 1) = e.reads.take k.val ++ [ρ] := by
        rw [List.take_add_one, hρk]; rfl
      obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok (x := k) (y := 1#usize) (by have := rs.property; simp; omega)
      rw [slice_index_ok (v := alloc.vec.Vec.deref rs) (u := k) (x := r) (by rw [deref_val]; exact hrk), bind_ok]
      step with MemoSpec.index_of_spec sn r hWk.1.1 as ⟨o, ho⟩
      cases o with
      | some t =>
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, bind_ok, hk1]
        refine (spec_ok (cont (sn, st, k1))).mpr ?_
        dsimp only
        have hk1' : k1.val = k.val + 1 := by simpa using hk1v
        refine ⟨by omega, live, ⟨N, hWk, ?_, hreachN⟩, by omega⟩
        intro ρ' hρ'
        rw [hk1', htake, List.mem_append, List.mem_singleton] at hρ'
        rcases hρ' with hρ' | rfl
        · exact hcov ρ' hρ'
        · obtain ⟨i, hi, hiat⟩ := seen_found hWk.1 ho
          obtain ⟨e', he', hpe', -⟩ := walk_entry F hext hiat
          exact ⟨i, hi, e', he', placeFun hpe' (Lemma.Link.HeapSpec.heapExtends_place (HeapSpec.heapExtends_refl _) hr)⟩
      | none =>
        simp only [Option.isNone_none, ↓reduceIte]
        step with MemoSpec.index_of_spec { entries := memo.entries, slots := memo.slots } r
          F.env.2.2.2.2.2.1.2.2 as ⟨o1, ho1⟩
        cases o1 with
        | none =>
          exfalso
          obtain ⟨e0, he0, he0p⟩ := reads_have_entries hA hj ρ hρmem
          obtain ⟨i0, hi0⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take he0)
          obtain ⟨x0, hx0, hx0e⟩ := Lemma.Link.forall₂_getElem?' hm.1 hi0
          have hpx : PlaceRep ctx.program.exprs.nodes.val heap1 x0.place ρ := he0p ▸ hx0e.1
          exact ho1 i0 x0 hx0 ((placeRep_eq_iff hw1 hn hpx hr).mpr rfl)
        | some j' =>
          obtain ⟨x', hx', hx'r⟩ := ho1
          have hat : RustAt memo.entries.val r j'.val := ⟨x', hx', hx'r⟩
          obtain ⟨e', he', hpe', -⟩ := walk_entry F hext hat
          have he'ρ : e'.place = ρ := placeFun hpe' hr
          have hjX := seen_none hWk.1 ho hat
          obtain ⟨hseen, hok, hstk, hnd, hbd, hdbl⟩ := hWk
          have hX : (D ++ (S0 ++ N) ++ [j'.val]).Nodup :=
            List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, by
              intro a ha b hb hab; simp only [List.mem_singleton] at hb; subst hb hab; exact hjX ha⟩
          have hj'l : j'.val < es.length := by
            rw [← hvl]; exact (List.getElem?_eq_some_iff.mp hx').1
          have hXl : (D ++ (S0 ++ N) ++ [j'.val]).length ≤ es.length := by
            refine Lemma.Link.HeapSpec.nodup_length_le_of_lt hX ?_
            intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact hbd a ha
            · simp only [List.mem_singleton] at ha; subst ha; exact hj'l
          have hsl := seenRep_length hseen hnd
          have hstl := stackOf_length hok
          have hstl' := List.Forall₂.length_eq hstk
          simp only [List.length_append, List.length_singleton] at hXl hsl hstl'
          dsimp only
          rw [(vec_index_usize_eq_ok_iff _ _ _).mpr hx', bind_ok]
          refine spec_bind (publish_held work failure st live sn x' hseen.1
            (fun i y hy => by rw [hx'r]; exact ho i y hy) (by omega) (by omega)) ?_
          rintro ⟨saved,next,sn2⟩ result
          cases saved
          case Err reason =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
            exact result
          dsimp only at result ⊢
          obtain ⟨ready,same,hsn2v,hsn2x,hsn2s⟩ := result
          rw [← same] at hok hstk hstl hstl'
          simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          refine spec_bind (work.schedule next es.length { place := r, cursor := 0#usize }
            ready hok (by omega)) ?_
          rintro ⟨queued,st2⟩ post
          cases queued
          case Err reason =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
            exact failure (work.failed_of_stop post)
          obtain ⟨available,hok2,htop2,hst2⟩ := post
          simp only [uncurry, bind_ok, hk1, spec_ok]
          have hk1' : k1.val = k.val + 1 := by simpa using hk1v
          refine ⟨by omega, available, ⟨N ++ [j'.val], ⟨?_, hok2, ?_, ?_, ?_,
            hdbl.push hseen.1 hsn2v hsn2s (by omega)⟩, ?_, ?_⟩, by omega⟩
          · have := seen_push hseen hx' hsn2v hsn2x hjX
            simpa only [List.append_assoc] using this
          · rw [hst2, ← List.append_assoc]
            exact List.rel_append hstk (List.Forall₂.cons hat List.Forall₂.nil)
          · simpa only [List.append_assoc] using hX
          · intro a ha
            rw [← List.append_assoc, ← List.append_assoc] at ha
            rcases List.mem_append.mp ha with ha | ha
            · exact hbd a (by simpa only [List.append_assoc] using ha)
            · simp only [List.mem_singleton] at ha; subst ha; exact hj'l
          · intro ρ' hρ'
            rw [hk1', htake, List.mem_append, List.mem_singleton] at hρ'
            rcases hρ' with hρ' | rfl
            · obtain ⟨i, hi, hie⟩ := hcov ρ' hρ'
              refine ⟨i, ?_, hie⟩
              simp only [List.mem_append] at hi ⊢
              tauto
            · exact ⟨j'.val, by simp, e', he', he'ρ⟩
          · intro i hi e2 he2
            rcases List.mem_append.mp hi with hi | hi
            · exact hreachN i hi e2 he2
            · simp only [List.mem_singleton] at hi
              subst hi
              rw [he'] at he2
              cases he2
              rw [he'ρ]
              exact Reached.read hreach
                (List.mem_map.mpr ⟨e, List.mem_of_getElem? hj, rfl⟩) hρmem
    · have hge : k.val = rs.val.length := by
        have : ¬ k.val < (Slice.len (alloc.vec.Vec.deref rs)).val := hlt
        omega
      simp only [hlt, ↓reduceIte, spec_ok]
      refine ⟨live,N, hWk, ?_, hreachN⟩
      rw [hge, hrl, List.take_length] at hcov
      exact hcov
  · exact ⟨by simp,active, [], by simpa using hWk0, by simp, by simp⟩

end Lemma.Unbounded
