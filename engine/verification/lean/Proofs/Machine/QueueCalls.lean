module
public import Proofs.Machine.RunLoop1
public import Proofs.Machine.QueueWriter

/-! The loop of `run_total` over the queue, for every place of the request:
from the places of a queue, the run of each and the places that it gives (`placed_from`), until
every place of the request (`PlacedIn`) has an entry. The reads of the rule of each entry are kept
beside the memo (`KeptRep`), so that no rule is stepped again. A place found goes on the queue
unless it is processed. The loop stops only for the work. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- `KeyTable::get` of a key finds nothing exactly when the table does not hold the key. -/
theorem tableHolds_get {t : eval.table.KeyTable} {ks : List (Usize × Usize × Usize)}
    (h : TableHolds t ks) (key : Usize × Usize × Usize) :
    eval.table.KeyTable.get t key ⦃ r => r = none ↔ key ∉ ks ⦄ := by
  rw [Lemma.Link.TableSpec.get_eq t key h.1, spec_ok, Option.map_eq_none_iff, List.find?_eq_none,
    ← h.2]
  constructor
  · intro hall hm
    obtain ⟨e, he, hek⟩ := List.mem_map.mp hm
    exact hall e he ((Lemma.Link.TableSpec.keyIs_iff key e).mpr hek)
  · intro hnot e he hp
    exact hnot (List.mem_map.mpr ⟨e, he, (Lemma.Link.TableSpec.keyIs_iff key e).mp hp⟩)

/-- The loop of `run_total` over the places found from a place: each goes on the queue unless it
is processed. -/
theorem run_total_inner_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (queue found : alloc.vec.Vec eval.outcome.Place) (processed : eval.table.KeyTable)
    {rs : List eval.outcome.Place} {pL fL : List Place}
    (hrs : List.Forall₂ (PlaceRep nodes heap) rs pL) (ht : TableHolds processed (rs.map placeKey))
    (hf : List.Forall₂ (PlaceRep nodes heap) found.val fL)
    (hcap : queue.val.length + found.val.length ≤ Usize.max)
    {M : Type} {bound : Nat} (writer : QueueWriter M bound)
    (state : M) (live : writer.live state) (fits : queue.val.length + found.val.length ≤ bound) :
    eval.machine.enqueue_pending writer.slot queue processed found.deref state ⦃ z =>
      match z.1 with
      | .Err reason => writer.failed reason
      | .Ok _ => writer.live z.2.2 ∧ let r := z.2.1
                 ∃ (add : List eval.outcome.Place) (aL : List Place), r.val = queue.val ++ add ∧
                   List.Forall₂ (PlaceRep nodes heap) add aL ∧ aL.length ≤ fL.length ∧
                   (∀ π ∈ aL, π ∈ fL) ∧ ∀ π ∈ fL, π ∈ aL ∨ π ∈ pL ⦄ := by
  have hfl : found.val.length = fL.length := List.Forall₂.length_eq hf
  unfold eval.machine.enqueue_pending eval.machine.enqueue_pending_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec eval.outcome.Place × M × Usize) => found.val.length - q.2.2.val)
    (inv := fun q => writer.live q.2.1 ∧ q.2.2.val ≤ found.val.length ∧
      ∃ (add : List eval.outcome.Place) (aL : List Place), q.1.val = queue.val ++ add ∧
        List.Forall₂ (PlaceRep nodes heap) add aL ∧ aL.length ≤ q.2.2.val ∧
        (∀ π ∈ aL, π ∈ fL.take q.2.2.val) ∧ ∀ π ∈ fL.take q.2.2.val, π ∈ aL ∨ π ∈ pL)
  · rintro ⟨a, host, j⟩ ⟨active,hj, add, aL, hea, hadd, hal, hsub, hall⟩
    simp only at active hj hea hadd hal hsub hall ⊢
    unfold eval.machine.enqueue_pending_loop.body
    have haddl : add.length = aL.length := List.Forall₂.length_eq hadd
    by_cases hlt : j < Slice.len found.deref
    · have hj' : j.val < found.val.length := by simpa using hlt
      simp only [not_le.mpr hlt, ite_false]
      obtain ⟨π, hπ⟩ : ∃ π, fL[j.val]? = some π :=
        ⟨fL[j.val]'(by omega), List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨p, hp, hpπ⟩ := scan_forall₂_get? hf j.val π hπ
      rw [HeapSpec.slice_index_ok (v := found.deref) (u := j) (x := p) (by rw [deref_val]; exact hp), bind_ok]
      obtain ⟨o, hoeq, ho⟩ := spec_imp_exists (tableHolds_get ht (placeKey p))
      have hoeq' : eval.table.KeyTable.get processed (p.frame, p.expr, 0#usize) = ok o := hoeq
      simp only [hoeq', bind_ok]
      have hkm := placeKey_mem hn hw hrs hpπ
      have htake : fL.take (j.val + 1) = fL.take j.val ++ [π] := by
        rw [List.take_add_one, hπ]; simp
      cases o with
      | none =>
        have hnot : placeKey p ∉ rs.map placeKey := ho.mp rfl
        simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
        have hal1 : a.val.length < Usize.max := by rw [hea, List.length_append]; omega
        have few : a.val.length < bound := by rw [hea, List.length_append]; omega
        refine spec_bind (writer.push a p active few hal1) ?_
        rintro ⟨result,next,a1⟩ post
        cases result
        case Err reason =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact post
        obtain ⟨alive,ha1⟩ := post
        dsimp only at alive ha1
        simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
        step as ⟨j1, hj1⟩
        refine ⟨alive, by omega, ⟨add ++ [p], aL ++ [π], by rw [ha1, hea, List.append_assoc],
          List.rel_append hadd (List.Forall₂.cons hpπ List.Forall₂.nil), by simp; omega,
          ?_, ?_⟩, by omega⟩
        · intro x hx
          rw [hj1, htake]
          rcases List.mem_append.mp hx with hx | hx
          · exact List.mem_append_left _ (hsub x hx)
          · exact List.mem_append_right _ hx
        · intro x hx
          rw [hj1, htake] at hx
          rcases List.mem_append.mp hx with hx | hx
          · rcases hall x hx with h | h
            · exact Or.inl (List.mem_append_left _ h)
            · exact Or.inr h
          · exact Or.inl (List.mem_append_right _ hx)
      | some i =>
        have hin : π ∈ pL := hkm.mp (by
          by_contra h
          exact absurd (ho.mpr h) (by simp))
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false]
        step as ⟨j1, hj1⟩
        refine ⟨active, by omega, ⟨add, aL, hea, hadd, by omega, ?_, ?_⟩, by omega⟩
        · intro x hx
          rw [hj1, htake]
          exact List.mem_append_left _ (hsub x hx)
        · intro x hx
          rw [hj1, htake] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hall x hx
          · simp only [List.mem_singleton] at hx
            subst hx
            exact Or.inr hin
    · have hj' : found.val.length ≤ j.val := by simpa using hlt
      simp only [le_of_not_gt hlt, ite_true, spec_ok]
      have hjn : j.val = fL.length := by omega
      rw [hjn, List.take_length] at hsub hall
      exact ⟨active,add, aL, hea, hadd, by omega, hsub, hall⟩
  · exact ⟨live,by simp, [], [], by simp, List.Forall₂.nil, by simp, by simp, by simp⟩

end Lemma.Machine
