module
public import Proofs.Encode.IntakeKey

/-! The entries of a request that count: the first of each key. A request has finitely many keys. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- The entry `i` is the first of its key: no earlier entry has the same id. -/
def FirstEntry (ent : List (Usize × Usize)) (i : Nat) : Prop :=
  ∀ j < i, ∀ e e', ent[j]? = some e → ent[i]? = some e' → e.1 ≠ e'.1

/-- The key of the first entry of a key is its entry. -/
theorem firstEntry_req {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {rq : eval.request.Request} {req : Key → Option ReqVal}
    (hr : RequestRep heap rq req) {i : Nat} {e : Usize × Usize}
    (hi : rq.entries.val[i]? = some e) (hf : FirstEntry rq.entries.val i) {k : Key} {x : ReqVal}
    (hk : PathRep heap e.1.val k) (hx : ReqValRep rq.values.val heap e.2.val x) :
    req k = some x := by
  apply (hr.2.1 k x).mpr
  refine ⟨i, e, hi, hk, ?_, hx⟩
  intro j e' hj he' hp
  have hne := hf j hj e' e he' hi
  apply hne
  exact UScalar.eq_of_val_eq (hw.2.2.1 _ _ k hp hk)

/-- Every key that the request gives has a first entry. -/
theorem req_firstEntry {heap : eval.heap.Heap}
    {rq : eval.request.Request} {req : Key → Option ReqVal}
    (hr : RequestRep heap rq req) {k : Key} {x : ReqVal} (h : req k = some x) :
    ∃ (i : Nat) (e : Usize × Usize), rq.entries.val[i]? = some e ∧ FirstEntry rq.entries.val i ∧
      PathRep heap e.1.val k ∧ ReqValRep rq.values.val heap e.2.val x := by
  obtain ⟨i, e, hi, hk, hbefore, hx⟩ := (hr.2.1 k x).mp h
  refine ⟨i, e, hi, ?_, hk, hx⟩
  intro j hj e1 e2 he1 he2 heq
  rw [hi] at he2
  obtain rfl := Option.some.inj he2
  apply hbefore j e1 hj he1
  obtain ⟨k1, x1, hk1, _⟩ := hr.1 e1 (List.mem_of_getElem? he1)
  have : k1 = k := by
    have : PathRep heap e1.1.val k := by rw [heq]; exact hk
    exact given_pathRep_functional hk1 this
  rw [← this]
  exact hk1

open Classical in
/-- The key of the entry `t`. -/
noncomputable def keyAt (heap : eval.heap.Heap) (rq : eval.request.Request) (t : Nat) : Key :=
  match rq.entries.val[t]? with
  | some e => if h : ∃ k, PathRep heap e.1.val k then h.choose else []
  | none => []

theorem keyAt_eq {heap : eval.heap.Heap} {rq : eval.request.Request} {t : Nat}
    {e : Usize × Usize} (he : rq.entries.val[t]? = some e) {k : Key}
    (hk : PathRep heap e.1.val k) : keyAt heap rq t = k := by
  classical
  unfold keyAt
  rw [he]
  have h : ∃ k, PathRep heap e.1.val k := ⟨k, hk⟩
  simp only [h, ↓reduceDIte]
  exact given_pathRep_functional h.choose_spec hk

/-- A request has finitely many keys: each is the key of an entry. -/
theorem req_finite {heap : eval.heap.Heap} {rq : eval.request.Request}
    {req : Key → Option ReqVal} (hr : RequestRep heap rq req) : {k | req k ≠ none}.Finite := by
  classical
  refine Set.Finite.subset
    ((Finset.range rq.entries.val.length).image (keyAt heap rq)).finite_toSet ?_
  intro k hk
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk
  obtain ⟨i, e, hi, hf, hp, hv⟩ := req_firstEntry hr hx
  have hlt : i < rq.entries.val.length := (List.getElem?_eq_some_iff.mp hi).1
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  exact ⟨i, hlt, keyAt_eq hi hp⟩

end Lemma.Link.Encode
