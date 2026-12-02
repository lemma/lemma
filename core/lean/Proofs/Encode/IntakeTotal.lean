module
public import Proofs.Encode.IntakeRows

/-! The entries of a request that count: the first of each key. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-- The entry `i` is the first of its key: no earlier entry has the same id. -/
def FirstEntry (ent : List (Usize × Usize)) (i : Nat) : Prop :=
  ∀ j < i, ∀ e e', ent[j]? = some e → ent[i]? = some e' → e.1 ≠ e'.1

/-- What a request value adds to the size of a request, of the Rust. -/
def rustWeight : eval.request.ReqVal → Nat
  | .Rows n => n.val
  | .List items => items.val.length
  | _ => 0

/-- The key of the first entry of a key is its entry. -/
theorem firstEntry_req {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hw : WfHeap nodes cells) {rq : eval.request.Request} {req : Key → Option ReqVal}
    (hr : RequestRep cells rq req) {i : Nat} {e : Usize × Usize}
    (hi : rq.entries.val[i]? = some e) (hf : FirstEntry rq.entries.val i) {k : Key} {x : ReqVal}
    (hk : PathRep cells e.1.val k) (hx : ReqValRep rq.values.val cells e.2.val x) :
    req k = some x := by
  apply (hr.2 k x).mpr
  refine ⟨i, e, hi, hk, ?_, hx⟩
  intro j e' hj he' hp
  have hne := hf j hj e' e he' hi
  apply hne
  exact UScalar.eq_of_val_eq (hw.2.2.1 _ _ k hp hk)

/-- Every key that the request gives has a first entry. -/
theorem req_firstEntry {cells : List eval.heap.Cell}
    {rq : eval.request.Request} {req : Key → Option ReqVal}
    (hr : RequestRep cells rq req) {k : Key} {x : ReqVal} (h : req k = some x) :
    ∃ (i : Nat) (e : Usize × Usize), rq.entries.val[i]? = some e ∧ FirstEntry rq.entries.val i ∧
      PathRep cells e.1.val k ∧ ReqValRep rq.values.val cells e.2.val x := by
  obtain ⟨i, e, hi, hk, hbefore, hx⟩ := (hr.2 k x).mp h
  refine ⟨i, e, hi, ?_, hk, hx⟩
  intro j hj e1 e2 he1 he2 heq
  rw [hi] at he2
  obtain rfl := Option.some.inj he2
  apply hbefore j e1 hj he1
  obtain ⟨k1, x1, hk1, _⟩ := hr.1 e1 (List.mem_of_getElem? he1)
  have : k1 = k := by
    have : PathRep cells e1.1.val k := by rw [heq]; exact hk
    exact given_pathRep_functional hk1 this
  rw [← this]
  exact hk1

/-- The weight that the entry `t` adds, as the Rust reads it. -/
def entWt (rq : eval.request.Request) (t : Nat) : Nat :=
  match rq.entries.val[t]? with
  | some e => (match rq.values.val[e.2.val]? with
    | some v => rustWeight v
    | none => 0)
  | none => 0

theorem rustWeight_rep {vals : List eval.request.ReqVal} {cells : List eval.heap.Cell} {v : Nat}
    {x : ReqVal} (h : ReqValRep vals cells v x) {rv : eval.request.ReqVal}
    (hv : vals[v]? = some rv) : ReqVal.weight x = rustWeight rv := by
  cases h with
  | @bool i b h => rw [h] at hv; cases hv; simp [ReqVal.weight, rustWeight]
  | @num i r q h _ _ => rw [h] at hv; cases hv; simp [ReqVal.weight, rustWeight]
  | @text i v ps h _ => rw [h] at hv; cases hv; simp [ReqVal.weight, rustWeight]
  | @amount i r v n fs h _ _ _ => rw [h] at hv; cases hv; simp [ReqVal.weight, rustWeight]
  | @ratio i r u n h _ _ => rw [h] at hv; cases hv; simp [ReqVal.weight, rustWeight]
  | @range i a b x y h _ _ => rw [h] at hv; cases hv; simp [ReqVal.weight, rustWeight]
  | @list i v items h hi =>
    rw [h] at hv; cases hv
    have := hi.length_eq
    simp [ReqVal.weight, rustWeight, ids] at this ⊢
    omega
  | @rows i n nl h hn =>
    rw [h] at hv; cases hv
    simp [ReqVal.weight, rustWeight, hn.1]

theorem reqValRep_get {vals : List eval.request.ReqVal} {cells : List eval.heap.Cell} {v : Nat}
    {x : ReqVal} (h : ReqValRep vals cells v x) : ∃ rv, vals[v]? = some rv := by
  cases h <;> rename_i hh <;> exact ⟨_, hh⟩

open Classical in
/-- The key of the entry `t`. -/
noncomputable def keyAt (cells : List eval.heap.Cell) (rq : eval.request.Request) (t : Nat) : Key :=
  match rq.entries.val[t]? with
  | some e => if h : ∃ k, PathRep cells e.1.val k then h.choose else []
  | none => []

theorem keyAt_eq {cells : List eval.heap.Cell} {rq : eval.request.Request} {t : Nat}
    {e : Usize × Usize} (he : rq.entries.val[t]? = some e) {k : Key}
    (hk : PathRep cells e.1.val k) : keyAt cells rq t = k := by
  classical
  unfold keyAt
  rw [he]
  have h : ∃ k, PathRep cells e.1.val k := ⟨k, hk⟩
  simp only [h, ↓reduceDIte]
  exact given_pathRep_functional h.choose_spec hk

open Classical in
theorem clause3_iff {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    (hw : WfHeap nodes cells) {rq : eval.request.Request} {req : Key → Option ReqVal}
    (hr : RequestRep cells rq req) (N : Nat) :
    (∃ ks : Finset Key, (∀ k, req k ≠ none → k ∈ ks) ∧
      (ks.sum fun k => ((req k).map ReqVal.weight).getD 0) ≤ N) ↔
    (∑ t ∈ (Finset.range rq.entries.val.length).filter (FirstEntry rq.entries.val),
      entWt rq t) ≤ N := by
  set T := (Finset.range rq.entries.val.length).filter (FirstEntry rq.entries.val) with hT
  -- the facts about the first entries
  have hfirst : ∀ t ∈ T, ∃ (e : Usize × Usize) (k : Key) (x : ReqVal),
      rq.entries.val[t]? = some e ∧ PathRep cells e.1.val k ∧
      ReqValRep rq.values.val cells e.2.val x ∧ req k = some x ∧ keyAt cells rq t = k ∧
      entWt rq t = ReqVal.weight x := by
    intro t ht
    have hlt : t < rq.entries.val.length := by
      simpa [hT] using (Finset.mem_filter.mp ht).1
    have hF : FirstEntry rq.entries.val t := (Finset.mem_filter.mp ht).2
    have he : rq.entries.val[t]? = some rq.entries.val[t] := List.getElem?_eq_getElem hlt
    obtain ⟨k, x, hk, hx⟩ := hr.1 _ (List.getElem_mem hlt)
    have hq := firstEntry_req hw hr he hF hk hx
    obtain ⟨rv, hrv⟩ := reqValRep_get hx
    refine ⟨_, k, x, he, hk, hx, hq, keyAt_eq he hk, ?_⟩
    unfold entWt
    rw [he]
    simp only [hrv]
    exact (rustWeight_rep hx hrv).symm
  have hinj : Set.InjOn (keyAt cells rq) T := by
    intro t ht t' ht' heq
    obtain ⟨e, k, x, he, hk, _, _, hka, _⟩ := hfirst t ht
    obtain ⟨e', k', x', he', hk', _, _, hka', _⟩ := hfirst t' ht'
    have hkk : k = k' := by rw [← hka, ← hka']; exact heq
    subst hkk
    have hid : e.1 = e'.1 := UScalar.eq_of_val_eq (hw.2.2.1 _ _ k hk hk')
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (Finset.mem_filter.mp ht').2 t hlt e e' he he' hid
    · exact (Finset.mem_filter.mp ht).2 t' hlt e' e he' he hid.symm
  have hsum : ((T.image (keyAt cells rq)).sum fun k => ((req k).map ReqVal.weight).getD 0) =
      ∑ t ∈ T, entWt rq t := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨e, k, x, he, hk, hx, hq, hka, hw'⟩ := hfirst t ht
    rw [hka, hq, hw']
    simp
  have hmem : ∀ k, req k ≠ none → k ∈ T.image (keyAt cells rq) := by
    intro k hk
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk
    obtain ⟨i, e, hi, hf, hp, hv⟩ := req_firstEntry hr hx
    have hlt : i < rq.entries.val.length := (List.getElem?_eq_some_iff.mp hi).1
    refine Finset.mem_image.mpr ⟨i, ?_, keyAt_eq hi hp⟩
    exact Finset.mem_filter.mpr ⟨by simpa using hlt, hf⟩
  constructor
  · rintro ⟨ks, hks, hle⟩
    rw [← hsum]
    refine le_trans (Finset.sum_le_sum_of_subset ?_) hle
    intro k hk
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨e, k', x, he, hk', _, hq, hka, _⟩ := hfirst t ht
    apply hks
    rw [hka, hq]; simp
  · intro h
    exact ⟨T.image (keyAt cells rq), hmem, by rw [hsum]; exact h⟩

end Lemma.Link.Encode
