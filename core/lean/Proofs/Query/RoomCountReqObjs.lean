module
public import Proofs.Query.RoomLedger
public import Proofs.QueryOutcomeChainMade
public import Proofs.Determinism

/-! Layer 9 of the room (route B), lc-run-17 job 3: **the objects the reading of a supplied value
may intern (`reqObjs`), and their count `Sreq.length ≤ Hsup + Hureq`** (sl-run-6, "What RD's ledger
must add").

`reqObjs c M rd key` follows the Rust `eval/given.rs` (the list of sl-run-6):
- the key (`step_given`, `path_push(base, Label(l))`);
- a row count `n` (`rows_list`, :379-391): the row paths `key ++ [.position (j+1)]`, the row
  instances `.mk rd path []`, `Value.inst` of each, its ready thunk, and the list;
- a boolean, a number, a text (`value_bool`, `value_num` :244, `Draft::Text` :246): the value;
- a ratio (`reads_ratio`): its two numbers, the product (`prim_out` of `mul`) and the amount;
- a range (`reads_elem`): the objects of its ends and the range;
- a list (`reads_top`): the objects of its items, the ready thunk of each value (:364) and the list
  (:367);
- an amount (`reads_amount`, `amount_sizes`): per factor the prefixes of its path (`classify` :428,
  :447; `instance_at` :543-544), the root instance (:488), the frame of each application (:463
  `make_frame`) and of each row (:511 `member_place`) on it, the `Value.inst` of the instance at
  the path (`path_read`) and its size frame (`size_places`); and the amount (`supplied_out`).

- the violation of each amount, range and list whose outcome is one (`strict` then `combined`,
  outcomes.rs:70-75 and :118-135; or the `raise` of `supplied_out`): `.srcs` of the outcome that
  `ReadsSup` gives the node (`readOut`, `srcsOf`; lc-run-20 after sl-run-10).

The instance at a path that an amount names is the one the world makes there (`instPath`): the
root, then the instance an application makes in the frame of its owner (`Step.apply`,
`appInstW`), or the row `.mk dd path []` that the request makes (`ReadsSup.rowsInst`, `rowsRow`).
The other violations a reading raises (`raise` of `shape`, and of `withinExactLimit` of `mul` and
`pow`: a subject, a source and a violation each, all about the frame of the `given`) are not in
`reqObjs`: they are the `16` of the step (sl-run-6). The size values of the units are those of the
memo `M`; where the value is read (`ReadAt`): the definition of the rows of the member `rd` (from
the type of the member), the frame of the `given`, the label and the type of the member. The count
holds for every `M` and `ReadAt`.

The count: the objects of a value are at most its cost (`supObjs_length`, `ReqVal.cost`: the
violation of a node takes one of the `16` an amount, a range and a list cost besides their parts),
so `Sreq`, the objects of the keys of the request, are at most the cells of the request together,
`2^40 = reqCap = Hsup` (`Ctx.RequestRepresentable`), when the program has a `given` (`0 < Mg`):
`sreq_le_Hsup`. `Hureq` is not needed (`sreq_le`). -/

@[expose] public section

namespace Lemma.Link.RoomCount

open Classical
open Lemma.Ir Lemma.Ir.Room Lemma.Ir.OutcomeChain Lemma.Link.RoomLedger

theorem factorObjs_length (c : Ctx) (q : Key) : (factorObjs c q).length ≤ 2 * q.length + 4 := by
  unfold factorObjs
  have h1 := List.length_filterMap_le (fun j => segObj c (q.take j) q[j]?) (List.range q.length)
  simp only [List.length_append, List.length_map, List.length_inits, List.length_singleton,
    List.length_range] at h1 ⊢
  split <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem suppliedOut_val {c : Ctx} {Φ : Frame} {names : List (Nat × Nat)} {n : ℚ} {exps : List Int}
    {dim : Dimension} {vs : List Value} {v : Value}
    (h : suppliedOut c Φ names n exps dim vs = some (.val v)) :
    suppliedVal names n exps dim vs = some v := by
  unfold suppliedOut at h
  unfold suppliedVal
  cases hq : vs.mapM numOf with
  | none => simp [hq] at h
  | some qs =>
    simp only [hq, Option.bind_some] at h ⊢
    split at h
    · rename_i hc
      split
      · split at h
        · rename_i p hp
          rw [hp]
          simp only [Option.some.injEq, Outcome.val.injEq] at h
          exact congrArg some h
        · simp [Ctx.raise] at h
      · contradiction
    · simp at h

theorem ratioObjs_length (c : Ctx) (n : ℚ) (u : RatioUnit) : (ratioObjs c n u).length ≤ 4 := by
  unfold ratioObjs
  split <;> simp

theorem rowsObjs_length (rd : Nat) (key : Key) (n : Nat) : (rowsObjs rd key n).length = 4 * n + 1 := by
  unfold rowsObjs
  simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_nil,
    List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

/-- The outcome `readOut` gives is the one of every reading. -/
theorem readOut_eq {c : Ctx} {M : Memo} {Φ : Frame} {l : Nat} {Tm T : Ty} {rv : ReqVal}
    {rs : List Place} {o : Outcome} (h : ReadsSup c M Φ Φ.instance l Tm T rv rs o) :
    readOut c M Φ l Tm T rv = some o := by
  have hA : M.Agree M := fun π a b ha hb => Option.some.inj (ha.symm.trans hb)
  unfold readOut
  split
  · rename_i hex
    exact congrArg some (ReadsSup.det hA hex.choose_spec.choose_spec h).2
  · rename_i hn
    exact (hn ⟨rs, o, h⟩).elim

theorem srcsOf_length (o : Option Outcome) : (srcsOf o).length ≤ 1 := by
  unfold srcsOf
  split <;> simp

/-- A strict node with an operand that is no value is the violation of its operands, the one the
Rust interns (`strict` then `combined`, outcomes.rs:118-135). -/
theorem strict_combined {os : List Outcome} {f : List Value → Option Outcome} {o : Outcome}
    (h : strict os f = some o) (hn : os.all Outcome.IsVal = false) :
    Outcome.combined os = some o := by
  unfold strict at h
  rw [hn] at h
  simpa using h

/-- **The violation of a strict node is among the objects of its reading.** -/
theorem srcs_mem_supObjs {c : Ctx} {M : Memo} {a : ReadAt} {T : Ty} {key : Key} {rv : ReqVal}
    {S : List Source} {hS : S ≠ []}
    (hk : (∃ n fs, rv = .amount n fs) ∨ (∃ x y, rv = .range x y) ∨ ∃ items, rv = .list items)
    (h : readOut c M a.frame a.label a.ty T rv = some (.violation S hS)) :
    SObj.srcs S ∈ supObjs c M a T key rv := by
  rcases hk with ⟨n, fs, rfl⟩ | ⟨x, y, rfl⟩ | ⟨items, rfl⟩ <;>
    simp [supObjs, h, srcsOf]

/-- **The objects of the request**: of each of the keys `ks`, read where `atOf` says. `Sreq` need
not be distinct (sl-run-6). -/
noncomputable def Sreq (c : Ctx) (M : Memo) (atOf : Key → ReadAt) (ks : List Key) : List SObj :=
  ks.flatMap fun k => reqObjs c M (atOf k) k

/-! ## The count -/

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem amount_objs_le (c : Ctx) (fs : List (Key × Nat × Nat × Int)) :
    (fs.flatMap fun f => factorObjs c f.1).length ≤ (fs.map fun f => 8 * (f.1.length + 3)).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have := factorObjs_length c f.1
    omega

mutual

/-- **The objects of a value are fewer than its cost.** -/
theorem supObjs_length (c : Ctx) (M : Memo) (a : ReadAt) (T : Ty) (key : Key) :
    ∀ rv : ReqVal, (supObjs c M a T key rv).length + 1 ≤ rv.cost
  | .bool b => by simp [supObjs, ReqVal.cost]
  | .num q => by simp [supObjs, ReqVal.cost]
  | .text s => by simp [supObjs, ReqVal.cost]
  | .amount n fs => by
    have h1 := amount_objs_le c fs
    have h2 := toList_length_le (amountVal c M n fs)
    have h3 := srcsOf_length (readOut c M a.frame a.label a.ty T (.amount n fs))
    simp only [supObjs, ReqVal.cost, List.length_append, List.length_map]
    omega
  | .ratio n u => by
    have := ratioObjs_length c n u
    simp only [supObjs, ReqVal.cost]
    omega
  | .range x y => by
    have ha := supObjs_length c M a (endTy T) key x
    have hb := supObjs_length c M a (endTy T) key y
    have h2 := toList_length_le (supVal c M (.range x y))
    have h3 := srcsOf_length (readOut c M a.frame a.label a.ty T (.range x y))
    simp only [supObjs, ReqVal.cost, List.length_append, List.length_map]
    omega
  | .list items => by
    have h1 := supObjsL_length c M a (itemTy T) key items
    have h2 := toList_length_le (supVal c M (.list items))
    have h3 := srcsOf_length (readOut c M a.frame a.label a.ty T (.list items))
    simp only [supObjs, ReqVal.cost, List.length_append, List.length_map]
    omega
  | .rows n => by
    simp only [supObjs, ReqVal.cost]
    split <;> simp only [rowsObjs_length, List.length_nil] <;> omega

theorem supObjsL_length (c : Ctx) (M : Memo) (a : ReadAt) (T : Ty) (key : Key) :
    ∀ items : List ReqVal, (supObjsL c M a T key items).length ≤ ReqVal.costs items
  | [] => by simp [supObjsL, ReqVal.costs]
  | x :: xs => by
    have h1 := supObjs_length c M a T key x
    have h2 := toList_length_le (supVal c M x)
    have h3 := supObjsL_length c M a T key xs
    simp only [supObjsL, ReqVal.costs, List.length_append, List.length_map]
    omega

end

/-- **The objects of reading the value at a key are at most its cost.** -/
theorem reqObjs_length (c : Ctx) (M : Memo) (a : ReadAt) (key : Key) :
    (reqObjs c M a key).length ≤ ((c.req key).map ReqVal.cost).getD 0 := by
  unfold reqObjs
  cases h : c.req key with
  | none => simp
  | some rv =>
    have := supObjs_length c M a a.ty key rv
    simp only [List.length_cons, Option.map_some, Option.getD_some]
    omega

/-- **The objects of the request are at most its cells together.** -/
theorem sreq_length (c : Ctx) (M : Memo) (atOf : Key → ReadAt) (ks : List Key) :
    (Sreq c M atOf ks).length ≤ (ks.map fun k => ((c.req k).map ReqVal.cost).getD 0).sum := by
  induction ks with
  | nil => simp [Sreq]
  | cons k ks ih =>
    have := reqObjs_length c M (atOf k) k
    simp only [Sreq, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- **`Sreq.length ≤ Hsup`** (sl-run-6, sl-run-10): a request of the plan has a list of its keys
whose cells together are at most `2^40 = reqCap` (`Ctx.RequestRepresentable`); its objects, the
violations of its strict nodes included, are at most `Hsup` when the program has a `given` (a
supplied value is read only at a `given`). -/
theorem sreq_le_Hsup (c : Ctx) (hR : c.RequestRepresentable) (hMg : 0 < Mg c.prog) :
    ∃ ks : List Key, (∀ k, c.req k ≠ none → k ∈ ks) ∧
      ∀ (M : Memo) (atOf : Key → ReadAt), (Sreq c M atOf ks).length ≤ Hsup c.prog := by
  obtain ⟨-, -, -, -, -, ⟨ks, hks, hsum⟩, -⟩ := hR
  refine ⟨ks, hks, fun M atOf => ?_⟩
  have h := sreq_length c M atOf ks
  have hs : Hsup c.prog = 2 ^ 40 := by simp [Hsup, hMg, reqCap]
  omega

/-- **`Sreq.length ≤ Hsup + Hureq`**, the form the universe counts (`obj_card_le_sreq`). -/
theorem sreq_le (c : Ctx) (hR : c.RequestRepresentable) (hMg : 0 < Mg c.prog)
    (A : Annotations) (N : Nat) :
    ∃ ks : List Key, (∀ k, c.req k ≠ none → k ∈ ks) ∧
      ∀ (M : Memo) (atOf : Key → ReadAt),
        (Sreq c M atOf ks).length ≤ Hsup c.prog + Hureq c.prog A N := by
  obtain ⟨ks, hks, hle⟩ := sreq_le_Hsup c hR hMg
  exact ⟨ks, hks, fun M atOf => (hle M atOf).trans (Nat.le_add_right _ _)⟩

end Lemma.Link.RoomCount
