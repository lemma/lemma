module
public import Proofs.Heap.OperandBudget
public import Specification.Ir.Room
public import Proofs.Determinism

/-! Reading supplied values interns at most `Hsup + Hureq` objects.

`reqObjs c M rd key` follows the Rust `eval/given.rs`:
- the key (`step_given`, `path_push(base, Label(l))`);
- a row count `n` (`rows_list`): the row paths `key ++ [.position (j+1)]`, the row
  instances `.mk rd path []`, `Value.inst` of each, its ready thunk, and the list;
- a boolean, a number, a text (`value_bool`, `value_num`, `Draft::Text`): the value;
- a ratio (`reads_ratio`): its two numbers, the product (`prim_out` of `mul`) and the amount;
- a range (`reads_elem`): the objects of its ends and the range;
- a list (`reads_top`): the objects of its items, the ready thunk of each value and the list;
- an amount (`reads_amount`, `amount_sizes`): each factor's path prefixes, root instance,
  application and row frames, the instance value at the path and its size frame, then
  the amount itself (`supplied_out`);
- violations from amounts, ranges and lists: the sources of the outcome that
  `ReadsSup` gives the node (`readOut`, `srcsOf`).

The instance at a path that an amount names is the one the world makes there (`instPath`): the
root, then the instance an application makes in the frame of its owner (`Step.apply`,
`appInstW`), or the row `.mk dd path []` that the request makes (`ReadsSup.rowsInst`, `rowsRow`).
The other violations a reading raises (`raise` of `shape`, and of `withinExactLimit` of `mul` and
`pow`: a subject, a source and a violation each, all about the frame of the `given`) are not in
`reqObjs`: they are the `16` of the step. The size values of the units are those of the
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
    suppliedVal c names n exps dim vs = some v := by
  unfold suppliedVal
  unfold suppliedOut at h ⊢
  cases hq : vs.mapM numOf with
  | none =>
    simp only [hq] at h ⊢
    split at h
    · rename_i len
      rw [ite_eq_left len]
      unfold symbolicAmount at h ⊢
      split at h
      · rename_i hlen
        obtain ⟨xs,hs,eq⟩ := Option.map_eq_some_iff.mp h
        rw [ite_eq_left hlen,hs,Option.map_some]
        split at eq
        · rename_i z hz
          cases eq
          rfl
        · simp [Ctx.raise] at eq
      · contradiction
    · contradiction
  | some qs =>
    simp only [hq] at h ⊢
    split at h
    · rename_i len
      rw [ite_eq_left len]
      split at h
      · rename_i p hp
        cases h
        rfl
      · simp [Ctx.raise] at h
    · contradiction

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
Rust interns (`strict` then `combined`, outcomes.rs). -/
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
  rcases hk with ⟨n, fs, rfl⟩ | ⟨x, y, rfl⟩ | ⟨items, rfl⟩
  · rw [supObjs,h]
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨.violation S hS,by simp,?_⟩
    exact srcsOf_sub_outObjs c a.frame _ _ (by simp [srcsOf])
  · simp [supObjs,h,srcsOf]
  · simp [supObjs,h,srcsOf]

/-- **The objects of the request**: of each of the keys `ks`, read where `atOf` says. `Sreq` need
not be distinct. -/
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
    have h2 : ((readOut c M a.frame a.label a.ty T (.amount n fs)).toList.flatMap
        (outObjs c a.frame)).length ≤ 7 := by
      cases readOut c M a.frame a.label a.ty T (.amount n fs) with
      | none => simp
      | some o => simpa using outObjs_length c a.frame o
    simp only [supObjs, ReqVal.cost, List.length_append]
    omega
  | .ratio n u => by
    have := ratioObjs_length c n u
    simp only [supObjs, ReqVal.cost]
    omega
  | .range x y => by
    have ha := supObjs_length c M a (endTy T) key x
    have hb := supObjs_length c M a (endTy T) key y
    have h2 := optionalOperand_length (supVal c M (.range x y))
    have h3 := srcsOf_length (readOut c M a.frame a.label a.ty T (.range x y))
    simp only [supObjs, ReqVal.cost, List.length_append]
    omega
  | .list items => by
    have h1 := supObjsL_length c M a (itemTy T) key items
    have h2 := optionalOperand_length (supVal c M (.list items))
    have h3 := srcsOf_length (readOut c M a.frame a.label a.ty T (.list items))
    simp only [supObjs, ReqVal.cost, List.length_append]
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

/-- The same request covers all read orders and memo states. -/
theorem sreq_le_Hsup (c : Ctx) {cells : Nat} (budget : c.RequestCostWithin cells)
    (hMg : 0 < Mg c.prog) :
    ∃ ks : List Key, (∀ k, c.req k ≠ none → k ∈ ks) ∧
      ∀ (M : Memo) (atOf : Key → ReadAt), (Sreq c M atOf ks).length ≤ Hsup c.prog cells := by
  obtain ⟨ks, hks, hsum⟩ := budget
  refine ⟨ks, hks, fun M atOf => ?_⟩
  rw [Hsup, ite_eq_left hMg]
  exact (sreq_length c M atOf ks).trans hsum

/-- **`Sreq.length ≤ Hsup + Hureq`**, the form the universe counts (`obj_card_le_sreq`). -/
theorem sreq_le (c : Ctx) (hR : c.RequestRepresentable) (hMg : 0 < Mg c.prog)
    (A : Annotations) (N : Nat) :
    ∃ ks : List Key, (∀ k, c.req k ≠ none → k ∈ ks) ∧
      ∀ (M : Memo) (atOf : Key → ReadAt),
        (Sreq c M atOf ks).length ≤ Hsup c.prog + Hureq c.prog A N := by
  obtain ⟨ks, hks, hle⟩ := sreq_le_Hsup c hR.2.2.2.2.2.1 hMg
  exact ⟨ks, hks, fun M atOf => (hle M atOf).trans (Nat.le_add_right _ _)⟩

end Lemma.Link.RoomCount
