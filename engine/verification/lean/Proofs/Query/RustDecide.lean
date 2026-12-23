module
public import Proofs.Query.RustRep
public import Proofs.Steps.KeyedOrders
public import Proofs.QueryAbsStepKeys
public import Proofs.Common
public import Proofs.Steps.GivenPathReadAtBase

/-! The decisions of `engine/src/core/eval/query/decide.rs`: every
public function returns `ok` and is the Lean function of the same name in
`Specification/Ir/QueryAbs.lean`, exactly, on Rust reps that stand for the Lean reps (`RepRep`) and
heap ids of values (`ValueRep`). `may_not`, `may_bool`, `may_violation` are `ARep.mayNot`,
`ARep.mayBool`, `ARep.mayViolation`. The two backward scans carry a read count.
The empty suffix completes. Every other suffix completes exactly when the
count is positive. `find_reads` and `found_at` require one flag per condition. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryDecide

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-! ## Lists by index -/

theorem drop_cons_at {α : Type} {l : List α} {n : Nat} {a : α} (h : l[n]? = some a) :
    l.drop n = a :: l.drop (n + 1) := by
  have hn : n < l.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.drop_eq_getElem_cons hn]
  simp [List.getElem?_eq_getElem hn] at h
  rw [h]

/-! ## One rep -/

/-- `may_bool` is `ARep.mayBool`. -/
theorem may_bool_spec {r : eval.query.table.Rep} {a : ARep} (h : RepRep nodes heap r a)
    (b : Bool) : eval.query.decide.may_bool heap b r ⦃ x => x = a.mayBool b ⦄ := by
  cases r <;> cases a <;> simp only [RepRep] at h
  · simp [eval.query.decide.may_bool, ARep.mayBool]
  · rename_i v x
    unfold eval.query.decide.may_bool
    dsimp only
    cases h with
    | bool hc =>
      rename_i y
      rw [kd_index_cell _ _ hc]
      cases y <;> cases b <;> simp [ARep.mayBool]
    | num hc _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | amt hc _ _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | text hc _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | range hc _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | list hc _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | inst hc _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
    | keyed hc _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayBool]
  · simp [eval.query.decide.may_bool, ARep.mayBool]

/-- `may_not` is `ARep.mayNot`. -/
theorem may_not_spec {r : eval.query.table.Rep} {a : ARep} (h : RepRep nodes heap r a)
    (b : Bool) : eval.query.decide.may_not heap b r ⦃ x => x = a.mayNot b ⦄ := by
  cases r <;> cases a <;> simp only [RepRep] at h
  · simp [eval.query.decide.may_not, ARep.mayNot]
  · rename_i v x
    unfold eval.query.decide.may_not
    dsimp only
    cases h with
    | bool hc =>
      rename_i y
      rw [kd_index_cell _ _ hc]
      cases y <;> cases b <;> simp [ARep.mayNot, eval.query.decide.b_is]
    | num hc _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | amt hc _ _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | text hc _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | range hc _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | list hc _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | inst hc _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
    | keyed hc _ _ _ => rw [kd_index_cell _ _ hc]; simp [ARep.mayNot]
  · rename_i f p g q
    obtain ⟨rfl, hp⟩ := h
    unfold eval.query.decide.may_not
    cases f
    · obtain ⟨e, he, hev⟩ := spec_imp_exists (QueryTable.parts_is_empty_spec hp)
      simp only [Bool.false_eq_true, ↓reduceIte, he, bind_ok, spec_ok, ARep.mayNot,
        Bool.false_or, hev]
      cases q.isEmpty <;> simp
    · simp [ARep.mayNot]

/-- `may_violation` is `ARep.mayViolation`. -/
theorem may_violation_spec {r : eval.query.table.Rep} {a : ARep} (h : RepRep nodes heap r a) :
    eval.query.decide.may_violation r ⦃ x => x = a.mayViolation ⦄ := by
  cases r <;> cases a <;> simp only [RepRep] at h
  · simp [eval.query.decide.may_violation, ARep.mayViolation]
  · simp [eval.query.decide.may_violation, ARep.mayViolation]
  · obtain ⟨rfl, -⟩ := h
    simp [eval.query.decide.may_violation, ARep.mayViolation]

/-! ## Junctions -/

/-- Prepending a condition adds at most one read. A nonempty suffix
completes precisely when the number of readable conditions is positive. -/
theorem prepend_read_spec (finish proceed last : Bool) (reads : Usize)
    (room : reads.val < Usize.max) :
    eval.query.decide.prepend_read finish proceed last reads ⦃ r =>
      let complete := finish || (proceed && (last || decide (reads > 0#usize)))
      r.val ≤ reads.val + 1 ∧ decide (r > 0#usize) = complete ∧
        r.val = if complete then 1 + (if proceed then reads.val else 0) else 0 ⦄ := by
  obtain ⟨v,hv,eq⟩ := usize_add_ok (x := 1#usize) (y := reads) (by simp; omega)
  cases finish <;> cases proceed <;> cases last <;> by_cases small : reads > 0#usize <;>
    simp [eval.query.decide.prepend_read,small,hv,eq,spec_ok] <;> scalar_tac

/-- **`junction_reads`** is `junctionReads`: how many conditions of `any` (absorbing `true`) or
`all` (absorbing `false`) may be read. -/
theorem junction_reads_spec (absorbing : Bool) (reps : Slice eval.query.table.Rep)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar)
    : eval.query.decide.junction_reads heap absorbing reps ⦃ r =>
      r.val = junctionReads absorbing ar ⦄ := by
  have hlen := hr.length_eq
  have hroom : ar.length ≤ Usize.max := by
    rw [← hlen,← show (Slice.len reps).val = reps.val.length from Slice.len_val reps]
    scalar_tac
  unfold eval.query.decide.junction_reads
  unfold eval.query.decide.junction_reads_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize => q.2.val)
    (inv := fun q => q.2.val ≤ ar.length ∧ q.1.val ≤ ar.length - q.2.val ∧
      q.1.val = junctionReads absorbing (ar.drop q.2.val) ∧
      (decide (q.2 = Slice.len reps) || decide (q.1 > 0#usize)) =
        junctionCompletes absorbing (ar.drop q.2.val))
  · rintro ⟨reads,i⟩ ⟨hi,small,count,complete⟩
    dsimp only at hi small count complete ⊢
    unfold eval.query.decide.junction_reads_loop.body
    by_cases h0 : i > 0#usize
    · simp only [h0, ↓reduceIte]
      have h0' : 0 < i.val := by scalar_tac
      obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi1, bind_ok]
      have hi1' : i1.val = i.val - 1 := by simpa using hi1v
      have hlt : i1.val < reps.val.length := by omega
      obtain ⟨a, ha, hra⟩ := Lemma.Ir.forall₂_getElem? hr (List.getElem?_eq_getElem hlt)
      rw [slice_index_ok (List.getElem?_eq_getElem hlt), bind_ok]
      have hd : ar.drop i1.val = a :: ar.drop (i1.val + 1) := drop_cons_at ha
      obtain ⟨bt,hbt,rfl⟩ := spec_imp_exists (may_bool_spec hra absorbing)
      obtain ⟨bf,hbf,rfl⟩ := spec_imp_exists (may_not_spec hra absorbing)
      rw [hbt,bind_ok,hbf,bind_ok]
      have prior : i1.val + 1 = i.val := by omega
      have ne : i1 ≠ Slice.len reps := by
        intro eq
        have h := congrArg UScalar.val eq
        rw [Slice.len_val] at h
        change i1.val = reps.val.length at h
        omega
      refine spec_bind (prepend_read_spec _ _ _ reads (by omega)) ?_
      rintro n ⟨le,yes,val⟩
      simp only [spec_ok]
      rw [complete] at yes val
      rw [count] at val
      refine ⟨⟨by omega,by omega,?_,?_⟩,by omega⟩
      · simpa only [hd,prior,junctionReads,junctionCompletes] using! val
      · simpa only [hd,prior,junctionCompletes,ne,decide_false,Bool.false_or] using yes
    · have zero : i.val = 0 := by scalar_tac
      simpa only [h0,↓reduceIte,spec_ok,zero,List.drop_zero] using count
  · simp [hlen,junctionReads,junctionCompletes]

/-! ## `find` -/

/-- `check_forced` returns when the conditions and the elements are as many. -/
theorem check_forced_ok (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    (h : reps.val.length = forced.val.length) :
    eval.query.decide.check_forced reps forced = ok () := by
  have e : Slice.len reps = Slice.len forced := usize_ext (by simp [h])
  simp [eval.query.decide.check_forced, e, massert]

/-- **`find_reads`** is `findReads`: how many conditions of `find` may be read, when there is one
condition per element. -/
theorem find_reads_spec (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar)
    (hf : forced.val.length = ar.length) :
    eval.query.decide.find_reads heap reps forced ⦃ r => r.val = findReads ar forced.val ⦄ := by
  have hlen := hr.length_eq
  have hroom : ar.length ≤ Usize.max := by
    rw [← hlen,← show (Slice.len reps).val = reps.val.length from Slice.len_val reps]
    scalar_tac
  unfold eval.query.decide.find_reads
  rw [check_forced_ok reps forced (by omega), bind_ok]
  unfold eval.query.decide.find_reads_loop
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize => q.2.val)
    (inv := fun q => q.2.val ≤ ar.length ∧ q.1.val ≤ ar.length - q.2.val ∧
      q.1.val = findReads (ar.drop q.2.val) (forced.val.drop q.2.val) ∧
      (decide (q.2 = Slice.len reps) || decide (q.1 > 0#usize)) =
        findCompletes (ar.drop q.2.val) (forced.val.drop q.2.val))
  · rintro ⟨reads,i⟩ ⟨hi,small,count,complete⟩
    dsimp only at hi small count complete ⊢
    unfold eval.query.decide.find_reads_loop.body
    by_cases h0 : i > 0#usize
    · simp only [h0, ↓reduceIte]
      have h0' : 0 < i.val := by scalar_tac
      obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (x := i) (y := 1#usize) (by simp; omega)
      rw [hi1, bind_ok]
      have hi1' : i1.val = i.val - 1 := by simpa using hi1v
      have hlt : i1.val < reps.val.length := by omega
      obtain ⟨a, ha, hra⟩ := Lemma.Ir.forall₂_getElem? hr (List.getElem?_eq_getElem hlt)
      rw [slice_index_ok (List.getElem?_eq_getElem hlt), bind_ok]
      have hflt : i1.val < forced.val.length := by omega
      have hd : ar.drop i1.val = a :: ar.drop (i1.val + 1) := drop_cons_at ha
      have hfd : forced.val.drop i1.val = forced.val[i1.val] :: forced.val.drop (i1.val + 1) :=
        drop_cons_at (List.getElem?_eq_getElem hflt)
      obtain ⟨bt,hbt,rfl⟩ := spec_imp_exists (may_bool_spec hra true)
      obtain ⟨bf,hbf,rfl⟩ := spec_imp_exists (may_bool_spec hra false)
      obtain ⟨bv,hbv,rfl⟩ := spec_imp_exists (may_violation_spec hra)
      rw [hbt,bind_ok]
      have finish :
          (if a.mayBool true then (do
            let b ← Slice.index_usize forced i1
            if b then ok true else eval.query.decide.may_violation reps.val[i1.val])
          else eval.query.decide.may_violation reps.val[i1.val]) =
          ok ((a.mayBool true && forced.val[i1.val]) || a.mayViolation) := by
        cases h : a.mayBool true <;>
          simp [slice_index_ok (List.getElem?_eq_getElem hflt),hbv]
        cases forced.val[i1.val] <;> simp
      rw [finish,bind_ok,hbf,bind_ok]
      have prior : i1.val + 1 = i.val := by omega
      have ne : i1 ≠ Slice.len reps := by
        intro eq
        have h := congrArg UScalar.val eq
        rw [Slice.len_val] at h
        change i1.val = reps.val.length at h
        omega
      refine spec_bind (prepend_read_spec _ _ _ reads (by omega)) ?_
      rintro n ⟨le,yes,val⟩
      simp only [spec_ok]
      rw [complete] at yes val
      rw [count] at val
      refine ⟨⟨by omega,by omega,?_,?_⟩,by omega⟩
      · simpa only [hd,hfd,prior,findReads,findCompletes] using! val
      · simpa only [hd,hfd,prior,findCompletes,ne,decide_false,Bool.false_or] using yes
    · have zero : i.val = 0 := by scalar_tac
      simpa only [h0,↓reduceIte,spec_ok,zero,List.drop_zero] using count
  · simp [hlen,findReads,findCompletes]

/-- If a completed search can read position k, every earlier condition
can be false. No assumption about the contents of the current row is needed. -/
theorem earlier_false : ∀ (rs : List ARep) (fs : List Bool) (k : Nat),
    k < findReads rs fs → (rs.take k).all (ARep.mayBool false) = true
  | [], _, _, h => by simp [findReads] at h
  | _ :: _, [], _, h => by simp [findReads] at h
  | _ :: _, _ :: _, 0, _ => by simp
  | r :: rs, f :: fs, k + 1, h => by
    simp only [findReads] at h
    split at h
    · split at h
      · rename_i pass
        simp [pass,earlier_false rs fs k (by omega)]
      · omega
    · omega

/-- A position outside the readable prefix cannot match. Inside the
prefix the current condition and force flag suffice. -/
theorem found_at_spec (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar)
    (hf : forced.val.length = ar.length) (reads k : Usize)
    (count : reads.val = findReads ar forced.val) :
    eval.query.decide.found_at heap reps forced reads k ⦃ r => r = foundAt ar forced.val k.val ⦄ := by
  have hlen := hr.length_eq
  unfold eval.query.decide.found_at
  rw [check_forced_ok reps forced (by omega), bind_ok]
  by_cases hk : k < reads
  · have below : k.val < findReads ar forced.val := count ▸ (show k.val < reads.val from hk)
    have small := AbsStep.findReads_le ar forced.val
    have hl : k.val < reps.val.length := by omega
    obtain ⟨a,ha,hra⟩ := Lemma.Ir.forall₂_getElem? hr (List.getElem?_eq_getElem hl)
    simp only [hk,↓reduceIte,slice_index_ok (List.getElem?_eq_getElem hl),bind_ok]
    have hfk : forced.val[k.val]? = some (forced.val[k.val]'(by omega)) :=
      List.getElem?_eq_getElem _
    rw [foundAt,earlier_false ar forced.val _ below,ha,hfk]
    refine spec_bind (may_bool_spec hra true) ?_
    rintro b rfl
    cases hm : a.mayBool true
    · simp [hm]
    · simp only [↓reduceIte]
      rw [slice_index_ok hfk,spec_ok]
      simp [hm]
  · simp only [hk,↓reduceIte,spec_ok]
    symm
    apply Bool.eq_false_iff.mpr
    intro yes
    exact hk (show k.val < reads.val by rw [count]; exact Decide.foundAt_lt ar forced.val _ hf.symm yes)

/-- Whole search on arbitrary aligned inputs. The caller computes the
prefix once and reuses it at every position, including the end. -/
theorem find_position_spec (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    {ar : List ARep} (hr : List.Forall₂ (RepRep nodes heap) reps.val ar)
    (hf : forced.val.length = ar.length) (k : Usize) :
    (do
      let n ← eval.query.decide.find_reads heap reps forced
      eval.query.decide.found_at heap reps forced n k) ⦃ r => r = foundAt ar forced.val k.val ⦄ := by
  refine spec_bind (find_reads_spec reps forced hr hf) ?_
  exact fun n count => found_at_spec reps forced hr hf n k count

/-! ### Over the conditions that `find` looks at

The Rust of `find` (`astep/lists.rs`) passes the conditions while every earlier one may be `false`
(`findPrefix`) and, for the elements, whether each condition may be `true` and its element may be
forced (`findForced`). Over them `find_reads` and `found_at` are `findReads` and `foundAt` of all
the conditions (`findReads_prefix`, `foundAt_prefix`). -/

/-- The elements of `findForced` are as many as the shorter list. -/
theorem findForced_length_min : ∀ (rs : List ARep) (fs : List Bool),
    (findForced rs fs).length = min rs.length fs.length
  | [], _ => by simp [findForced]
  | _ :: _, [] => by simp [findForced]
  | r :: rs, f :: fs => by
    simp [findForced, findForced_length_min rs fs, Nat.succ_min_succ]

theorem find_reads_prefix_spec (reps : Slice eval.query.table.Rep) (forced : Slice Bool)
    {rs : List ARep} {fs : List Bool} (hl : rs.length = fs.length)
    (hr : List.Forall₂ (RepRep nodes heap) reps.val (findPrefix rs))
    (hf : forced.val = findForced (findPrefix rs) fs) :
    eval.query.decide.find_reads heap reps forced ⦃ r => r.val = findReads rs fs ⦄ := by
  have hpl := AbsStep.findPrefix_length_le rs
  have hfl : forced.val.length = (findPrefix rs).length := by
    rw [hf, findForced_length_min]; omega
  have h := find_reads_spec reps forced hr hfl
  rw [hf, AbsStep.findReads_prefix rs fs hl] at h
  exact h

/-! ## Keys of `lookup` -/

/-- A part that is no range. -/
def isPoint : Value → Bool
  | .range _ _ => false
  | _ => true

/-- One step of the greatest lower end of the range parts. -/
def candStep (acc : Option Sc) (v : Value) : Option Sc :=
  match v with
  | .range lo _ =>
    match acc, scOf lo with
    | none, some l => some l
    | some a, some l => if a.cmp l == some .lt then some l else some a
    | a, none => a
  | _ => acc

theorem freeCandidate_eq (parts : List Value) : freeCandidate parts =
    match parts.find? isPoint with
    | some v => scOf v
    | none => parts.foldl candStep none := by
  rfl

/-- `is_range` says whether the value is a range. -/
theorem is_range_spec (i : Usize) {v : Value} (hv : ValueRep nodes heap i.val v) :
    eval.query.decide.is_range heap i ⦃ b => b = !isPoint v ⦄ := by
  unfold eval.query.decide.is_range
  cases hv with
  | bool hc => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | num hc _ _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | amt hc _ _ _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | text hc _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | range hc _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | list hc _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | inst hc _ => rw [kd_index_cell _ _ hc]; simp [isPoint]
  | keyed hc _ _ _ => rw [kd_index_cell _ _ hc]; simp [isPoint]

/-- The heap ids of the parts stand for the Lean parts. -/
abbrev PartsRepL (nodes : List ir.program.Node) (heap : eval.heap.Heap) (parts : List Usize)
    (vs : List Value) : Prop :=
  List.Forall₂ (fun (i : Usize) v => ValueRep nodes heap i.val v) parts vs

/-- The Lean parts at the positions of a key that read the place `g`, as `lookupRow` takes them. -/
def selVals (g : Nat) (l : List (Nat × Value)) : List Value :=
  l.filterMap fun kp => if kp.1 == g then some kp.2 else none

theorem lookupRow_iff (places : List ARep) (keys : List Nat) (vs : List Value) :
    lookupRow places keys vs = true ↔ keys.length = vs.length ∧
      ∀ g a, places[g]? = some a → placeMatches a (selVals g (keys.zip vs)) = true := by
  unfold lookupRow
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun g a ha => ?_⟩
    simpa [selVals] using h (a, g) (List.mk_mem_zipIdx_iff_getElem?.mpr ha)
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun p hp => ?_⟩
    simpa [selVals] using h p.2 p.1 (List.mem_zipIdx_iff_getElem?.mp hp)

/-- The selected positions in the as-yet unvisited suffix of a row. -/
def remaining (keys : Slice Usize) (vs : List Value) (g : Usize) (i : Nat) : List Value :=
  selVals g.val (((keys.val.drop i).map (·.val)).zip (vs.drop i))

variable {keys parts : Slice Usize} {vs : List Value} {g i : Usize}

theorem remaining_empty (stop : i.val ≥ keys.val.length) :
    remaining keys vs g i.val = [] := by
  simp [remaining,selVals,List.drop_eq_nil_of_le stop]

theorem remaining_step (hp : PartsRepL nodes heap parts.val vs)
    (len : keys.val.length = parts.val.length) (g : Usize) (lt : i.val < keys.val.length) :
    ∃ k id v, Slice.index_usize keys i = ok k ∧ Slice.index_usize parts i = ok id ∧
      ValueRep nodes heap id.val v ∧
      remaining keys vs g i.val =
        if k = g then v :: remaining keys vs g (i.val + 1)
        else remaining keys vs g (i.val + 1) := by
  obtain ⟨k,hk⟩ : ∃ k, keys.val[i.val]? = some k := ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨id,hi⟩ : ∃ id, parts.val[i.val]? = some id :=
    ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨v,hv,rep⟩ := Lemma.Ir.forall₂_getElem? hp hi
  refine ⟨k,id,v,typ_slice_index keys i k hk,typ_slice_index parts i id hi,rep,?_⟩
  unfold remaining selVals
  rw [drop_cons_at hk,drop_cons_at hv]
  by_cases same : k = g
  · simp [same]
  · have ne : k.val ≠ g.val := by scalar_tac
    simp [same,ne]

end Lemma.Link.QueryDecide
