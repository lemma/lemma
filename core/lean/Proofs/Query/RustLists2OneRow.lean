module

public import Proofs.Query.RustLists2OneLen
public import Proofs.Query.RustLists2KeyedSets
public import Proofs.ProgressKeyed

/-! Part C8 of goal 5, run 8: **the one row** of `unique` and `index` over a pinned list, on the
abstract side. When every element has one choice (`elemEs` of length one) whose key places each
have one value, the rows that `keyed_values` enumerates (`KRows`) are one table, `rows1`, and its
`keyedOut` is the only outcome of the rows (`KOut`).

- `rows1`: per element its choice and the value of each key place.
- `kRows_rows1`: `rows1` is a table of `KRows`.
- `kRows_unique`: with at most one instance per element and at most one value per key place of a
  complete choice, there is one table of `KRows`.
- `kOut_one`: then `KOut` is the `keyedOut` of `rows1`, which exists (`keyedOut_isSome`). -/

@[expose] public section

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin

/-- The row of an element in the one-pick case: its choice and, per key place, the first value. -/
def oneRowOf (P : Program) (Rp : Place → ARep) (t : Thunk) : List (Instance × List Value) :=
  (elemEs P Rp t).map fun e => (e.1, e.2.1.map fun q => (Rp q).valuesR.headD (.bool false))

/-- The table of the one pick. -/
def rows1 (P : Program) (Rp : Place → ARep) (ts : List Thunk) : List (Instance × List Value) :=
  ts.flatMap (oneRowOf P Rp)

theorem values_length (r : ARep) : r.values.length = r.valuesR.length := by
  cases r with
  | top => rfl
  | single => rfl
  | plain f p => simp [ARep.values, ARep.valuesR]; omega

theorem headD_mem_of_len_one {u : Value} {l : List Value} (h : l.length = 1) : l.headD u ∈ l := by
  cases l with
  | nil => simp at h
  | cons a l => simp

/-- Every element has one choice and every key place of it one value. -/
def OnePick (P : Program) (Rp : Place → ARep) (ts : List Thunk) : Prop :=
  ∀ t ∈ ts, ∃ e, elemEs P Rp t = [e] ∧ ∀ q ∈ e.2.1, (Rp q).valuesR.length = 1

theorem rows1_cons (P : Program) (Rp : Place → ARep) (t : Thunk) (ts : List Thunk) :
    rows1 P Rp (t :: ts) = oneRowOf P Rp t ++ rows1 P Rp ts := by
  simp [rows1]

/-- **`rows1` is a table of `KRows`.** -/
theorem kRows_rows1 {P : Program} {Rp : Place → ARep} :
    ∀ {ts : List Thunk}, OnePick P Rp ts → KRows P Rp ts (rows1 P Rp ts)
  | [], _ => by simp [rows1, KRows]
  | t :: ts, h => by
    obtain ⟨e, he, hv⟩ := h t List.mem_cons_self
    have hr := kRows_rows1 (ts := ts) (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    rw [rows1_cons]
    simp only [oneRowOf, he, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    refine List.Forall₂.cons ?_ hr
    have hm : e ∈ elemEs P Rp t := by rw [he]; simp
    obtain ⟨h1, h2, -, -⟩ := mem_filterMap_choiceE.mp hm
    refine ⟨h1, e.2.1, h2, ?_⟩
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun q hq => ?_
    rw [← ARep.mem_valuesR]
    exact headD_mem_of_len_one (hv q hq)

theorem forall₂_values_unique {A : Place → ARep} :
    ∀ {ps : List Place} {xs ys : List Value},
      (∀ p ∈ ps, (A p).values ≠ [] → (A p).values.length ≤ 1) →
      List.Forall₂ (fun p u => u ∈ (A p).values) ps xs →
      List.Forall₂ (fun p u => u ∈ (A p).values) ps ys → xs = ys
  | [], [], [], _, .nil, .nil => rfl
  | p :: ps, x :: xs, y :: ys, h, .cons hx hxs, .cons hy hys => by
    have hne : (A p).values ≠ [] := List.ne_nil_of_mem hx
    have h1 := h p List.mem_cons_self hne
    have hxy : x = y := by
      cases hl : (A p).values with
      | nil => exact absurd hl hne
      | cons a l =>
        rw [hl] at hx hy h1
        have : l = [] := by simpa using h1
        subst this
        simp only [List.mem_singleton] at hx hy
        rw [hx, hy]
    rw [hxy, forall₂_values_unique (fun q hq => h q (List.mem_cons_of_mem _ hq)) hxs hys]

theorem length_le_one_eq {α : Type} {l : List α} (h : l.length ≤ 1) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) : a = b := by
  cases l with
  | nil => simp at ha
  | cons x l =>
    have : l = [] := by simpa using h
    subst this
    simp only [List.mem_singleton] at ha hb
    rw [ha, hb]

/-- **One table of `KRows`**, when every element has at most one instance and every key place of
an instance whose key places all may be values has at most one value. -/
theorem kRows_unique {P : Program} {A : Place → ARep} :
    ∀ {ts : List Thunk} {rows rows' : List (Instance × List Value)},
      (∀ t ∈ ts, (elemInsts A t).length ≤ 1) →
      (∀ t ∈ ts, ∀ j ∈ elemInsts A t, ∀ ps, keyPlaces P j = some ps →
        ∀ p ∈ ps, (A p).values ≠ [] → (A p).values.length ≤ 1) →
      KRows P A ts rows → KRows P A ts rows' → rows = rows'
  | [], [], [], _, _, .nil, .nil => rfl
  | t :: ts, r :: rows, r' :: rows', h1, h2, .cons ⟨hj, ps, hp, hF⟩ hr,
      .cons ⟨hj', ps', hp', hF'⟩ hr' => by
    have hjj : r.1 = r'.1 := length_le_one_eq (h1 t List.mem_cons_self) hj hj'
    rw [hjj] at hp
    rw [hp] at hp'
    cases hp'
    have hvv : r.2 = r'.2 := forall₂_values_unique
      (h2 t List.mem_cons_self r'.1 hj' ps hp) hF hF'
    have hrr : r = r' := Prod.ext hjj hvv
    rw [hrr, kRows_unique (fun t' ht' => h1 t' (List.mem_cons_of_mem _ ht'))
      (fun t' ht' => h2 t' (List.mem_cons_of_mem _ ht')) hr hr']

/-- The keys of `rows1` have the lengths of the keys of their definitions. -/
theorem rows1_keyLen {P : Program} {Rp : Place → ARep} {ts : List Thunk} :
    ∀ r ∈ rows1 P Rp ts, P.keyLen r.1.definition = some r.2.length := by
  intro r hr
  simp only [rows1, List.mem_flatMap, oneRowOf, List.mem_map] at hr
  obtain ⟨t, -, e, he, rfl⟩ := hr
  obtain ⟨-, h2, -, -⟩ := mem_filterMap_choiceE.mp he
  simpa using keyLen_of_keyPlaces h2

/-- The flat row of `rows1` parses back to `rows1`. -/
theorem rows1_parse (P : Program) (Rp : Place → ARep) (ts : List Thunk) :
    P.parseRows (FKeyed.flat (rows1 P Rp ts)).length (FKeyed.flat (rows1 P Rp ts)) =
      some (rows1 P Rp ts) :=
  FKeyed.parseRows_flat P _ _ (FKeyed.length_flat _) rows1_keyLen

/-- **`keyedOut` of `rows1` exists.** -/
theorem rows1_some (c : Ctx) (Φ : Frame) (b : Bool) (Rp : Place → ARep) (ts : List Thunk) :
    (keyedOut c Φ b (FKeyed.flat (rows1 c.prog Rp ts))).isSome := by
  obtain ⟨o, ho⟩ := ProgressKeyed.keyedOut_isSome (Φ := Φ) (idx := b) (rows1_parse c.prog Rp ts)
  rw [ho]
  rfl

/-- **The outcomes of the rows are the outcome of `rows1`.** -/
theorem kOut_one {c : Ctx} {Φ : Frame} {b : Bool} {Rp : Place → ARep} {ts : List Thunk}
    (hone : OnePick c.prog Rp ts)
    (h1 : ∀ t ∈ ts, (elemInsts Rp t).length ≤ 1)
    (h2 : ∀ t ∈ ts, ∀ j ∈ elemInsts Rp t, ∀ ps, keyPlaces c.prog j = some ps →
      ∀ p ∈ ps, (Rp p).values ≠ [] → (Rp p).values.length ≤ 1) (o : Outcome) :
    KOut c Φ b Rp ts o ↔ keyedOut c Φ b (FKeyed.flat (rows1 c.prog Rp ts)) = some o := by
  constructor
  · rintro ⟨rows, hr, ho⟩
    rw [kRows_unique h1 h2 hr (kRows_rows1 hone)] at ho
    exact ho
  · intro ho
    exact ⟨_, kRows_rows1 hone, ho⟩

end Lemma.Link.QueryLists

/-! ## The Rust row of the one pick -/

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Link.QueryTable Lemma.Link.HeapSpec
open Aeneas Aeneas.Std

theorem zipWith_zero_heads : ∀ (L : List (List Nat)),
    List.zipWith (fun s i => s.getD i 0) L (List.replicate L.length 0) = L.map (·.getD 0 0)
  | [] => rfl
  | s :: L => by
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, List.map_cons]
    rw [zipWith_zero_heads L]

/-- The choices of the zero pick over spans `[0], [1], …`: every choice. -/
theorem oneChosen_range {spans : List (alloc.vec.Vec Usize)} {n : Nat}
    (hsp : idsOf spans = (List.range n).map fun k => [k]) : oneChosen spans = List.range n := by
  unfold oneChosen chosenOf
  rw [← idsOf_length spans, zipWith_zero_heads, hsp, List.map_map]
  simp [Function.comp_def]

theorem pickIds_zero (KL : List (List Nat)) :
    pickIds KL (List.replicate KL.length 0) = KL.map (·.getD 0 0) := by
  unfold pickIds
  exact zipWith_zero_heads KL

theorem replicate_take_drop (a b : Nat) :
    (List.replicate (a + b) (0 : Nat)).take a = List.replicate a 0 ∧
      (List.replicate (a + b) (0 : Nat)).drop a = List.replicate b 0 := by
  rw [← List.replicate_append_replicate]
  simp

/-- The flat row of the zero pick, over choices `C`. -/
theorem asm_zero (pool : List eval.query.astep.lists.Choice)
    (KVv : eval.outcome.Place → alloc.vec.Vec Usize) :
    ∀ C : List Nat,
      asm (C.map (poolInst pool)) (C.map (poolCount pool))
        (idsOf (C.flatMap fun c => (poolKeys pool c).map KVv))
        (List.replicate (C.flatMap fun c => (poolKeys pool c).map KVv).length 0) =
      C.flatMap fun c => poolInst pool c ::
        ((poolKeys pool c).map fun q => ((KVv q).val.map (·.val)).getD 0 0)
  | [] => by simp [asm]
  | c :: C => by
    simp only [List.map_cons, List.flatMap_cons, asm, List.length_append, List.length_map]
    have hn := poolCount_keys pool c
    obtain ⟨h1, h2⟩ := replicate_take_drop (poolKeys pool c).length
      (C.flatMap fun c => (poolKeys pool c).map KVv).length
    rw [hn, h1, h2]
    have hid : ∀ X Y : List (alloc.vec.Vec Usize), idsOf (X ++ Y) = idsOf X ++ idsOf Y := by
      intro X Y; simp [idsOf]
    rw [hid, List.take_left' (by simp [idsOf]), List.drop_left' (by simp [idsOf])]
    have hlen : (idsOf ((poolKeys pool c).map KVv)).length = (poolKeys pool c).length := by
      simp [idsOf]
    rw [← hlen, pickIds_zero, asm_zero pool KVv C]
    simp [idsOf, List.map_map, Function.comp_def]

theorem range_flatMap_getD {β : Type} (l : List (List β)) :
    (List.range l.length).flatMap (fun c => l.getD c []) = l.flatten := by
  simp only [List.flatMap]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

theorem keys_vals_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap} {Rp : Place → ARep}
    (KVv : eval.outcome.Place → alloc.vec.Vec Usize) :
    ∀ {ks : List eval.outcome.Place} {ks' : List Place},
      List.Forall₂ (PlaceRep nodes heap) ks ks' →
      (∀ q ∈ ks, ∀ q', PlaceRep nodes heap q q' →
        List.Forall₂ (fun (i : Usize) x => ValueRep nodes heap i.val x) (KVv q).val (Rp q').valuesR ∧
          (Rp q').valuesR.length = 1) →
      List.Forall₂ (ValueRep nodes heap) (ks.map fun q => ((KVv q).val.map (·.val)).getD 0 0)
        (ks'.map fun q => (Rp q).valuesR.headD (.bool false))
  | [], [], .nil, _ => .nil
  | q :: ks, q' :: ks', .cons hq hks, hKc => by
    simp only [List.map_cons]
    refine .cons ?_ (keys_vals_rep KVv hks fun q2 hq2 => hKc q2 (List.mem_cons_of_mem _ hq2))
    obtain ⟨hF, h1⟩ := hKc q List.mem_cons_self q' hq
    cases hv : (Rp q').valuesR with
    | nil => rw [hv] at h1; simp at h1
    | cons u us =>
      rw [hv] at hF
      obtain ⟨i, is, hu, -, hi⟩ := List.forall₂_cons_right_iff.mp hF
      rw [hi]
      simpa using hu

/-- **The Rust row of the one pick** over spans `[0], [1], …`: per choice its instance and the first
value of each key place; it stands for the flat row of the entries `es` the pool stands for. -/
theorem oneRow_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {pool : List eval.query.astep.lists.Choice} {spans : List (alloc.vec.Vec Usize)}
    {es : List (Instance × List Place × Bool)} {Rp : Place → ARep}
    (KVv : eval.outcome.Place → alloc.vec.Vec Usize)
    (hpool : List.Forall₂ (ChoiceRep nodes heap) pool es)
    (hsp : idsOf spans = (List.range pool.length).map fun k => [k])
    (hKV : ∀ ch ∈ pool, ∀ q ∈ ch.keys.val, ∀ q', PlaceRep nodes heap q q' →
      List.Forall₂ (fun (i : Usize) x => ValueRep nodes heap i.val x) (KVv q).val (Rp q').valuesR ∧
        (Rp q').valuesR.length = 1) :
    List.Forall₂ (ValueRep nodes heap) (oneRow pool spans KVv)
      (es.flatMap fun e => .inst e.1 :: e.2.1.map fun q => (Rp q).valuesR.headD (.bool false)) := by
  unfold oneRow
  rw [oneChosen_range hsp]
  have hK : oneKVs pool spans KVv =
      (List.range pool.length).flatMap fun c => (poolKeys pool c).map KVv := by
    unfold oneKVs; rw [oneChosen_range hsp]
  rw [hK, asm_zero pool KVv]
  set F : eval.query.astep.lists.Choice → List Nat := fun ch => ch.inst.val :: ch.keys.val.map
    fun q => ((KVv q).val.map (·.val)).getD 0 0 with hF
  have hG : ∀ c ∈ List.range pool.length, (poolInst pool c :: (poolKeys pool c).map fun q =>
      ((KVv q).val.map (·.val)).getD 0 0) = (pool.map F).getD c [] := by
    intro c hc
    have h : c < pool.length := List.mem_range.mp hc
    simp [poolInst_eq h, poolKeys_eq h, List.getD_eq_getElem?_getD, h, hF]
  have hfl : ((List.range pool.length).flatMap fun c => poolInst pool c ::
      (poolKeys pool c).map fun q => ((KVv q).val.map (·.val)).getD 0 0) = pool.flatMap F := by
    have : ((List.range pool.length).flatMap fun c => poolInst pool c ::
        (poolKeys pool c).map fun q => ((KVv q).val.map (·.val)).getD 0 0) =
        (List.range (pool.map F).length).flatMap fun c => (pool.map F).getD c [] := by
      simp only [List.length_map, List.flatMap]
      congr 1
      exact List.map_congr_left hG
    rw [this, range_flatMap_getD, List.flatMap]
  rw [hfl]
  clear hfl hG hK hsp
  induction hpool with
  | nil => exact .nil
  | @cons ch e pool es hce hr ih =>
    simp only [List.flatMap_cons]
    refine List.rel_append (.cons hce.1 ?_) (ih fun ch' hch' => hKV ch' (List.mem_cons_of_mem _ hch'))
    exact keys_vals_rep KVv hce.2.1 (hKV ch List.mem_cons_self)

end Lemma.Link.QueryLists
