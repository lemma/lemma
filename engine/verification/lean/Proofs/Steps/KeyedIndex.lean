module
public import Proofs.Steps.KeyedMarks
public import Proofs.Table.Slots

/-! `keyed_index` of `engine/src/core/eval/keyed.rs`: the index of the rows of a table for `lookup`. Every
row whose parts all match some scalar is in one group (`group_of`), of the key of the hash of its
values at the places that are no range, the place after its range and the kind of the range
(`KdRowKey`); the groups of one key are a chain (`KdChainOk`); the rows of a group have the same
values at the places that are no range; the rows of a group with a range are in the order of the
starts of their ranges; the lengths and places of the ranges are in `places`
(`kd_keyed_index_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Link Lemma.Link.TableSpec Lemma.Link.HeapSpec

namespace Lemma.Proofs

open Lemma.Ir

/-- The numbers of a pair of the Rust. -/
def kdPv (q : Usize × Usize) : Nat × Nat := (q.1.val, q.2.val)

/-! ## The key of a row in the index -/

/-- The place `k` of a key is a range that matches some scalar. -/
noncomputable def kdSpanAt (kv : List Value) (k : Nat) : Bool :=
  match kv[k]? with
  | some v => kdIsSpan (kdShapeOf v)
  | none => false

/-- The hash `h` of the values of a key at the places that are not `P`: that of every key with the
same values there. -/
def KdHashIs (nodes : List ir.program.Node) (heap : eval.heap.Heap) (P : Nat → Bool)
    (kv : List Value) (h : Nat) : Prop :=
  ∀ (s : Slice Usize) (xs : List Value), List.Forall₂ (ValueRep nodes heap) (s.val.map (·.val)) xs →
    KdSamePts P kv xs → ∃ hv : Usize, kdHash heap P s = ok hv ∧ hv.val = h

/-- The place and kind of a key in the index: `0` and `0` for a key with no range, the place
after its range and the kind of the start of the range for a key with one range. -/
def KdTag (kv : List Value) (b c : Nat) : Prop :=
  (b = 0 ∧ c = 0 ∧ ∀ k, kdSpanAt kv k = false) ∨
  (∃ p v l hi, b = p + 1 ∧ kv[p]? = some v ∧ kdShapeOf v = .span l hi ∧ c = scKind l ∧
    ∀ k, kdSpanAt kv k = true → k = p)

/-- The key of the row `m` in the index. -/
def KdRowKey (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (rl : List (Instance × List Value)) (m : Nat) (κ : Nat × Nat × Nat) : Prop :=
  KdHashIs nodes heap (kdSpanAt (kdKeyOf rl m)) (kdKeyOf rl m) κ.1 ∧
    KdTag (kdKeyOf rl m) κ.2.1 κ.2.2

theorem kd_tag_spanAt {kv kv' : List Value} {b c : Nat} (h : KdTag kv b c) (h' : KdTag kv' b c) :
    kdSpanAt kv = kdSpanAt kv' := by
  funext k
  rcases h with ⟨hb, -, hall⟩ | ⟨p, v, l, hi, hb, hv, hs, -, hk⟩
  · rcases h' with ⟨-, -, hall'⟩ | ⟨p', -, -, -, hb', -, -, -, -⟩
    · rw [hall, hall']
    · omega
  · rcases h' with ⟨hb', -, -⟩ | ⟨p', v', l', hi', hb', hv', hs', -, hk'⟩
    · omega
    · have hpp : p = p' := by omega
      subst hpp
      by_cases hkp : k = p
      · subst hkp
        simp [kdSpanAt, hv, hv', hs, hs', kdIsSpan]
      · cases h1 : kdSpanAt kv k
        · cases h2 : kdSpanAt kv' k
          · rfl
          · exact absurd (hk' k h2) hkp
        · exact absurd (hk k h1) hkp

theorem kd_samePts_symm {P : Nat → Bool} {xa xb : List Value} (h : KdSamePts P xa xb) :
    KdSamePts P xb xa := by
  obtain ⟨hl, hs⟩ := h
  refine ⟨hl.symm, fun k hb ha hP => ?_⟩
  obtain ⟨s, h1, h2⟩ := hs k ha hb hP
  exact ⟨s, h2, h1⟩

theorem kd_samePts_trans {P : Nat → Bool} {xa xb xc : List Value} (h1 : KdSamePts P xa xb)
    (h2 : KdSamePts P xb xc) : KdSamePts P xa xc := by
  obtain ⟨hl1, hs1⟩ := h1
  obtain ⟨hl2, hs2⟩ := h2
  refine ⟨hl1.trans hl2, fun k ha hc hP => ?_⟩
  have hb : k < xb.length := by omega
  obtain ⟨s, hs, hs'⟩ := hs1 k ha hb hP
  obtain ⟨t, ht, ht'⟩ := hs2 k hb hc hP
  rw [hs'] at ht
  cases ht
  exact ⟨s, hs, ht'⟩

/-- A key whose parts all match some scalar has the same values as itself at the places that are
no range. -/
theorem kd_samePts_refl {kv : List Value} (hk : ∀ v ∈ kv, kdShapeOf v ≠ .never) :
    KdSamePts (kdSpanAt kv) kv kv := by
  refine ⟨rfl, fun k hk1 _ hP => ?_⟩
  cases hsh : kdShapeOf kv[k] with
  | point s => exact ⟨scalarKey s, by simp [kd_shape_point hsh], by simp [kd_shape_point hsh]⟩
  | span l h =>
    simp [kdSpanAt, List.getElem?_eq_getElem hk1, hsh, kdIsSpan] at hP
  | never => exact absurd hsh (hk _ (List.getElem_mem hk1))

/-! ## The chains of the keys -/

/-- The groups of the keys `ks`, `n` of them: `firsts` gives the first group of each key, `nx` the
group after each in the chain of its key. -/
structure KdChainOk (ks : List (Nat × Nat × Nat)) (nx : List (Option Nat))
    (firsts : eval.table.KeyTable) (n : Nat) : Prop where
  len_ks : ks.length = n
  len_next : nx.length = n
  wf : WfKeyTable firsts
  room : firsts.entries.val.length ≤ n
  get : ∀ a b c, keyGet firsts a b c = (kdGk ks (a, b, c)).head?
  next : ∀ (g : Nat) (hg : g < ks.length), nx[g]? = some (kdSucc (kdChain ks ks[g]) g)
  slots : firsts.slots.val.length ≤ max 16 (4 * firsts.entries.val.length)

theorem kd_chainOk_init (firsts : eval.table.KeyTable) (h0 : firsts.entries.val = [])
    (hw : WfKeyTable firsts) (hs : firsts.slots.val.length ≤ 16) : KdChainOk [] [] firsts 0 := by
  refine ⟨rfl, rfl, hw, by simp [h0], fun a b c => ?_, by simp, by omega⟩
  simp [keyGet, h0, kdGk]

/-- A key with no group gets a new group, the first of its chain. -/
theorem kd_chainOk_alone {ks : List (Nat × Nat × Nat)} {nx : List (Option Nat)}
    {firsts : eval.table.KeyTable} {n : Nat} (H : KdChainOk ks nx firsts n) {κ : Nat × Nat × Nat}
    (hhead : keyGet firsts κ.1 κ.2.1 κ.2.2 = none)
    {firsts' : eval.table.KeyTable} (hw' : WfKeyTable firsts')
    (hn' : firsts'.entries.val.length ≤ firsts.entries.val.length + 1)
    (hg' : ∀ a b c, keyGet firsts' a b c = (keyGet firsts a b c).or
      (if κ.1 = a ∧ κ.2.1 = b ∧ κ.2.2 = c then some n else none))
    (hs' : firsts'.slots.val.length ≤ max 16 (4 * firsts'.entries.val.length)) :
    KdChainOk (ks ++ [κ]) (nx ++ [none]) firsts' (n + 1) := by
  have hgk : kdGk ks κ = [] := by
    have := H.get κ.1 κ.2.1 κ.2.2
    rw [hhead] at this
    exact List.head?_eq_none_iff.mp this.symm
  have hkl := H.len_ks
  have hnl := H.len_next
  have hroom := H.room
  refine ⟨by simp [hkl], by simp [hnl], hw', by omega, fun a b c => ?_, fun g hg => ?_, hs'⟩
  · rw [hg' a b c, H.get a b c, kd_gk_append]
    by_cases hab : κ.1 = a ∧ κ.2.1 = b ∧ κ.2.2 = c
    · obtain ⟨h1, h2, h3⟩ := hab
      have : κ = (a, b, c) := by rw [← h1, ← h2, ← h3]
      subst this
      simp [hgk, hkl]
    · have hne' : κ ≠ (a, b, c) := by
        rintro rfl; exact hab ⟨rfl, rfl, rfl⟩
      simp only [hne', ↓reduceIte, List.append_nil]
      simp [hab]
  · rw [List.length_append, List.length_singleton] at hg
    by_cases hgl : g < ks.length
    · rw [List.getElem_append_left hgl, List.getElem?_append_left (by omega), H.next g hgl]
      have hne' : κ ≠ ks[g] := by
        intro he
        have : g ∈ kdGk ks κ := kd_gk_mem.mpr ⟨hgl, he.symm⟩
        rw [hgk] at this; cases this
      rw [kd_chain_old ks hne']
    · have : g = ks.length := by omega
      subst this
      rw [List.getElem_append_right (le_refl _), List.getElem?_append_right (by omega)]
      simp only [hnl, ← hkl, Nat.sub_self, List.getElem?_cons_zero, List.getElem_cons_zero]
      rw [kd_chain_new hgk]
      simp [kdSucc]

/-- A key with groups gets a new group after the first of its chain. -/
theorem kd_chainOk_after {ks : List (Nat × Nat × Nat)} {nx : List (Option Nat)}
    {firsts : eval.table.KeyTable} {n : Nat} (H : KdChainOk ks nx firsts n) {κ : Nat × Nat × Nat}
    {hd : Nat} (hhead : keyGet firsts κ.1 κ.2.1 κ.2.2 = some hd) {o : Option Nat}
    (ho : nx[hd]? = some o) :
    KdChainOk (ks ++ [κ]) ((nx ++ [o]).set hd (some n)) firsts (n + 1) := by
  have hkl := H.len_ks
  have hnl := H.len_next
  have hroom := H.room
  obtain ⟨rest, hgk⟩ : ∃ rest, kdGk ks κ = hd :: rest := by
    have := H.get κ.1 κ.2.1 κ.2.2
    rw [hhead] at this
    cases he : kdGk ks κ with
    | nil => rw [he] at this; cases this
    | cons a rest =>
      rw [he] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      exact ⟨rest, by rw [this]⟩
  obtain ⟨hdl, hdk⟩ := kd_gk_mem.mp (show hd ∈ kdGk ks κ by rw [hgk]; simp)
  have hnd := kd_gk_nodup ks κ
  rw [hgk, List.nodup_cons] at hnd
  have hold : kdChain ks κ = hd :: rest.reverse := by rw [kd_chain_of, hgk]
  have hnew : kdChain (ks ++ [κ]) κ = hd :: ks.length :: rest.reverse := kd_chain_add hgk
  have ho' : o = rest.reverse[0]? := by
    have := H.next hd hdl
    rw [ho, hdk, hold] at this
    simp only [Option.some.injEq] at this
    rw [this]
    simp [kdSucc]
  refine ⟨by simp [hkl], by simp [hnl], H.wf, by omega, fun a b c => ?_, fun g hg => ?_, H.slots⟩
  · rw [H.get a b c, kd_gk_append]
    by_cases hab : κ = (a, b, c)
    · rw [← hab, hgk]; simp
    · simp [hab]
  · rw [List.length_append, List.length_singleton] at hg
    have hdn : hd ≠ ks.length := by omega
    by_cases hgd : g = hd
    · subst hgd
      rw [List.getElem?_set_self (by simp; omega), List.getElem_append_left hdl, hdk, hnew]
      simp [kdSucc, hkl]
    · rw [List.getElem?_set_ne (Ne.symm hgd)]
      by_cases hgl : g < ks.length
      · rw [List.getElem?_append_left (by omega), H.next g hgl, List.getElem_append_left hgl]
        by_cases hk : ks[g] = κ
        · rw [hk, hold, hnew]
          have hgr : g ∈ rest := by
            have : g ∈ kdGk ks κ := kd_gk_mem.mpr ⟨hgl, hk⟩
            rw [hgk, List.mem_cons] at this
            rcases this with h | h
            · exact absurd h hgd
            · exact h
          rw [kd_succ_shift hgd (by omega)]
        · rw [kd_chain_old ks (Ne.symm hk)]
      · have : g = ks.length := by omega
        subst this
        rw [List.getElem?_append_right (by omega), List.getElem_append_right (le_refl _)]
        simp only [hnl, ← hkl, Nat.sub_self, List.getElem?_cons_zero, List.getElem_cons_zero,
          hnew, ho']
        have hne1 : (hd == ks.length) = false := by simp [hdn]
        simp [kdSucc, List.idxOf_cons, hne1]

/-! ## `group_of` -/

/-- The walk of `group_of` along a chain: the group of the chain whose first member has the same
values as the row at the places that are not `P`, when there is one. -/
theorem kd_group_walk_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (groups : alloc.vec.Vec (alloc.vec.Vec Usize)) (next : alloc.vec.Vec (Option Usize))
    (row : Usize) (hrow : row.val < rows.val.length) (P : Nat → Bool)
    (ranges : Slice Usize)
    (hr : ranges.val.map (·.val) = (List.range (kdKeyOf rl row.val).length).filter P)
    (L : List Nat) (hLnd : L.Nodup)
    (hL : ∀ x ∈ L, x < groups.val.length ∧
      (kdGs groups.val).getD x [] ≠ [] ∧ kdFirst (kdGs groups.val) x < rows.val.length)
    (hnext : ∀ (j : Nat) (hj : j < L.length), next.val[L[j]]?.map (·.map (·.val)) = some L[j + 1]?)
    (head : Option Usize) (hhead : head.map (·.val) = L.head?) :
    eval.keyed.group_of_loop heap groups next rows vs row ranges head none true
      ⦃ found =>
        (∀ g, found = some g → g.val ∈ L ∧
          KdSamePts P (kdKeyOf rl (kdFirst (kdGs groups.val) g.val)) (kdKeyOf rl row.val)) ∧
        (found = none → ∀ x ∈ L,
          ¬ KdSamePts P (kdKeyOf rl (kdFirst (kdGs groups.val) x)) (kdKeyOf rl row.val)) ⦄ := by
  set kv := kdKeyOf rl row.val with hkv
  unfold eval.keyed.group_of_loop
  apply loop.spec_decr_nat
    (measure := fun (s : Option Usize × Option Usize × Bool) =>
      if s.2.2 then (match s.1 with | none => 0 | some g => L.length - L.idxOf g.val) + 1 else 0)
    (inv := fun s => if s.2.2 then
      s.2.1 = none ∧ ∃ j ≤ L.length, s.1.map (·.val) = L[j]? ∧
        ∀ (j' : Nat) (hj' : j' < j) (hjl : j' < L.length), ¬ KdSamePts P
          (kdKeyOf rl (kdFirst (kdGs groups.val) L[j'])) kv
      else
        (∀ g, s.2.1 = some g → g.val ∈ L ∧
          KdSamePts P (kdKeyOf rl (kdFirst (kdGs groups.val) g.val)) kv) ∧
        (s.2.1 = none → ∀ x ∈ L,
          ¬ KdSamePts P (kdKeyOf rl (kdFirst (kdGs groups.val) x)) kv))
  · rintro ⟨at0, found, looking⟩ hinv
    unfold eval.keyed.group_of_loop.body
    cases looking with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok] at hinv ⊢
      exact hinv
    | true =>
      simp only [↓reduceIte] at hinv ⊢
      obtain ⟨hf, j, hjl, hat, hprev⟩ := hinv
      subst hf
      cases at0 with
      | none =>
        have hj : L.length ≤ j := by
          by_contra hc
          rw [Option.map_none, List.getElem?_eq_getElem (by omega)] at hat
          cases hat
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
        refine ⟨⟨fun g hg => (by cases hg), fun _ x hx => ?_⟩, by simp⟩
        obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hx
        exact hprev j' (by omega) hj'
      | some g =>
        have hjL : j < L.length := by
          by_contra hc
          rw [List.getElem?_eq_none (by omega)] at hat
          cases hat
        have hgj : g.val = L[j] := by
          rw [List.getElem?_eq_getElem hjL] at hat
          simpa using hat
        have hidx : L.idxOf g.val = j := by rw [hgj]; exact hLnd.idxOf_getElem j hjL
        obtain ⟨hgl, hne, hfl⟩ := hL g.val (by rw [hgj]; exact List.getElem_mem hjL)
        simp only
        step as ⟨v, hv⟩
        have e : (kdGs groups.val).getD g.val [] = v.val.map (·.val) := by
          simp [kdGs, hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl]
        have hv0 : 0 < v.val.length := by
          rw [e] at hne
          cases hvv : v.val with
          | nil => rw [hvv] at hne; simp at hne
          | cons _ _ => simp
        step as ⟨f, hf⟩
        have hff : f.val = kdFirst (kdGs groups.val) g.val := by
          rw [hf]
          unfold kdFirst
          rw [e]
          obtain ⟨a, l, hal⟩ := List.exists_cons_of_length_pos hv0
          simp only [hal, List.getElem_cons_zero, List.map_cons, List.headD_cons]
        have hfl' : f.val < rows.val.length := by rw [hff]; exact hfl
        step as ⟨r, hr'⟩
        rw [hr']
        step with kd_key_of_rep rows vs rl hrows f.val hfl' as ⟨sk, hsk⟩
        step as ⟨r1, hr1⟩
        rw [hr1]
        step with kd_key_of_rep rows vs rl hrows row.val hrow as ⟨key, hkey⟩
        have hlk : kv.length = key.val.length := by simpa using hkey.length_eq.symm
        step with kd_same_points_spec heap sk key ranges P nodes (kdKeyOf rl f.val) kv hsk hkey
          (by rw [hr, hlk]) as ⟨b, hb⟩
        rw [hff] at hb
        cases b with
        | true =>
          simp only [↓reduceIte, Bool.false_eq_true, spec_ok]
          refine ⟨⟨fun g' hg' => ?_, fun h => (by cases h)⟩, by simp⟩
          cases hg'
          exact ⟨by rw [hgj]; exact List.getElem_mem hjL, hb.mp rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hns : ¬ KdSamePts P (kdKeyOf rl (kdFirst (kdGs groups.val) g.val)) kv :=
            fun h => by simpa using hb.mpr h
          have hgn : g.val < next.val.length := by
            have := hnext j hjL
            rw [← hgj] at this
            by_contra hc
            rw [List.getElem?_eq_none (by omega)] at this
            cases this
          step as ⟨a1, ha1⟩
          have hnx := hnext j hjL
          rw [← hgj, List.getElem?_eq_getElem hgn, ← ha1] at hnx
          simp only [Option.map_some, Option.some.injEq] at hnx
          simp only [ite_true]
          refine ⟨⟨j + 1, by omega, hnx, fun j' hj' hjl' => ?_⟩, ?_⟩
          · by_cases hjj : j' < j
            · exact hprev j' hjj hjl'
            · have : j' = j := by omega
              subst this
              rw [← hgj]; exact hns
          · rw [hidx]
            cases a1 with
            | none => simp only; omega
            | some g' =>
              simp only
              simp only [Option.map_some] at hnx
              have hj1 : j + 1 < L.length := by
                by_contra hc
                rw [List.getElem?_eq_none (by omega)] at hnx
                cases hnx
              rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hnx
              rw [hnx, hLnd.idxOf_getElem (j + 1) hj1]
              omega
  · simp only [↓reduceIte, true_and]
    refine ⟨0, by omega, ?_, fun j' hj' => absurd hj' (by omega)⟩
    rw [hhead]
    cases L <;> rfl


/-- The value of a triple of the Rust. -/
def kdTv (κ : Usize × Usize × Usize) : Nat × Nat × Nat := (κ.1.val, κ.2.1.val, κ.2.2.val)

/-- `group_of`: the group of the chain of the key `κ` whose first row has the same values as the
row at the places that are not `P`; or a new group, empty, of the key `κ`. -/
theorem kd_group_of_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (index : eval.keyed.KeyedIndex) (rows : Slice eval.heap.Row) (vs : Slice Usize)
    (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (key : Usize × Usize × Usize) (row : Usize) (hrow : row.val < rows.val.length)
    (P : Nat → Bool) (ranges : Slice Usize)
    (hr : ranges.val.map (·.val) = (List.range (kdKeyOf rl row.val).length).filter P)
    (ks : List (Nat × Nat × Nat))
    (H : KdChainOk ks (index.next.val.map (·.map (·.val))) index.firsts
      (kdGs index.groups.val).length)
    (hne : ∀ l ∈ kdGs index.groups.val, l ≠ [])
    (hmem : ∀ l ∈ kdGs index.groups.val, ∀ m ∈ l, m < rows.val.length)
    (hroom : (kdGs index.groups.val).length + 2 ≤ Usize.max) :
    eval.keyed.group_of heap index rows vs key row ranges ⦃ r =>
      r.2.places = index.places ∧ r.2.place_index = index.place_index ∧
      ∃ ks', KdChainOk ks' (r.2.next.val.map (·.map (·.val))) r.2.firsts
          (kdGs r.2.groups.val).length ∧ ks'[r.1.val]? = some (kdTv key) ∧
        ((kdGs r.2.groups.val = kdGs index.groups.val ∧ ks' = ks ∧
            KdSamePts P (kdKeyOf rl (kdFirst (kdGs index.groups.val) r.1.val))
              (kdKeyOf rl row.val)) ∨
          (kdGs r.2.groups.val = kdGs index.groups.val ++ [[]] ∧ ks' = ks ++ [kdTv key] ∧
            r.1.val = (kdGs index.groups.val).length)) ⦄ := by
  have hGl : (kdGs index.groups.val).length = index.groups.val.length := by simp [kdGs]
  have hkl := H.len_ks
  have hnl : index.next.val.length = index.groups.val.length := by
    have := H.len_next; simp only [List.length_map] at this; rw [this, hGl]
  unfold eval.keyed.group_of
  step with get_spec index.firsts key H.wf as ⟨head, hhead⟩
  set L := kdChain ks (kdTv key) with hL
  have hmemL : ∀ y ∈ L, y < ks.length ∧ ks[y]? = some (kdTv key) := by
    intro y hy
    rw [hL, kd_chain_mem, kd_gk_mem] at hy
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨hy1, by rw [List.getElem?_eq_getElem hy1, hy2]⟩
  have hwL : ∀ y ∈ L, y < index.groups.val.length ∧ (kdGs index.groups.val).getD y [] ≠ [] ∧
      kdFirst (kdGs index.groups.val) y < rows.val.length := by
    intro y hy
    have hy1 := (hmemL y hy).1
    have hyg : y < (kdGs index.groups.val).length := by omega
    have hne' := hne _ (List.getElem_mem hyg)
    have hgd : (kdGs index.groups.val).getD y [] = (kdGs index.groups.val)[y] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hyg]
    refine ⟨by omega, by rw [hgd]; exact hne', ?_⟩
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne'
    have ha : kdFirst (kdGs index.groups.val) y = a := by
      unfold kdFirst; rw [hgd, hal]; rfl
    rw [ha]
    exact hmem _ (List.getElem_mem hyg) a (by rw [hal]; exact List.mem_cons_self)
  have hnextL : ∀ (j : Nat) (hj : j < L.length),
      index.next.val[L[j]]?.map (·.map (·.val)) = some L[j + 1]? := by
    intro j hj
    obtain ⟨hy1, hy2⟩ := hmemL L[j] (List.getElem_mem hj)
    have := H.next L[j] hy1
    rw [List.getElem?_map] at this
    rw [this, List.getElem?_eq_getElem hy1, Option.some.injEq] at *
    rw [hy2]
    unfold kdSucc
    rw [← hL, (kd_chain_nodup ks _).idxOf_getElem j hj]
  have hheadL : head.map (·.val) = L.head? := by
    rw [hhead, hL, kd_chain_head, H.get]
    rfl
  step with kd_group_walk_spec heap rows vs rl hrows index.groups index.next row hrow P ranges hr L
    (kd_chain_nodup ks _) hwL hnextL head hheadL as ⟨found, hf1, hf2⟩
  cases found with
  | some g =>
    obtain ⟨hgL, hgs⟩ := hf1 g rfl
    obtain ⟨hgk, hgv⟩ := hmemL g.val hgL
    apply (spec_ok _).mpr
    exact ⟨rfl, rfl, ks, H, hgv, Or.inl ⟨rfl, rfl, hgs⟩⟩
  | none =>
    simp only
    have hGm : index.groups.val.length < Usize.max := by omega
    step as ⟨groups2, hgroups2⟩
    have hg2 : kdGs groups2.val = kdGs index.groups.val ++ [[]] := by
      simp [kdGs, hgroups2, alloc.vec.Vec.new]
    cases head with
    | none =>
      have hhd : keyGet index.firsts (kdTv key).1 (kdTv key).2.1 (kdTv key).2.2 = none := by
        have := hhead
        simp only [Option.map_none] at this
        exact this.symm
      simp only
      step as ⟨next2, hnext2⟩
      have hroomf : index.firsts.entries.val.length + 2 ≤ Usize.max := by
        have := H.room; omega
      step with Lemma.Bytes.insert_slots_spec index.firsts key (alloc.vec.Vec.len index.groups) H.wf
        (fun _ => by omega) as ⟨added, fs2, hins, hwq, hsq⟩
      have hslq := Lemma.Bytes.Inserted.slots_le hins hsq H.slots
      obtain ⟨hnq, -⟩ := kd_inserted_props hins
      have hgq := keyGet_inserted hins
      simp only at hnq hgq hwq ⊢
      have hnx : (next2.val.map (·.map (·.val))) =
          index.next.val.map (·.map (·.val)) ++ [none] := by simp [hnext2]
      refine ⟨ks ++ [kdTv key], ?_, ?_, Or.inr ⟨hg2, rfl, by simp [hGl]⟩⟩
      · rw [hnx, hg2, List.length_append, List.length_singleton]
        refine kd_chainOk_alone H hhd hwq hnq (fun a b c => ?_) hslq
        rw [hgq a b c]
        simp [kdTv, hGl]
      · rw [List.getElem?_append_right (by simp; omega)]
        simp [hkl, hGl]
    | some hd =>
      have hhd : keyGet index.firsts (kdTv key).1 (kdTv key).2.1 (kdTv key).2.2 = some hd.val := by
        have := hhead
        simp only [Option.map_some] at this
        exact this.symm
      have hdl : hd.val < index.next.val.length := by
        have : hd.val ∈ L := by
          rw [hL, kd_chain_mem]
          have h2 := H.get (kdTv key).1 (kdTv key).2.1 (kdTv key).2.2
          rw [hhd] at h2
          cases he : kdGk ks (kdTv key) with
          | nil => rw [he] at h2; cases h2
          | cons a l => rw [he] at h2; simp at h2; subst h2; simp
        have := (hwL _ this).1
        omega
      simp only
      step as ⟨o, ho⟩
      step as ⟨next2, hnext2⟩
      step with alloc.vec.Vec.index_mut_usize_spec next2 hd (by simp [hnext2]; omega)
        as ⟨w, back, hw, hback⟩
      rw [hback]
      have hnx : ((next2.set hd (some (alloc.vec.Vec.len index.groups))).val.map (·.map (·.val))) =
          ((index.next.val.map (·.map (·.val))) ++ [o.map (·.val)]).set hd.val
            (some (kdGs index.groups.val).length) := by
        simp [hnext2, List.map_set, hGl]
      refine ⟨ks ++ [kdTv key], ?_, ?_, Or.inr ⟨hg2, rfl, by simp [hGl]⟩⟩
      · rw [hnx, hg2, List.length_append, List.length_singleton]
        refine kd_chainOk_after H hhd ?_
        rw [List.getElem?_map, List.getElem?_eq_getElem hdl, ho]
        rfl
      · rw [List.getElem?_append_right (by simp; omega)]
        simp [hkl, hGl]


/-! ## The shapes of a key -/

/-- The loop over the parts of a key in `keyed_index`: whether every part matches some scalar,
and then the places of its ranges. -/
theorem kd_index_shapes_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (key : Slice Usize) (kv : List Value)
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) kv) :
    eval.keyed.keyed_index_loop0_loop0 heap key true (alloc.vec.Vec.new Usize) 0#usize ⦃ r =>
      (r.1 = true ↔ ∀ v ∈ kv, kdShapeOf v ≠ .never) ∧
      (r.1 = true → r.2.val.map (·.val) = (List.range kv.length).filter (kdSpanAt kv)) ⦄ := by
  have hlk : kv.length = key.val.length := by simpa using hk.length_eq.symm
  have hmax := key.property
  unfold eval.keyed.keyed_index_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : Bool × alloc.vec.Vec Usize × Usize) =>
      if s.1 then key.val.length - s.2.2.val + 1 else 0)
    (inv := fun s => s.2.2.val ≤ key.val.length ∧ s.2.1.val.length ≤ s.2.2.val ∧
      (s.1 = true ↔ ∀ (j : Nat) (hj : j < s.2.2.val) (hj' : j < kv.length),
        kdShapeOf kv[j] ≠ .never) ∧
      (s.1 = true → s.2.1.val.map (·.val) = (List.range s.2.2.val).filter (kdSpanAt kv)))
  · rintro ⟨ok1, ranges, k⟩ ⟨hkl, hrl, hok, hrs⟩
    simp only at hkl hrl hok hrs ⊢
    unfold eval.keyed.keyed_index_loop0_loop0.body
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine ⟨⟨False.elim, fun h => ?_⟩, False.elim⟩
      have := hok.mpr (fun j _ hj' => h _ (List.getElem_mem hj'))
      cases this
    | true =>
      simp only [↓reduceIte]
      have hall := hok.mp rfl
      have hrs' := hrs rfl
      split_ifs with hlt
      · have hlt' : k.val < key.val.length := by simpa [Slice.len_val] using hlt
        step as ⟨x, hx⟩
        obtain ⟨hkx, hxv⟩ := kd_forall₂_getElem hk (j := k.val) (by simpa using hlt')
        have hxv' : ValueRep nodes heap x.val kv[k.val] := by simpa [hx] using hxv
        step with kd_shape_of_spec heap x kv[k.val] nodes hxv' as ⟨sh, hsh⟩
        have hsucc := kd_places_succ (kdSpanAt kv) k.val
        have hsa : kdSpanAt kv k.val = kdIsSpan (kdShapeOf kv[k.val]) := by
          simp [kdSpanAt, List.getElem?_eq_getElem (by omega : k.val < kv.length)]
        cases sh with
        | Point a kk =>
          obtain ⟨-, s, hs, -⟩ := hsh
          simp only [bind_ok]
          step as ⟨k1, hk1⟩
          refine ⟨by omega, by omega, ⟨fun _ j hj hj' => ?_, fun _ => trivial⟩, fun _ => ?_, by simp; omega⟩
          · by_cases hjk : j < k.val
            · exact hall j hjk hj'
            · have : j = k.val := by omega
              subst this; rw [hs]; simp
          · rw [hk1, hsucc, hrs', hsa, hs]; simp [kdIsSpan]
        | Span lo hi kk =>
          obtain ⟨x1, y1, l, h, -, -, -, hs, -, -, -⟩ := hsh
          have hroom : ranges.val.length < Usize.max := by omega
          step as ⟨ranges2, hranges2⟩
          step as ⟨k1, hk1⟩
          refine ⟨by omega, by simp [hranges2]; omega, ⟨fun _ j hj hj' => ?_, fun _ => trivial⟩,
            fun _ => ?_, by simp; omega⟩
          · by_cases hjk : j < k.val
            · exact hall j hjk hj'
            · have : j = k.val := by omega
              subst this; rw [hs]; simp
          · rw [hk1, hsucc, ← hrs', hsa, hs, hranges2]; simp [kdIsSpan]
        | Never =>
          simp only [bind_ok]
          step as ⟨k1, hk1⟩
          refine ⟨by omega, by omega, ⟨fun h => (by cases h), fun h => ?_⟩, fun h => (by cases h),
            by simp⟩
          exact absurd hsh (h k.val (by omega) (by omega))
      · simp only [spec_ok]
        have hke : k.val = kv.length := by
          have : ¬ k.val < key.val.length := by simpa [Slice.len_val] using hlt
          omega
        refine ⟨⟨fun _ v hv => ?_, fun _ => trivial⟩, fun _ => by rw [← hke]; exact hrs'⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        exact hall j (by omega) hj
  · refine ⟨by simp, by simp [alloc.vec.Vec.new], ⟨fun _ j hj => absurd hj (by simp), fun _ => rfl⟩,
      fun _ => by simp [alloc.vec.Vec.new]⟩


/-! ## The groups of the index -/

open Classical in
/-- The rows below `i` whose parts all match some scalar. -/
noncomputable def kdKeptUpto (rl : List (Instance × List Value)) (i : Nat) : List Nat :=
  (List.range i).filter (kdKeptB rl)

open Classical in
theorem kd_keptUpto_succ (rl : List (Instance × List Value)) (i : Nat) :
    kdKeptUpto rl (i + 1) = kdKeptUpto rl i ++ (if KdKept rl i then [i] else []) := by
  unfold kdKeptUpto
  rw [List.range_succ, List.filter_append]
  by_cases h : KdKept rl i <;> simp [h, kdKeptB]

theorem kd_keptUpto_pos {rl : List (Instance × List Value)} {i : Nat} (h : KdKept rl i) :
    kdKeptUpto rl (i + 1) = kdKeptUpto rl i ++ [i] := by
  classical
  rw [kd_keptUpto_succ]; simp [h]

theorem kd_keptUpto_neg {rl : List (Instance × List Value)} {i : Nat} (h : ¬ KdKept rl i) :
    kdKeptUpto rl (i + 1) = kdKeptUpto rl i := by
  classical
  rw [kd_keptUpto_succ]; simp [h]

theorem kd_keptUpto_mem {rl : List (Instance × List Value)} {i m : Nat} :
    m ∈ kdKeptUpto rl i ↔ m < i ∧ KdKept rl m := by
  simp [kdKeptUpto, kdKeptB]

/-- The place of the range of the groups of a key, when it has one. -/
def kdSpanOf (κ : Nat × Nat × Nat) : Option Nat := if κ.2.1 = 0 then none else some (κ.2.1 - 1)

/-- The groups `gs` of the rows `K`, with their keys `ks`, chains `nx` and first groups `firsts`:
every group has rows, every row of `K` is in one group, a row of a group has the key of the group,
and the rows of a group have the same values at the places that are no range. -/
structure KdIdxInv (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (rl : List (Instance × List Value)) (K : List Nat) (gs : List (List Nat))
    (ks : List (Nat × Nat × Nat)) (nx : List (Option Nat)) (firsts : eval.table.KeyTable) : Prop where
  chain : KdChainOk ks nx firsts gs.length
  ne : ∀ l ∈ gs, l ≠ []
  perm : gs.flatten.Perm K
  key : ∀ (g : Nat) (hg : g < ks.length), ∀ m ∈ gs.getD g [], KdRowKey nodes heap rl m ks[g]
  same : ∀ g, ∀ m ∈ gs.getD g [], ∀ m' ∈ gs.getD g [],
    KdSamePts (kdSpanAt (kdKeyOf rl m)) (kdKeyOf rl m) (kdKeyOf rl m')

/-- The places of the ranges: every key length and place of a range of a row of `K` is in
`places`, and so is every key of `pidx`; every place of `places` is below its length. -/
structure KdPlacesOk (rl : List (Instance × List Value)) (K : List Nat)
    (places : List (Nat × Nat)) (pidx : eval.table.KeyTable) (i : Nat) : Prop where
  wf : WfKeyTable pidx
  room : pidx.entries.val.length ≤ i
  len : places.length ≤ i
  get : ∀ a b c, keyGet pidx a b c ≠ none → (a, b) ∈ places
  mem : ∀ m ∈ K, ∀ p, kdSpanAt (kdKeyOf rl m) p = true → ((kdKeyOf rl m).length, p) ∈ places
  lt : ∀ q ∈ places, q.2 < q.1
  slots : pidx.slots.val.length ≤ max 16 (4 * pidx.entries.val.length)

theorem kd_idxInv_init (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (rl : List (Instance × List Value)) (firsts : eval.table.KeyTable)
    (h0 : firsts.entries.val = []) (hw : WfKeyTable firsts) (hs : firsts.slots.val.length ≤ 16) :
    KdIdxInv nodes heap rl [] [] [] [] firsts :=
  ⟨kd_chainOk_init firsts h0 hw hs, by simp, by simp, by simp, by simp⟩

theorem kd_length_le_flatten {gs : List (List Nat)} (hne : ∀ l ∈ gs, l ≠ []) :
    gs.length ≤ gs.flatten.length := by
  induction gs with
  | nil => simp
  | cons l gs ih =>
    have h1 : l ≠ [] := hne l (by simp)
    have h2 := ih (fun l' hl' => hne l' (by simp [hl']))
    have h3 : 1 ≤ l.length := by
      cases l with
      | nil => exact absurd rfl h1
      | cons _ _ => simp
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

theorem kd_first_mem {gs : List (List Nat)} {g : Nat} (hne : gs.getD g [] ≠ []) :
    kdFirst gs g ∈ gs.getD g [] := by
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
  unfold kdFirst
  rw [hal]
  exact List.mem_cons_self

/-- The rows of a group with the same key have one place of the range. -/
theorem kd_rowKey_spanAt {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {m m' : Nat} {κ : Nat × Nat × Nat}
    (h : KdRowKey nodes heap rl m κ) (h' : KdRowKey nodes heap rl m' κ) :
    kdSpanAt (kdKeyOf rl m) = kdSpanAt (kdKeyOf rl m') :=
  kd_tag_spanAt h.2 h'.2

/-- The kept row `i` joins the group `g` of its key `κ`: a group of the groups `gs`, whose first row
has its values, or a new group. -/
theorem kd_idxInv_add {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {K : List Nat} {gs : List (List Nat)}
    {ks : List (Nat × Nat × Nat)} {nx : List (Option Nat)} {firsts : eval.table.KeyTable}
    (H : KdIdxInv nodes heap rl K gs ks nx firsts) {i : Nat} (hi : KdKept rl i)
    {κ : Nat × Nat × Nat} (hk : KdRowKey nodes heap rl i κ)
    {gs1 : List (List Nat)} {ks' : List (Nat × Nat × Nat)} {nx' : List (Option Nat)}
    {firsts' : eval.table.KeyTable} {g : Nat} (hC : KdChainOk ks' nx' firsts' gs1.length)
    (hg : ks'[g]? = some κ)
    (hcase : (gs1 = gs ∧ ks' = ks ∧
        KdSamePts (kdSpanAt (kdKeyOf rl i)) (kdKeyOf rl (kdFirst gs g)) (kdKeyOf rl i)) ∨
      (gs1 = gs ++ [[]] ∧ ks' = ks ++ [κ] ∧ g = gs.length)) :
    KdIdxInv nodes heap rl (K ++ [i]) (gs1.set g (gs1.getD g [] ++ [i])) ks' nx' firsts' := by
  have hgl : g < ks'.length := (List.getElem?_eq_some_iff.mp hg).1
  have hkg : ks'[g] = κ := (List.getElem?_eq_some_iff.mp hg).2
  have hC1 := hC.len_ks
  have hg1 : g < gs1.length := by omega
  have hrefl : KdSamePts (kdSpanAt (kdKeyOf rl i)) (kdKeyOf rl i) (kdKeyOf rl i) :=
    kd_samePts_refl hi.2
  have hgd : (gs1.set g (gs1.getD g [] ++ [i])).getD g [] = gs1.getD g [] ++ [i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hg1]
  have hgo : ∀ g', g' ≠ g → (gs1.set g (gs1.getD g [] ++ [i])).getD g' [] = gs1.getD g' [] := by
    intro g' hne
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
  -- the rows of the old group `g`, and the facts about them
  have hold : ∀ g', g' < gs1.length → ∀ m ∈ gs1.getD g' [], g' < gs.length ∧
      gs1.getD g' [] = gs.getD g' [] ∧ g' < ks.length ∧ ks'[g']? = ks[g']? := by
    intro g' hg' m hm
    have hkl := H.chain.len_ks
    rcases hcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨hg', rfl, by omega, rfl⟩
    · simp only [List.length_append, List.length_singleton] at hg'
      by_cases hlt : g' < gs.length
      · refine ⟨hlt, ?_, by omega, ?_⟩
        · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        · rw [List.getElem?_append_left (by omega)]
      · have : g' = gs.length := by omega
        subst this
        simp [List.getD_eq_getElem?_getD] at hm
  refine ⟨by rw [List.length_set]; exact hC, fun l hl => ?_, ?_, fun g' hg' m hm => ?_,
    fun g' m hm m' hm' => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    rw [List.length_set] at hj
    by_cases hjg : j = g
    · subst hjg
      rw [List.getElem_set_self]
      simp
    · rw [List.getElem_set_ne (Ne.symm hjg)]
      rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, -, rfl⟩
      · exact H.ne _ (List.getElem_mem _)
      · have h2 : (gs ++ [[]]).length = gs.length + 1 := by simp
        have hjl : j < gs.length := by omega
        rw [List.getElem_append_left hjl]
        exact H.ne _ (List.getElem_mem _)
  · have e : (gs1.set g (gs1.getD g [] ++ [i])).flatten.Perm (gs1.flatten ++ [i]) := by
      have := kd_flatten_set_append gs1 g hg1 i
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg1] using this
    refine e.trans (List.Perm.append_right [i] ?_)
    rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
    · exact H.perm
    · simpa using H.perm
  · by_cases hgg : g' = g
    · subst hgg
      rw [hgd, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · obtain ⟨hgs, he, hks, hkk⟩ := hold g' hg1 m hm
        rw [he] at hm
        have := H.key g' hks m hm
        have e : κ = ks[g'] := by
          rw [hg, List.getElem?_eq_getElem hks] at hkk; exact Option.some.inj hkk
        rw [hkg, e]; exact this
      · rw [hkg]; exact hk
    · rw [hgo g' hgg] at hm
      obtain ⟨hgs, he, hks, hkk⟩ := hold g' (by omega) m hm
      rw [he] at hm
      rw [List.getElem?_eq_getElem hks, List.getElem?_eq_getElem hg'] at hkk
      simp only [Option.some.injEq] at hkk
      rw [hkk]; exact H.key g' hks m hm
  · by_cases hgg : g' = g
    · subst hgg
      rw [hgd, List.mem_append, List.mem_singleton] at hm hm'
      -- every old row of the group has the key `κ`, and so the places of `i`
      have hkey : ∀ x ∈ gs1.getD g' [], KdRowKey nodes heap rl x κ := by
        intro x hx
        obtain ⟨hgs, he, hks, hkk⟩ := hold g' hg1 x hx
        rw [he] at hx
        have e : κ = ks[g'] := by
          rw [hg, List.getElem?_eq_getElem hks] at hkk; exact Option.some.inj hkk
        rw [e]; exact H.key g' hks x hx
      have hsp : ∀ x ∈ gs1.getD g' [], kdSpanAt (kdKeyOf rl x) = kdSpanAt (kdKeyOf rl i) :=
        fun x hx => kd_rowKey_spanAt (hkey x hx) hk
      -- an old row has the values of `i`
      have hto : ∀ x ∈ gs1.getD g' [],
          KdSamePts (kdSpanAt (kdKeyOf rl i)) (kdKeyOf rl x) (kdKeyOf rl i) := by
        intro x hx
        obtain ⟨hgs, he, hks, hkk⟩ := hold g' hg1 x hx
        rcases hcase with ⟨rfl, rfl, hs⟩ | ⟨rfl, rfl, rfl⟩
        · rw [he] at hx
          have hne : gs1.getD g' [] ≠ [] := by
            intro h; rw [h] at hx; cases hx
          have hf := kd_first_mem hne
          have h1 := H.same g' x hx _ hf
          rw [hsp x hx] at h1
          exact kd_samePts_trans h1 hs
        · simp [List.getD_eq_getElem?_getD] at hx
      rcases hm with hm | rfl
      · rcases hm' with hm' | rfl
        · obtain ⟨hgs, he, hks, hkk⟩ := hold g' hg1 m hm
          have hm2 := hm; rw [he] at hm2
          have hm2' := hm'; rw [he] at hm2'
          exact H.same g' m hm2 m' hm2'
        · rw [hsp m hm]; exact hto m hm
      · rcases hm' with hm' | rfl
        · exact kd_samePts_symm (hto m' hm')
        · exact hrefl
    · rw [hgo g' hgg] at hm hm'
      have hg' : g' < gs1.length := by
        by_contra hc
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : gs1.length ≤ g')] at hm
      obtain ⟨hgs, he, -, -⟩ := hold g' hg' m hm
      rw [he] at hm hm'
      exact H.same g' m hm m' hm'


/-! ## The places and keys of a row -/

theorem kd_spanAt_true {kv : List Value} {k : Nat} (h : kdSpanAt kv k = true) :
    ∃ v, kv[k]? = some v ∧ kdIsSpan (kdShapeOf v) = true := by
  unfold kdSpanAt at h
  cases hv : kv[k]? with
  | none => rw [hv] at h; cases h
  | some v => rw [hv] at h; exact ⟨v, rfl, h⟩

theorem kd_isSpan_range {v : Value} (h : kdIsSpan (kdShapeOf v) = true) : ∃ a b, v = .range a b := by
  cases v with
  | range a b => exact ⟨a, b, rfl⟩
  | _ =>
    rw [kd_shape_plain (fun a b h => by cases h)] at h
    split at h <;> simp [kdIsSpan] at h

theorem kd_spanAt_lt {kv : List Value} {k : Nat} (h : kdSpanAt kv k = true) : k < kv.length := by
  obtain ⟨v, hv, -⟩ := kd_spanAt_true h
  exact (List.getElem?_eq_some_iff.mp hv).1

/-- A key with a range only at its last place has at most one range. -/
theorem kd_spans_le_one {kv : List Value} (hl : Lemma.Link.KeyRangeLast kv) :
    ((List.range kv.length).filter (kdSpanAt kv)).length ≤ 1 := by
  have hsub : (List.range kv.length).filter (kdSpanAt kv) ⊆ [kv.length - 1] := by
    intro x hx
    rw [List.mem_filter, List.mem_range] at hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨v, hv, hs⟩ := kd_spanAt_true hx2
    obtain ⟨a, b, rfl⟩ := kd_isSpan_range hs
    have : ¬ x + 1 < kv.length := fun h => hl x _ hv h a b rfl
    rw [List.mem_singleton]
    omega
  have := ((List.nodup_range).filter (kdSpanAt kv)).subperm hsub
  simpa using this.length_le

theorem kd_tag_nil {kv : List Value} (h : (List.range kv.length).filter (kdSpanAt kv) = []) :
    KdTag kv 0 0 := by
  refine Or.inl ⟨rfl, rfl, fun k => ?_⟩
  cases hk : kdSpanAt kv k
  · rfl
  · have : k ∈ (List.range kv.length).filter (kdSpanAt kv) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (kd_spanAt_lt hk), hk⟩
    rw [h] at this; cases this

theorem kd_tag_one {kv : List Value} {p : Nat}
    (h : (List.range kv.length).filter (kdSpanAt kv) = [p]) {v : Value} (hv : kv[p]? = some v)
    {s : Sc} (hst : kdStart (kdShapeOf v) = some s) : KdTag kv (p + 1) (scKind s) := by
  have hall : ∀ k, kdSpanAt kv k = true → k = p := by
    intro k hk
    have : k ∈ (List.range kv.length).filter (kdSpanAt kv) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (kd_spanAt_lt hk), hk⟩
    rw [h, List.mem_singleton] at this; exact this
  have hp : kdSpanAt kv p = true := by
    have : p ∈ (List.range kv.length).filter (kdSpanAt kv) := by rw [h]; simp
    exact (List.mem_filter.mp this).2
  have hsp : kdIsSpan (kdShapeOf v) = true := by simpa [kdSpanAt, hv] using hp
  cases hsh : kdShapeOf v with
  | span l hi =>
    rw [hsh] at hst
    simp only [kdStart, Option.some.injEq] at hst
    subst hst
    exact Or.inr ⟨p, v, l, hi, rfl, hv, hsh, rfl, hall⟩
  | point _ => rw [hsh] at hsp; cases hsp
  | never => rw [hsh] at hsp; cases hsp

theorem kd_hashIs_of {nodes : List ir.program.Node} {heap : eval.heap.Heap} {P : Nat → Bool}
    {key : Slice Usize} {kv : List Value}
    (hk : List.Forall₂ (ValueRep nodes heap) (key.val.map (·.val)) kv) {h : Usize}
    (hh : kdHash heap P key = ok h) : KdHashIs nodes heap P kv h.val := by
  intro s xs hs hsame
  refine ⟨h, ?_, rfl⟩
  rw [← kd_hash_congr heap P key s nodes kv xs hk hs hsame]
  exact hh

/-! ## The places of the ranges after a row -/

theorem kd_placesOk_succ {rl : List (Instance × List Value)} {K : List Nat}
    {places : List (Nat × Nat)} {pidx : eval.table.KeyTable} {i : Nat}
    (H : KdPlacesOk rl K places pidx i) : KdPlacesOk rl K places pidx (i + 1) :=
  ⟨H.wf, by have := H.room; omega, by have := H.len; omega, H.get, H.mem, H.lt, H.slots⟩

theorem kd_placesOk_plain {rl : List (Instance × List Value)} {K : List Nat}
    {places : List (Nat × Nat)} {pidx : eval.table.KeyTable} {i : Nat}
    (H : KdPlacesOk rl K places pidx i) {x : Nat} (hx : ∀ p, kdSpanAt (kdKeyOf rl x) p = false) :
    KdPlacesOk rl (K ++ [x]) places pidx (i + 1) := by
  refine ⟨H.wf, by have := H.room; omega, by have := H.len; omega, H.get, fun m hm p hp => ?_, H.lt,
    H.slots⟩
  rw [List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact H.mem m hm p hp
  · rw [hx p] at hp; cases hp

theorem kd_placesOk_span {rl : List (Instance × List Value)} {K : List Nat}
    {places : List (Nat × Nat)} {pidx : eval.table.KeyTable} {i : Nat}
    (H : KdPlacesOk rl K places pidx i) {x p : Nat}
    (hx : ∀ k, kdSpanAt (kdKeyOf rl x) k = true → k = p) (hpx : p < (kdKeyOf rl x).length)
    {key : Usize × Usize × Usize} (hkey : key.1.val = (kdKeyOf rl x).length ∧ key.2.1.val = p ∧
      key.2.2.val = 0)
    {added : Bool} {pidx' : eval.table.KeyTable} (hins : Inserted pidx key 0#usize (added, pidx'))
    (hsa : added = true →
      Lemma.Bytes.SlotsAdd pidx.entries.val.length pidx.slots.val.length pidx'.slots.val.length)
    (hw' : WfKeyTable pidx') {places' : List (Nat × Nat)}
    (hp' : places' = if added then places ++ [((kdKeyOf rl x).length, p)] else places) :
    KdPlacesOk rl (K ++ [x]) places' pidx' (i + 1) := by
  obtain ⟨hn, hiff⟩ := kd_inserted_props hins
  simp only at hn hiff
  have hroom := H.room
  have hlen := H.len
  have hsub : places ⊆ places' := by
    intro q hq; rw [hp']; split <;> simp [hq]
  have hin : ((kdKeyOf rl x).length, p) ∈ places' := by
    rcases hins with ⟨rfl, -, -⟩ | ⟨rfl, ⟨e, he, hek⟩, ht⟩
    · rw [hp']; simp
    · rw [hp']
      simp only [Bool.false_eq_true, ↓reduceIte]
      have : keyGet pidx' key.1.val key.2.1.val key.2.2.val ≠ none :=
        (hiff _ _ _).mpr (Or.inr ⟨rfl, rfl, rfl⟩)
      rw [ht] at this
      have := H.get _ _ _ this
      rwa [hkey.1, hkey.2.1] at this
  refine ⟨hw', by omega, ?_, fun a b c hg => ?_, fun m hm k hk => ?_, fun q hq => ?_,
    Lemma.Bytes.Inserted.slots_le hins hsa H.slots⟩
  · rw [hp']
    split
    · rw [List.length_append, List.length_singleton]; omega
    · omega
  · rcases (hiff a b c).mp hg with hg | ⟨h1, h2, -⟩
    · exact hsub (H.get a b c hg)
    · rw [← h1, ← h2, hkey.1, hkey.2.1]; exact hin
  · rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact hsub (H.mem m hm k hk)
    · rw [hx k hk]; exact hin
  · rw [hp'] at hq
    split at hq
    · rw [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact H.lt q hq
      · exact hpx
    · exact H.lt q hq

/-! ## The first loop of `keyed_index` -/

/-- The index after the rows below `i`: the groups of the kept rows below `i` (`KdIdxInv`), the
place of the range of each group (`spans`) and the places of the ranges (`KdPlacesOk`). -/
def KdLoopInv (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (rl : List (Instance × List Value)) (i : Nat) (kt : eval.table.KeyTable)
    (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (v1 : alloc.vec.Vec (Option Usize))
    (v2 : alloc.vec.Vec (Usize × Usize)) (kt1 : eval.table.KeyTable)
    (spans : alloc.vec.Vec (Option Usize)) : Prop :=
  ∃ ks, KdIdxInv nodes heap rl (kdKeptUpto rl i) (kdGs v.val) ks (v1.val.map (·.map (·.val))) kt ∧
    spans.val.map (·.map (·.val)) = ks.map kdSpanOf ∧
    KdPlacesOk rl (kdKeptUpto rl i) (v2.val.map kdPv) kt1 i

theorem kd_kept_of_shapes {rl : List (Instance × List Value)} {i : Nat} (hi : i < rl.length)
    (h : ∀ v ∈ kdKeyOf rl i, kdShapeOf v ≠ .never) : KdKept rl i := ⟨hi, h⟩

theorem kd_members_lt {gs : List (List Nat)} {K : List Nat} {n : Nat} (hp : gs.flatten.Perm K)
    (hK : ∀ m ∈ K, m < n) : ∀ l ∈ gs, ∀ m ∈ l, m < n :=
  fun l hl m hm => hK m (hp.subset (List.mem_flatten.mpr ⟨l, hl, hm⟩))

theorem kd_groups_le {gs : List (List Nat)} {K : List Nat} (hne : ∀ l ∈ gs, l ≠ [])
    (hp : gs.flatten.Perm K) : gs.length ≤ K.length := by
  have := kd_length_le_flatten hne
  rw [hp.length_eq] at this
  exact this

theorem kd_group_le {gs : List (List Nat)} {K : List Nat} (hp : gs.flatten.Perm K) (g : Nat) :
    (gs.getD g []).length ≤ K.length := by
  rw [← hp.length_eq]
  by_cases hg : g < gs.length
  · have := (List.sublist_flatten_of_mem (List.getElem_mem hg)).length_le
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg] using this
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : gs.length ≤ g)]

theorem kd_keptUpto_length (rl : List (Instance × List Value)) (i : Nat) :
    (kdKeptUpto rl i).length ≤ i := by
  unfold kdKeptUpto
  exact (List.length_filter_le _ _).trans (by simp)

theorem kd_gs_push (groups : alloc.vec.Vec (alloc.vec.Vec Usize)) (g : Usize)
    (hg : g.val < groups.val.length) (x : Usize) (v7 : alloc.vec.Vec Usize)
    (hv7 : v7.val = groups.val[g.val].val ++ [x]) :
    kdGs (groups.set g v7).val =
      (kdGs groups.val).set g.val ((kdGs groups.val).getD g.val [] ++ [x.val]) := by
  simp [kdGs, alloc.vec.Vec.set_val_eq, List.map_set, hv7, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hg]

/-- A kept row joins its group: the groups, chains and places of the rows below `i + 1`. -/
theorem kd_loopInv_join {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {i : Nat} {gs : List (List Nat)}
    {ks : List (Nat × Nat × Nat)} {nx : List (Option Nat)} {fs : eval.table.KeyTable}
    (H : KdIdxInv nodes heap rl (kdKeptUpto rl i) gs ks nx fs) (hkk : KdKept rl i)
    {κ : Nat × Nat × Nat} (hk : KdRowKey nodes heap rl i κ)
    {gs1 : List (List Nat)} {ks' : List (Nat × Nat × Nat)} {nx' : List (Option Nat)}
    {fs' : eval.table.KeyTable} {g : Nat} (hC : KdChainOk ks' nx' fs' gs1.length)
    (hg : ks'[g]? = some κ)
    (hcase : (gs1 = gs ∧ ks' = ks ∧
        KdSamePts (kdSpanAt (kdKeyOf rl i)) (kdKeyOf rl (kdFirst gs g)) (kdKeyOf rl i)) ∨
      (gs1 = gs ++ [[]] ∧ ks' = ks ++ [κ] ∧ g = gs.length)) :
    KdIdxInv nodes heap rl (kdKeptUpto rl (i + 1)) (gs1.set g (gs1.getD g [] ++ [i])) ks' nx' fs' := by
  rw [kd_keptUpto_pos hkk]
  exact kd_idxInv_add H hkk hk hC hg hcase

/-- The first loop of `keyed_index`: the groups of the kept rows. -/
theorem kd_index_rows_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (hlast : ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2) (hroom : rows.val.length + 2 ≤ Usize.max)
    (kt : eval.table.KeyTable) (hkt0 : kt.entries.val = []) (hwkt : WfKeyTable kt)
    (hks : kt.slots.val.length = 16) :
    eval.keyed.keyed_index_loop0 heap rows vs kt (alloc.vec.Vec.new _) (alloc.vec.Vec.new _)
      (alloc.vec.Vec.new _) kt (alloc.vec.Vec.new _) 0#usize ⦃ r =>
        KdLoopInv nodes heap rl rows.val.length r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1
          r.2.2.2.2.2 ⦄ := by
  have hn := kd_rowsRep_length hrows
  unfold eval.keyed.keyed_index_loop0
  apply loop.spec_decr_nat
    (measure := fun (s : eval.table.KeyTable × alloc.vec.Vec (alloc.vec.Vec Usize) ×
      alloc.vec.Vec (Option Usize) × alloc.vec.Vec (Usize × Usize) × eval.table.KeyTable ×
      alloc.vec.Vec (Option Usize) × Usize) => rows.val.length - s.2.2.2.2.2.2.val)
    (inv := fun s => s.2.2.2.2.2.2.val ≤ rows.val.length ∧
      KdLoopInv nodes heap rl s.2.2.2.2.2.2.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
        s.2.2.2.2.2.1)
  · rintro ⟨fs, groups, next, places, pidx, spans, i⟩ ⟨hi, ks, H, hsp, HP⟩
    simp only at hi H hsp HP ⊢
    unfold eval.keyed.keyed_index_loop0.body
    by_cases hlt : i < Slice.len rows
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < rows.val.length := by scalar_tac
      have hKi : ∀ m ∈ kdKeptUpto rl i.val, m < rows.val.length := by
        intro m hm; have := (kd_keptUpto_mem.mp hm).1; omega
      have hKl := kd_keptUpto_length rl i.val
      have hGl : (kdGs groups.val).length = groups.val.length := by simp [kdGs]
      have hgle := kd_groups_le H.ne H.perm
      have hkl := H.chain.len_ks
      have hnl : next.val.length = groups.val.length := by
        have := H.chain.len_next; simp only [List.length_map] at this; rw [this, hGl]
      have hspl : spans.val.length = ks.length := by
        simpa using congrArg List.length hsp
      step as ⟨r, hr⟩
      rw [hr]
      step with kd_key_of_rep rows vs rl hrows i.val hlt' as ⟨key, hkey⟩
      set kv := kdKeyOf rl i.val with hkv
      have hlk : kv.length = key.val.length := by simpa using hkey.length_eq.symm
      have hlast' : Lemma.Link.KeyRangeLast kv := by
        obtain ⟨I, ks0, hrl, -⟩ := kd_rowsRep_get hrows i.val hlt'
        have := hlast _ (List.mem_of_getElem? hrl)
        simpa [hkv, kdKeyOf, hrl] using this
      step with kd_check_range_last_spec heap key kv hkey hlast'
      step with kd_index_shapes_spec heap key kv hkey as ⟨ok1, ranges, hok, hrs⟩
      cases ok1 with
      | false =>
        have hnk : ¬ KdKept rl i.val := fun h => by
          have := hok.mpr h.2; cases this
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        step as ⟨i2, hi2⟩
        refine ⟨by omega, ⟨ks, ?_, hsp, ?_⟩, by omega⟩
        · rw [hi2, kd_keptUpto_neg hnk]; exact H
        · rw [hi2, kd_keptUpto_neg hnk]; exact kd_placesOk_succ HP
      | true =>
        have hkk : KdKept rl i.val := ⟨by omega, hok.mp rfl⟩
        have hrs' := hrs rfl
        have hle1 := kd_spans_le_one hlast'
        rw [← hrs'] at hle1
        simp only [List.length_map] at hle1
        simp only [↓reduceIte, alloc.vec.Vec.is_empty, bind_ok]
        have hrl1 : ranges.val.length ≤ 1 := hle1
        have hma : (decide (ranges.length = 0) || decide (ranges.len = 1#usize)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          rcases (by omega : ranges.val.length = 0 ∨ ranges.val.length = 1) with h0 | h1
          · left; simpa using h0
          · right; apply UScalar.eq_of_val_eq; simp [h1]
        step with massert_spec _ hma
        have hkept' : kdKeptUpto rl (i.val + 1) = kdKeptUpto rl i.val ++ [i.val] :=
          kd_keptUpto_pos hkk
        have hdr : (alloc.vec.Vec.deref ranges).val.map (·.val) =
            (List.range key.val.length).filter (kdSpanAt kv) := by
          rw [← hlk]; simpa using hrs'
        have hmem := kd_members_lt H.perm hKi
        have hroomg : (kdGs groups.val).length + 2 ≤ Usize.max := by omega
        by_cases hb : ranges.length = 0
        · simp only [hb, decide_true, ↓reduceIte]
          have hnil : (List.range kv.length).filter (kdSpanAt kv) = [] := by
            rw [← hrs']; simp [show ranges.val = [] from List.length_eq_zero_iff.mp hb]
          have htag := kd_tag_nil hnil
          step with kd_hash_points_spec heap key (alloc.vec.Vec.deref ranges) (kdSpanAt kv) nodes kv
            hkey hdr as ⟨h, hh⟩
          have hrk : KdRowKey nodes heap rl i.val (h.val, 0, 0) := ⟨kd_hashIs_of hkey hh, htag⟩
          step with kd_group_of_spec heap
            { firsts := fs, groups := groups, next := next, places := places, place_index := pidx }
            rows vs rl hrows (h, 0#usize, 0#usize) i hlt' (kdSpanAt kv) (alloc.vec.Vec.deref ranges)
            (by simpa using hrs') ks H.chain H.ne hmem hroomg
            as ⟨gi, hpl, hpi, ks', hC, hg, hcase⟩
          obtain ⟨g, index⟩ := gi
          simp only at hpl hpi hC hg hcase ⊢
          have hgl : g.val < index.groups.val.length := by
            have h1 := (List.getElem?_eq_some_iff.mp hg).1
            have h2 := hC.len_ks
            simp only [kdGs, List.length_map] at h2
            omega
          have hgK : ((kdGs index.groups.val).getD g.val []).length ≤ i.val := by
            rcases hcase with ⟨he, -, -⟩ | ⟨he, -, -⟩
            · rw [he]; have := kd_group_le H.perm g.val; omega
            · rw [he]
              by_cases hgg : g.val < (kdGs groups.val).length
              · rw [List.getD_append _ _ _ _ hgg]; have := kd_group_le H.perm g.val; omega
              · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (kdGs groups.val).length ≤ g.val)]
          step with alloc.vec.Vec.index_mut_usize_spec index.groups g hgl as ⟨pv, hv6, hback⟩
          obtain ⟨v6, back⟩ := pv
          simp only at hv6 hback ⊢
          have hv6l : v6.val.length < Usize.max := by
            have : ((kdGs index.groups.val).getD g.val []).length = v6.val.length := by
              simp [kdGs, hv6, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl]
            omega
          step as ⟨v7, hv7⟩
          have hgs := kd_gs_push index.groups g hgl i v7 (by rw [hv7, hv6])
          rcases hcase with ⟨he, hks, hsame⟩ | ⟨he, hks, hgn⟩
          · have hne : g ≠ spans.len := by
              intro hc
              have h1 := (List.getElem?_eq_some_iff.mp hg).1
              have : g.val = spans.val.length := by rw [hc]; simp
              rw [hks] at h1
              omega
            simp only [hne, ↓reduceIte, bind_ok]
            step as ⟨i2, hi2⟩
            rw [hback]
            refine ⟨by omega, ⟨ks', ?_, by rw [hks]; exact hsp, ?_⟩, by omega⟩
            · rw [hi2, hgs]
              exact kd_loopInv_join H hkk hrk hC hg (Or.inl ⟨he, hks, hsame⟩)
            · rw [hi2, kd_keptUpto_pos hkk, hpl, hpi]
              exact kd_placesOk_plain HP (fun p => by
                rcases htag with ⟨-, -, hall⟩ | ⟨p', -, -, -, hb, -⟩
                · exact hall p
                · omega)
          · have heq : g = spans.len := by
              apply UScalar.eq_of_val_eq; simp; omega
            simp only [heq, ↓reduceIte]
            have hsl : spans.val.length < Usize.max := by omega
            step as ⟨spans2, hspans2⟩
            step as ⟨i2, hi2⟩
            rw [hback]
            refine ⟨by omega, ⟨ks', ?_, ?_, ?_⟩, by omega⟩
            · rw [hi2, hgs]
              exact kd_loopInv_join H hkk hrk hC hg (Or.inr ⟨he, hks, hgn⟩)
            · rw [hspans2, hks]; simp [hsp, kdSpanOf, kdTv]
            · rw [hi2, kd_keptUpto_pos hkk, hpl, hpi]
              exact kd_placesOk_plain HP (fun p => by
                rcases htag with ⟨-, -, hall⟩ | ⟨p', -, -, -, hb, -⟩
                · exact hall p
                · omega)
        · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h1 : ranges.val.length = 1 := by
            have : ranges.val.length ≠ 0 := hb
            omega
          obtain ⟨p, hp⟩ : ∃ p, ranges.val = [p] := List.length_eq_one_iff.mp h1
          have hone : (List.range kv.length).filter (kdSpanAt kv) = [p.val] := by
            rw [← hrs', hp]; rfl
          have hpk : p.val < kv.length := by
            have : p.val ∈ (List.range kv.length).filter (kdSpanAt kv) := by rw [hone]; simp
            exact List.mem_range.mp (List.mem_filter.mp this).1
          step as ⟨p0, hp0⟩
          have hp0' : p = p0 := by rw [hp0]; simp [hp]
          subst hp0'
          step with kd_hash_points_spec heap key (alloc.vec.Vec.deref ranges) (kdSpanAt kv) nodes kv
            hkey hdr as ⟨h, hh⟩
          step as ⟨i3, hi3⟩
          have hv3 : ValueRep nodes heap i3.val kv[p.val] := by
            obtain ⟨_, hv⟩ := kd_forall₂_getElem hkey (j := p.val) (by simp; omega)
            simpa [hi3] using hv
          step with kd_kind_and_start_spec heap i3 kv[p.val] nodes hv3
            (hkk.2 _ (List.getElem_mem hpk)) as ⟨kst, w, s0, hw, hsc, hst, hkind⟩
          obtain ⟨kind, st⟩ := kst
          simp only at hw hkind ⊢
          step as ⟨i4, hi4⟩
          have htag := kd_tag_one hone (List.getElem?_eq_getElem hpk) hst
          have hrk : KdRowKey nodes heap rl i.val (kdTv (h, i4, kind)) := by
            simp only [kdTv, hi4, hkind]; exact ⟨kd_hashIs_of hkey hh, htag⟩
          step with kd_group_of_spec heap
            { firsts := fs, groups := groups, next := next, places := places, place_index := pidx }
            rows vs rl hrows (h, i4, kind) i hlt' (kdSpanAt kv) (alloc.vec.Vec.deref ranges)
            (by simpa using hrs') ks H.chain H.ne hmem hroomg
            as ⟨gi, hpl, hpi, ks', hC, hg, hcase⟩
          obtain ⟨g, index⟩ := gi
          simp only at hpl hpi hC hg hcase ⊢
          have hgl : g.val < index.groups.val.length := by
            have h1 := (List.getElem?_eq_some_iff.mp hg).1
            have h2 := hC.len_ks
            simp only [kdGs, List.length_map] at h2
            omega
          have hgK : ((kdGs index.groups.val).getD g.val []).length ≤ i.val := by
            rcases hcase with ⟨he, -, -⟩ | ⟨he, -, -⟩
            · rw [he]; have := kd_group_le H.perm g.val; omega
            · rw [he]
              by_cases hgg : g.val < (kdGs groups.val).length
              · rw [List.getD_append _ _ _ _ hgg]; have := kd_group_le H.perm g.val; omega
              · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (kdGs groups.val).length ≤ g.val)]
          step with alloc.vec.Vec.index_mut_usize_spec index.groups g hgl as ⟨pv, hv6, hback⟩
          obtain ⟨v6, back⟩ := pv
          simp only at hv6 hback ⊢
          have hv6l : v6.val.length < Usize.max := by
            have : ((kdGs index.groups.val).getD g.val []).length = v6.val.length := by
              simp [kdGs, hv6, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl]
            omega
          step as ⟨v7, hv7⟩
          have hgs := kd_gs_push index.groups g hgl i v7 (by rw [hv7, hv6])
          have hroomp : index.place_index.entries.val.length + 2 ≤ Usize.max := by
            rw [hpi]; have := HP.room; omega
          have hwp : WfKeyTable index.place_index := by rw [hpi]; exact HP.wf
          have hplen : index.places.val.length < Usize.max := by
            rw [hpl]; have := HP.len; simp at this; omega
          have hx : ∀ k, kdSpanAt kv k = true → k = p.val := by
            intro k hk
            have : k ∈ (List.range kv.length).filter (kdSpanAt kv) :=
              List.mem_filter.mpr ⟨List.mem_range.mpr (kd_spanAt_lt hk), hk⟩
            rw [hone, List.mem_singleton] at this; exact this
          have hpk : p.val < kv.length := by
            have : p.val ∈ (List.range kv.length).filter (kdSpanAt kv) := by rw [hone]; simp
            exact List.mem_range.mp (List.mem_filter.mp this).1
          have hkey3 : (Slice.len key, p, 0#usize).1.val = kv.length ∧
              (Slice.len key, p, 0#usize).2.1.val = p.val ∧ (Slice.len key, p, 0#usize).2.2.val = 0 := by
            simp [hlk]
          rcases hcase with ⟨he, hks, hsame⟩ | ⟨he, hks, hgn⟩
          · have hne : g ≠ spans.len := by
              intro hc
              have h1 := (List.getElem?_eq_some_iff.mp hg).1
              have : g.val = spans.val.length := by rw [hc]; simp
              rw [hks] at h1
              omega
            simp only [hne, ↓reduceIte, bind_ok]
            step with Lemma.Bytes.insert_slots_spec index.place_index (Slice.len key, p, 0#usize)
              0#usize hwp (fun _ => by omega) as ⟨q, hins, hw2, hsa2⟩
            obtain ⟨added, pidx2⟩ := q
            simp only at hins hw2 hsa2 ⊢
            cases added with
            | true =>
              simp only [uncurry_apply_pair, ↓reduceIte]
              step as ⟨places2, hplaces2⟩
              step as ⟨i2, hi2⟩
              rw [hback]
              refine ⟨by omega, ⟨ks', ?_, by rw [hks]; exact hsp, ?_⟩, by omega⟩
              · rw [hi2, hgs]
                exact kd_loopInv_join H hkk hrk hC hg (Or.inl ⟨he, hks, hsame⟩)
              · rw [hi2, kd_keptUpto_pos hkk]
                refine kd_placesOk_span (hpl ▸ HP) hx hpk hkey3 (hpi ▸ hins) (hpi ▸ hsa2) hw2 ?_
                simp [hplaces2, kdPv]; exact hlk.symm
            | false =>
              simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok]
              step as ⟨i2, hi2⟩
              rw [hback]
              refine ⟨by omega, ⟨ks', ?_, by rw [hks]; exact hsp, ?_⟩, by omega⟩
              · rw [hi2, hgs]
                exact kd_loopInv_join H hkk hrk hC hg (Or.inl ⟨he, hks, hsame⟩)
              · rw [hi2, kd_keptUpto_pos hkk]
                refine kd_placesOk_span (hpl ▸ HP) hx hpk hkey3 (hpi ▸ hins) (hpi ▸ hsa2) hw2 ?_
                simp [hpl]
          · have heq : g = spans.len := by
              apply UScalar.eq_of_val_eq; simp; omega
            simp only [heq, ↓reduceIte]
            have hsl : spans.val.length < Usize.max := by omega
            step as ⟨spans2, hspans2⟩
            step with Lemma.Bytes.insert_slots_spec index.place_index (Slice.len key, p, 0#usize)
              0#usize hwp (fun _ => by omega) as ⟨q, hins, hw2, hsa2⟩
            obtain ⟨added, pidx2⟩ := q
            simp only at hins hw2 hsa2 ⊢
            have hsp2 : spans2.val.map (·.map (·.val)) = ks'.map kdSpanOf := by
              rw [hspans2, hks]; simp [hsp, kdSpanOf, kdTv, hi4]
            cases added with
            | true =>
              simp only [uncurry_apply_pair, ↓reduceIte]
              step as ⟨places2, hplaces2⟩
              step as ⟨i2, hi2⟩
              rw [hback]
              refine ⟨by omega, ⟨ks', ?_, hsp2, ?_⟩, by omega⟩
              · rw [hi2, hgs]
                exact kd_loopInv_join H hkk hrk hC hg (Or.inr ⟨he, hks, hgn⟩)
              · rw [hi2, kd_keptUpto_pos hkk]
                refine kd_placesOk_span (hpl ▸ HP) hx hpk hkey3 (hpi ▸ hins) (hpi ▸ hsa2) hw2 ?_
                simp [hplaces2, kdPv]; exact hlk.symm
            | false =>
              simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok]
              step as ⟨i2, hi2⟩
              rw [hback]
              refine ⟨by omega, ⟨ks', ?_, hsp2, ?_⟩, by omega⟩
              · rw [hi2, hgs]
                exact kd_loopInv_join H hkk hrk hC hg (Or.inr ⟨he, hks, hgn⟩)
              · rw [hi2, kd_keptUpto_pos hkk]
                refine kd_placesOk_span (hpl ▸ HP) hx hpk hkey3 (hpi ▸ hins) (hpi ▸ hsa2) hw2 ?_
                simp [hpl]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = rows.val.length := by scalar_tac
      rw [this] at H HP
      exact ⟨ks, H, hsp, HP⟩
  · refine ⟨by simp, [], ?_, by simp [alloc.vec.Vec.new], ?_⟩
    · simpa [kdKeptUpto, kdGs, alloc.vec.Vec.new] using
        kd_idxInv_init nodes heap rl kt hkt0 hwkt (by omega)
    · refine ⟨hwkt, by simp [hkt0], by simp [alloc.vec.Vec.new], fun a b c h => ?_, by simp [kdKeptUpto],
        by simp [alloc.vec.Vec.new], by rw [hks, hkt0]; simp⟩
      simp [keyGet, hkt0] at h


/-! ## The second loop of `keyed_index`: the rows of a group with a range, by start -/

/-- The rows of `l` are in the order of the starts of their parts at `p`. -/
def KdSortedBy (rl : List (Instance × List Value)) (p : Nat) (l : List Nat) : Prop :=
  ∀ (x y : Nat) (hxy : x < y) (hy : y < l.length),
    Sc.cmp (kdSt rl p l[x]) (kdSt rl p l[y]) ≠ some .gt

/-- The starts of the parts at `p` of the members of a group. -/
theorem kd_index_starts_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl) (members : alloc.vec.Vec Usize)
    (p : Usize) (hms : ∀ m ∈ members.val, KdRowAt rows rl p.val m.val) :
    eval.keyed.keyed_index_loop1_loop0 heap rows vs p members (alloc.vec.Vec.new Usize) 0#usize
      ⦃ starts => ∃ xs, List.Forall₂ (ValueRep nodes heap) (starts.val.map (·.val)) xs ∧
        xs.length = members.val.length ∧ ∀ (j : Nat) (hj : j < xs.length)
          (hj' : j < members.val.length),
          scOf xs[j] = kdStart (kdShapeOf (kdPart rl p.val members.val[j].val)) ⦄ := by
  unfold eval.keyed.keyed_index_loop1_loop0
  have hmax := members.property
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec Usize × Usize) => members.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ members.val.length ∧ s.1.val.length = s.2.val ∧
      ∃ xs, List.Forall₂ (ValueRep nodes heap) (s.1.val.map (·.val)) xs ∧
        xs.length = s.2.val ∧ ∀ (j : Nat) (hj : j < xs.length) (hj' : j < members.val.length),
          scOf xs[j] = kdStart (kdShapeOf (kdPart rl p.val members.val[j].val)))
  · rintro ⟨starts, i⟩ ⟨hi, hl, xs, hxs, hxl, hxv⟩
    unfold eval.keyed.keyed_index_loop1_loop0.body
    simp only at hi hl hxl hxv hxs
    by_cases hlt : i < alloc.vec.Vec.len members
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < members.val.length := by scalar_tac
      obtain ⟨hm1, hm2, hm3⟩ := hms _ (List.getElem_mem hlt')
      step as ⟨m, hm⟩
      rw [hm]
      step as ⟨row, hrow⟩
      rw [hrow]
      step with kd_key_of_rep rows vs rl hrows members.val[i.val].val hm1 as ⟨s, hs⟩
      step with kd_part_rep hs p hm2 as ⟨c, hc⟩
      step with kd_kind_and_start_spec heap c _ nodes hc hm3 as ⟨kk, i4, wv, sc, hw, hsc, hst, hkk⟩
      have hsl : starts.val.length < Usize.max := by omega
      step as ⟨starts1, hstarts1⟩
      step as ⟨i5, hi5⟩
      refine ⟨by omega, by simp [hstarts1]; omega, ⟨xs ++ [wv], ?_, by simp; omega, ?_⟩, by omega⟩
      · rw [hstarts1]
        simp only [List.map_append, List.map_cons, List.map_nil]
        exact List.rel_append hxs (.cons hw .nil)
      · intro j hj hj'
        simp only [List.length_append, List.length_singleton] at hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · rw [List.getElem_append_left hj]; exact hxv j hj hj'
        · subst hj
          rw [List.getElem_append_right (by omega)]
          simp only [hxl, Nat.sub_self, List.getElem_cons_zero, hsc, hst]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = members.val.length := by scalar_tac
      exact ⟨xs, hxs, by omega, hxv⟩
  · exact ⟨by simp, by simp [alloc.vec.Vec.new], [], by simp [alloc.vec.Vec.new], rfl,
      fun j hj => absurd hj (by simp)⟩

/-- The members in the order `order`. -/
theorem kd_index_order_spec (members order : alloc.vec.Vec Usize)
    (ho : ∀ o ∈ order.val, o.val < members.val.length) :
    eval.keyed.keyed_index_loop1_loop1 members order (alloc.vec.Vec.new Usize) 0#usize
      ⦃ sorted => sorted.val = order.val.map (fun o => members.val.getD o.val 0#usize) ⦄ := by
  unfold eval.keyed.keyed_index_loop1_loop1
  have hmax := order.property
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec Usize × Usize) => order.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ order.val.length ∧
      s.1.val = (order.val.take s.2.val).map (fun o => members.val.getD o.val 0#usize))
  · rintro ⟨sorted, m⟩ ⟨hm, hs⟩
    unfold eval.keyed.keyed_index_loop1_loop1.body
    simp only at hm hs ⊢
    by_cases hlt : m < alloc.vec.Vec.len order
    · simp only [hlt, ↓reduceIte]
      have hlt' : m.val < order.val.length := by scalar_tac
      have hol := ho _ (List.getElem_mem hlt')
      step as ⟨o, hov⟩
      have hol' : o.val < members.val.length := by rw [hov]; exact hol
      step as ⟨x, hx⟩
      have hsl : sorted.val.length < Usize.max := by
        rw [hs]; simp; omega
      step as ⟨sorted1, hsorted1⟩
      step as ⟨m1, hm1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hsorted1, hs, hm1]
      simp only [List.take_add_one, List.getElem?_eq_getElem hlt', Option.toList_some,
        List.map_append, List.map_cons, List.map_nil]
      congr 2
      simp [hx, hov, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hol]
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : m.val = order.val.length := by scalar_tac
      rw [hs, this, List.take_length]
  · exact ⟨by simp, by simp [alloc.vec.Vec.new]⟩

/-- The rows of a group with the range at `p`, sorted by the positions `order` of their starts
`xs`: a permutation of the rows, in the order of their starts. -/
theorem kd_sort_props (rl : List (Instance × List Value)) (p : Nat)
    (members order sorted : alloc.vec.Vec Usize) (xs : List Value)
    (hxl : xs.length = members.val.length)
    (hxv' : ∀ (j : Nat) (hj : j < xs.length) (hj' : j < members.val.length),
      scOf xs[j] = some (kdSt rl p members.val[j].val))
    (hperm : (order.val.map (·.val)).Perm (List.range xs.length))
    (hsorted : (order.val.map (·.val)).Pairwise (Merge.SB (Merge.notAfter false xs)))
    (ho : ∀ o ∈ order.val, o.val < members.val.length)
    (hs : sorted.val = order.val.map (fun o => members.val.getD o.val 0#usize)) :
    (sorted.val.map (·.val)).Perm (members.val.map (·.val)) ∧
      KdSortedBy rl p (sorted.val.map (·.val)) := by
  have hsv : sorted.val.map (·.val) =
      (order.val.map (·.val)).map (fun o => (members.val.map (·.val)).getD o 0) := by
    rw [hs]
    simp only [List.map_map]
    apply List.map_congr_left
    intro o hoo
    have := ho o hoo
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  refine ⟨?_, fun x y hxy hy => ?_⟩
  · have hm : (List.range members.val.length).map (fun o => (members.val.map (·.val)).getD o 0) =
        members.val.map (·.val) := by
      apply List.ext_getElem (by simp)
      intro n h1 h2
      have hn : n < members.val.length := by simpa using h1
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    have hp1 := hperm.map (fun o => (members.val.map (·.val)).getD o 0)
    rw [hxl, hm] at hp1
    rw [hsv]; exact hp1
  · have hy' : y < (order.val.map (·.val)).length := by
      have := congrArg List.length hsv; simp at this hy ⊢; omega
    have hx : x < (order.val.map (·.val)).length := by omega
    have hsb := List.pairwise_iff_getElem.mp hsorted x y hx hy' hxy
    have hna := hsb.1
    have hox : (order.val.map (·.val))[x] < xs.length :=
      List.mem_range.mp (hperm.subset (List.getElem_mem hx))
    have hoy : (order.val.map (·.val))[y] < xs.length :=
      List.mem_range.mp (hperm.subset (List.getElem_mem hy'))
    simp only [Merge.notAfter, Merge.goesAfter, Bool.false_eq_true, ↓reduceIte,
      Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq,
      Merge.keyAt_eq hox, Merge.keyAt_eq hoy] at hna
    have h1 := hxv' _ hox (by omega)
    have h2 := hxv' _ hoy (by omega)
    unfold opCmp at hna
    rw [h1, h2] at hna
    have ex : (sorted.val.map (·.val))[x] = members.val[(order.val.map (·.val))[x]].val := by
      simp only [hsv, List.getElem_map, List.getD_eq_getElem?_getD]
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simp at hox; omega)]
      simp
    have ey : (sorted.val.map (·.val))[y] = members.val[(order.val.map (·.val))[y]].val := by
      simp only [hsv, List.getElem_map, List.getD_eq_getElem?_getD]
      rw [List.getElem?_map, List.getElem?_eq_getElem (by simp at hoy; omega)]
      simp
    rw [ex, ey]
    simpa using hna


/-- A row of a group with a range at `p` has a part at `p` that is a range, of the kind of the
group. -/
theorem kd_rowAt_of_key {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (rows : Slice eval.heap.Row) {rl : List (Instance × List Value)} {m p : Nat}
    {κ : Nat × Nat × Nat} (hk : KdRowKey nodes heap rl m κ) (hp : kdSpanOf κ = some p)
    (hm : m < rows.val.length) : KdRowAt rows rl p m ∧ scKind (kdSt rl p m) = κ.2.2 := by
  unfold kdSpanOf at hp
  split at hp
  · cases hp
  · rename_i hne
    simp only [Option.some.injEq] at hp
    rcases hk.2 with ⟨hb, -, -⟩ | ⟨p', v, l, hi, hb, hv, hs, hc, -⟩
    · exact absurd hb hne
    · have hpp : p' = p := by omega
      subst hpp
      have hpart : kdPart rl p' m = v := by
        simp [kdPart, List.getD_eq_getElem?_getD, hv]
      have hlt : p' < (kdKeyOf rl m).length := (List.getElem?_eq_some_iff.mp hv).1
      refine ⟨⟨hm, hlt, by rw [hpart, hs]; simp⟩, ?_⟩
      simp [kdSt, hpart, hs, kdStart, hc]

theorem kd_gs_set (v : alloc.vec.Vec (alloc.vec.Vec Usize)) (g : Usize) (x : alloc.vec.Vec Usize)
    (g' : Nat) :
    (kdGs (v.set g x).val).getD g' [] =
      if g' = g.val ∧ g.val < v.val.length then x.val.map (·.val) else (kdGs v.val).getD g' [] := by
  unfold kdGs
  rw [alloc.vec.Vec.set_val_eq, List.map_set]
  by_cases h : g' = g.val ∧ g.val < v.val.length
  · obtain ⟨rfl, hl⟩ := h
    simp [List.getD_eq_getElem?_getD, hl]
  · simp only [h, ↓reduceIte]
    by_cases hg : g' = g.val
    · have hl : ¬ g.val < v.val.length := fun hl => h ⟨hg, hl⟩
      rw [List.set_eq_of_length_le (by simp; omega)]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hg)]

theorem kd_gs_getD_eq {v w : alloc.vec.Vec (alloc.vec.Vec Usize)} {g : Nat}
    (h : v.val[g]? = w.val[g]?) : (kdGs v.val).getD g [] = (kdGs w.val).getD g [] := by
  simp [kdGs, List.getD_eq_getElem?_getD, h]

/-- The second loop of `keyed_index`: the rows of every group with a range, in the order of the
starts of their ranges. -/
theorem kd_index_sort_loop_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (v0 : alloc.vec.Vec (alloc.vec.Vec Usize)) (spans : alloc.vec.Vec (Option Usize))
    (ks : List (Nat × Nat × Nat)) (hsp : spans.val.map (·.map (·.val)) = ks.map kdSpanOf)
    (hkl : ks.length = v0.val.length)
    (hkey : ∀ (g : Nat) (hg : g < ks.length), ∀ m ∈ (kdGs v0.val).getD g [],
      KdRowKey nodes heap rl m ks[g])
    (hmem : ∀ l ∈ kdGs v0.val, ∀ m ∈ l, m < rows.val.length) :
    eval.keyed.keyed_index_loop1 heap rows vs v0 spans 0#usize ⦃ v =>
      v.val.length = v0.val.length ∧
      (∀ g, ((kdGs v.val).getD g []).Perm ((kdGs v0.val).getD g [])) ∧
      ∀ (g : Nat) (hg : g < ks.length) (p : Nat), kdSpanOf ks[g] = some p →
        KdSortedBy rl p ((kdGs v.val).getD g []) ⦄ := by
  have hspl : spans.val.length = ks.length := by simpa using congrArg List.length hsp
  unfold eval.keyed.keyed_index_loop1
  apply loop.spec_decr_nat
    (measure := fun (s : alloc.vec.Vec (alloc.vec.Vec Usize) × Usize) => v0.val.length - s.2.val)
    (inv := fun s => s.2.val ≤ v0.val.length ∧ s.1.val.length = v0.val.length ∧
      (∀ g', s.2.val ≤ g' → s.1.val[g']? = v0.val[g']?) ∧
      ∀ g' < s.2.val, ((kdGs s.1.val).getD g' []).Perm ((kdGs v0.val).getD g' []) ∧
        ∀ (hg : g' < ks.length) (p : Nat), kdSpanOf ks[g'] = some p →
          KdSortedBy rl p ((kdGs s.1.val).getD g' []))
  · rintro ⟨v, g⟩ ⟨hg, hvl, hrest, hdone⟩
    simp only at hg hvl hrest hdone
    unfold eval.keyed.keyed_index_loop1.body
    by_cases hlt : g < alloc.vec.Vec.len v
    · simp only [hlt, ↓reduceIte]
      have hlt' : g.val < v.val.length := by scalar_tac
      have hgk : g.val < ks.length := by omega
      step as ⟨o, ho⟩
      have hom : o.map (·.val) = kdSpanOf ks[g.val] := by
        have := congrArg (·[g.val]?) hsp
        simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : g.val < spans.val.length),
          List.getElem?_eq_getElem hgk, Option.map_some, Option.some.injEq] at this
        rw [ho]; exact this
      have hvg : v.val[g.val]? = v0.val[g.val]? := hrest g.val (le_refl _)
      cases o with
      | none =>
        simp only
        step as ⟨g1, hg1⟩
        refine ⟨by omega, hvl, fun g' hg' => hrest g' (by omega), fun g' hg' => ?_, by omega⟩
        by_cases hgg : g' < g.val
        · exact hdone g' hgg
        · have : g' = g.val := by omega
          subst this
          rw [kd_gs_getD_eq hvg]
          refine ⟨List.Perm.refl _, fun _ p hp => ?_⟩
          rw [← hom] at hp; cases hp
      | some p =>
        simp only
        have hp : kdSpanOf ks[g.val] = some p.val := by rw [← hom]; rfl
        step as ⟨members, hmembers⟩
        have hmv : members.val.map (·.val) = (kdGs v0.val).getD g.val [] := by
          rw [← kd_gs_getD_eq hvg]
          simp [kdGs, hmembers, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']
        have hgl0 : g.val < (kdGs v0.val).length := by simp [kdGs]; omega
        have hmm : ∀ m ∈ members.val, m.val ∈ (kdGs v0.val).getD g.val [] := by
          intro m hm; rw [← hmv]; exact List.mem_map_of_mem hm
        have hlt0 : ∀ m ∈ members.val, m.val < rows.val.length := by
          intro m hm
          have h1 := hmm m hm
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgl0, Option.getD_some] at h1
          exact hmem _ (List.getElem_mem hgl0) _ h1
        have hra : ∀ m ∈ members.val, KdRowAt rows rl p.val m.val ∧
            scKind (kdSt rl p.val m.val) = ks[g.val].2.2 :=
          fun m hm => kd_rowAt_of_key rows (hkey g.val hgk m.val (hmm m hm)) hp (hlt0 m hm)
        step with kd_index_starts_spec heap rows vs rl hrows members p (fun m hm => (hra m hm).1)
          as ⟨starts, xs, hxs, hxl, hxv⟩
        have hxv' : ∀ (j : Nat) (hj : j < xs.length) (hj' : j < members.val.length),
            scOf xs[j] = some (kdSt rl p.val members.val[j].val) := by
          intro j hj hj'
          rw [hxv j hj hj', kd_start_st (hra _ (List.getElem_mem hj')).1.2.2]
        have hone : Merge.OneKind xs := by
          refine ⟨ks[g.val].2.2, fun x hx => ?_⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          rw [kd_kindOf_eq, hxv' j hj (by omega)]
          simp [(hra _ (List.getElem_mem (by omega : j < members.val.length))).2]
        have hvs : ValuesRep nodes heap (alloc.vec.Vec.deref starts) xs := by
          unfold ValuesRep; simpa [alloc.vec.Vec.deref] using hxs
        step with Merge.sorted_positions_oneKind_spec heap nodes false _ xs hvs hone as
          ⟨order, hperm, hsorted⟩
        have ho' : ∀ o ∈ order.val, o.val < members.val.length := by
          intro o hoo
          have := List.mem_range.mp (hperm.subset (List.mem_map_of_mem (f := (·.val)) hoo))
          omega
        step with kd_index_order_spec members order ho' as ⟨sorted, hs⟩
        obtain ⟨hP, hS⟩ := kd_sort_props rl p.val members order sorted xs hxl hxv' hperm hsorted
          ho' hs
        step with alloc.vec.Vec.index_mut_usize_spec v g hlt' as ⟨w, back, hv, hback⟩
        step as ⟨g1, hg1⟩
        rw [hback]
        refine ⟨by omega, by simp [alloc.vec.Vec.set_val_eq, hvl], fun g' hg' => ?_,
          fun g' hg' => ?_, by omega⟩
        · have hne : g' ≠ g.val := by omega
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (Ne.symm hne)]
          exact hrest g' (by omega)
        · rw [kd_gs_set]
          by_cases hgg : g' = g.val
          · subst hgg
            simp only [hlt', and_self, ↓reduceIte]
            refine ⟨by rw [← hmv]; exact hP, fun _ p' hp' => ?_⟩
            rw [hp] at hp'
            cases hp'
            exact hS
          · simp only [hgg, false_and, ↓reduceIte]
            exact hdone g' (by omega)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : g.val = v0.val.length := by scalar_tac
      refine ⟨hvl, fun g' => ?_, fun g' hg' p hp => (hdone g' (by omega)).2 hg' p hp⟩
      by_cases hgg : g' < g.val
      · exact (hdone g' hgg).1
      · rw [kd_gs_getD_eq (hrest g' (by omega))]
  · exact ⟨by simp, rfl, fun g' _ => rfl, fun g' hg' => absurd hg' (by simp)⟩

/-! ## `keyed_index` -/

theorem kd_flatten_perm {gs gs' : List (List Nat)} (hl : gs'.length = gs.length)
    (hp : ∀ g, (gs'.getD g []).Perm (gs.getD g [])) : gs'.flatten.Perm gs.flatten := by
  induction gs generalizing gs' with
  | nil =>
    have : gs' = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst this; exact List.Perm.refl _
  | cons l gs ih =>
    cases gs' with
    | nil => simp at hl
    | cons l' gs' =>
      simp only [List.flatten_cons]
      refine List.Perm.append (by simpa using hp 0) (ih (by simpa using hl) (fun g => ?_))
      simpa using hp (g + 1)

/-- Groups with the same rows in another order keep `KdIdxInv`. -/
theorem kd_idxInv_perm {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rl : List (Instance × List Value)} {K : List Nat} {gs gs' : List (List Nat)}
    {ks : List (Nat × Nat × Nat)} {nx : List (Option Nat)} {firsts : eval.table.KeyTable}
    (H : KdIdxInv nodes heap rl K gs ks nx firsts) (hl : gs'.length = gs.length)
    (hp : ∀ g, (gs'.getD g []).Perm (gs.getD g [])) :
    KdIdxInv nodes heap rl K gs' ks nx firsts := by
  refine ⟨hl ▸ H.chain, fun l hl' => ?_, (kd_flatten_perm hl hp).trans H.perm,
    fun g hg m hm => H.key g hg m ((hp g).subset hm),
    fun g m hm m' hm' => H.same g m ((hp g).subset hm) m' ((hp g).subset hm')⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl'
  have hpj := hp j
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l := gs) (by omega : j < gs.length),
    Option.getD_some] at hpj
  intro h0
  rw [h0] at hpj
  exact H.ne _ (List.getElem_mem (show j < gs.length by omega)) (List.nil_perm.mp hpj)

/-- The index of `keyed_index`: the groups of the kept rows (`KdIdxInv`), the rows of a group
with a range in the order of the starts of their ranges, and the places of the ranges. -/
def KdIdx (nodes : List ir.program.Node) (heap : eval.heap.Heap) (n : Nat)
    (rl : List (Instance × List Value)) (L : eval.keyed.KeyedIndex) : Prop :=
  ∃ ks, KdIdxInv nodes heap rl (kdKeptUpto rl n) (kdGs L.groups.val) ks
      (L.next.val.map (·.map (·.val))) L.firsts ∧
    (∀ (g : Nat) (hg : g < ks.length) (p : Nat), kdSpanOf ks[g] = some p →
      KdSortedBy rl p ((kdGs L.groups.val).getD g [])) ∧
    KdPlacesOk rl (kdKeptUpto rl n) (L.places.val.map kdPv) L.place_index n

/-- `keyed_index` of the rows of a table whose keys have a range only at their last place. -/
theorem kd_keyed_index_spec (heap : eval.heap.Heap) {nodes : List ir.program.Node}
    (rows : Slice eval.heap.Row) (vs : Slice Usize) (rl : List (Instance × List Value))
    (hrows : RowsRep nodes heap (vs.val.map (·.val)) rows.val rl)
    (hlast : ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2) (hroom : rows.val.length + 2 ≤ Usize.max) :
    eval.keyed.keyed_index heap rows vs ⦃ L => KdIdx nodes heap rows.val.length rl L ⦄ := by
  unfold eval.keyed.keyed_index
  step with Lemma.Bytes.table_new_slots_spec as ⟨kt, hkt0, hwkt, hks⟩
  step with kd_index_rows_spec heap rows vs rl hrows hlast hroom kt hkt0 hwkt hks as
    ⟨kt1, v, v1, v2, kt2, spans, hinv⟩
  obtain ⟨ks, H, hsp, HP⟩ := hinv
  have hkl : ks.length = v.val.length := by
    have := H.chain.len_ks; simpa [kdGs] using this
  have hKn : ∀ m ∈ kdKeptUpto rl rows.val.length, m < rows.val.length :=
    fun m hm => (kd_keptUpto_mem.mp hm).1
  step with kd_index_sort_loop_spec heap rows vs rl hrows v spans ks hsp hkl
    (fun g hg m hm => by have := H.key g hg m hm; simpa [kdGs] using this)
    (kd_members_lt H.perm hKn) as ⟨v3, hl3, hp3, hs3⟩
  have hl3' : (kdGs v3.val).length = (kdGs v.val).length := by simp [kdGs, hl3]
  exact ⟨ks, kd_idxInv_perm H hl3' hp3, hs3, HP⟩

/-- The index of `keyed_index` of `n` rows is sized by the rows: its groups partition the kept
rows below `n` (`KdIdxInv.perm`), each group non-empty, the chains have a link per group, the
first groups of the keys at most one entry per group (`KdChainOk.room`), and the places of the
ranges at most one per row (`KdPlacesOk`). -/
theorem KdIdx.sized {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {n : Nat} {rl : List (Instance × List Value)} {L : eval.keyed.KeyedIndex}
    (h : KdIdx nodes heap n rl L) : KeyedIndexSized L n := by
  obtain ⟨ks, H, -, HP⟩ := h
  have hK := kd_keptUpto_length rl n
  have hGl : (kdGs L.groups.val).length = L.groups.val.length := by simp [kdGs]
  have hgle := kd_groups_le H.ne H.perm
  have hnl : L.next.val.length = L.groups.val.length := by
    have := H.chain.len_next
    simp only [List.length_map] at this
    rw [this, hGl]
  have hfr := H.chain.room
  have hpl : L.places.val.length ≤ n := by
    have := HP.len
    simpa using this
  refine ⟨by omega, fun g hg => ?_, by omega, hpl, by omega, H.chain.slots, HP.room, HP.slots⟩
  have hm : g.val.map (·.val) ∈ kdGs L.groups.val := List.mem_map_of_mem hg
  have hsub := (List.sublist_flatten_of_mem hm).length_le
  rw [H.perm.length_eq, List.length_map] at hsub
  omega

end Lemma.Proofs
