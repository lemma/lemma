module
public import Proofs.Table.Insert

/-! What is held for paths (`paths::PathIndex`): the index holds the paths `ps`, each for the number
`0`, with its position in `ps` (`IxRep`). `get` finds the position of a path that is held, `insert`
holds one more path after the others. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.PathsSpec

open Lemma.Link Lemma.Link.TableSpec

/-- The index holds the paths `ps`, each with its position in `ps`. -/
def IxRep (ix : eval.paths.PathIndex) (ps : List Usize) : Prop :=
  match ix.table with
  | none => ps = []
  | some t => WfKeyTable t ∧
      t.entries.val.map (·.key) = ps.map (fun p => (p, 0#usize, 0#usize)) ∧
      ∀ (i : Nat) (e : eval.table.KeyEntry), t.entries.val[i]? = some e → e.value.val = i

theorem ix_new : eval.paths.PathIndex.new ⦃ ix => IxRep ix [] ⦄ := by
  unfold eval.paths.PathIndex.new
  simp [IxRep]

theorem IxRep.nodup {ix : eval.paths.PathIndex} {ps : List Usize} (h : IxRep ix ps) :
    ps.Nodup := by
  unfold IxRep at h
  split at h
  · subst h; exact List.nodup_nil
  · rename_i t _
    obtain ⟨hw, hk, -⟩ := h
    have hn := hw.1
    have e : (t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)) =
        ps.map (fun p => (p.val, 0, 0)) := by
      have := congrArg (List.map fun k : Usize × Usize × Usize => (k.1.val, k.2.1.val, k.2.2.val)) hk
      simpa [List.map_map, Function.comp_def] using this
    rw [e] at hn
    exact List.Nodup.of_map _ hn

/-- `get` gives the position of a path that is held, and none of one that is not. -/
theorem ix_get {ix : eval.paths.PathIndex} {ps : List Usize} (h : IxRep ix ps) (p : Usize) :
    eval.paths.PathIndex.get ix p 0#usize ⦃ r => match r with
      | none => p ∉ ps
      | some i => ps[i.val]? = some p ⦄ := by
  unfold eval.paths.PathIndex.get
  unfold IxRep at h
  split at h
  · rename_i heq
    rw [heq]
    subst h
    simp
  · rename_i t heq
    rw [heq]
    obtain ⟨hw, hk, hv⟩ := h
    refine spec_mono (get_spec t (p, 0#usize, 0#usize) hw) ?_
    intro r hr
    rw [keyGet_eq] at hr
    replace hr : r.map (·.val) = (t.entries.val.find? (keyIs p.val 0 0)).map (·.value.val) := hr
    have hlen : t.entries.val.length = ps.length := by
      have := congrArg List.length hk; simpa using this
    have hkey : ∀ (i : Nat) (e : eval.table.KeyEntry), t.entries.val[i]? = some e → ∃ q, ps[i]? = some q ∧
        e.key = (q, 0#usize, 0#usize) := by
      intro i e he
      have := congrArg (fun l => l[i]?) hk
      simp only [List.getElem?_map, he, Option.map_some] at this
      cases hq : ps[i]? with
      | none => rw [hq] at this; simp at this
      | some q => rw [hq] at this; exact ⟨q, rfl, by simpa using this⟩
    cases hf : t.entries.val.find? (keyIs p.val 0 0) with
    | none =>
      rw [hf] at hr
      have hr' : r = none := by simpa using hr
      subst hr'
      simp only
      intro hp
      obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
      have hi' : i < t.entries.val.length := by omega
      obtain ⟨q, hq, hek⟩ := hkey i _ (List.getElem?_eq_getElem hi')
      rw [List.getElem?_eq_getElem hi, hpi] at hq
      obtain rfl := Option.some.inj hq
      have := List.find?_eq_none.mp hf _ (List.getElem_mem hi')
      exact this ((keyIs_iff (p, 0#usize, 0#usize) _).mpr hek)
    | some e =>
      rw [hf] at hr
      have hek : e.key = (p, 0#usize, 0#usize) :=
        (keyIs_iff (p, 0#usize, 0#usize) e).mp (List.find?_some hf)
      obtain ⟨i, hi, hei⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
      have hei' : t.entries.val[i]? = some e := by rw [List.getElem?_eq_getElem hi, hei]
      obtain ⟨q, hq, hek'⟩ := hkey i e hei'
      rw [hek] at hek'
      have hpq : p = q := by simpa using hek'
      subst hpq
      have hval := hv i e hei'
      cases r with
      | none => simp at hr
      | some x =>
        simp only [Option.map_some, Option.some.injEq] at hr
        simp only
        rw [hr, hval]
        exact hq

/-- `insert` holds one more path, after the others, with the number of paths held before. -/
theorem ix_insert {ix : eval.paths.PathIndex} {ps : List Usize} (h : IxRep ix ps) (p v : Usize)
    (hp : p ∉ ps) (hroom : ps.length + 1 ≤ Usize.max) (hv : v.val = ps.length) :
    eval.paths.PathIndex.insert ix p 0#usize v ⦃ r => r.1 = true ∧ IxRep r.2 (ps ++ [p]) ⦄ := by
  unfold eval.paths.PathIndex.insert
  have key : ∀ t : eval.table.KeyTable, WfKeyTable t →
      t.entries.val.map (·.key) = ps.map (fun p => (p, 0#usize, 0#usize)) →
      (∀ (i : Nat) (e : eval.table.KeyEntry), t.entries.val[i]? = some e → e.value.val = i) →
      (do
        let (b1, t1) ← eval.table.KeyTable.insert t (p, 0#usize, 0#usize) v
        ok (b1, ({ table := some t1 } : eval.paths.PathIndex))) ⦃ r =>
          r.1 = true ∧ IxRep r.2 (ps ++ [p]) ⦄ := by
    intro t hw hk hval
    have hlen : t.entries.val.length = ps.length := by
      have := congrArg List.length hk; simpa using this
    have hnew : ∀ e ∈ t.entries.val, e.key ≠ (p, 0#usize, 0#usize) := by
      intro e he hek
      have : e.key ∈ t.entries.val.map (·.key) := List.mem_map.mpr ⟨e, he, rfl⟩
      rw [hk, hek] at this
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp this
      have : q = p := by simpa using hqe
      exact hp (this ▸ hq)
    refine spec_bind (insert_spec' t (p, 0#usize, 0#usize) v hw (fun _ => by omega)) ?_
    rintro ⟨added, t'⟩ ⟨hins, hw'⟩
    show (ok (added, ({ table := some t' } : eval.paths.PathIndex)) : Result (Bool × eval.paths.PathIndex)) ⦃ _ ⦄
    simp only [spec_ok]
    rcases hins with ⟨hadd, -, he⟩ | ⟨-, ⟨e, he, hek⟩, -⟩
    · refine ⟨hadd, ?_⟩
      simp only [IxRep]
      refine ⟨hw', ?_, ?_⟩
      · rw [he]; simp [hk]
      · intro i e hie
        rw [he] at hie
        by_cases hi : i < t.entries.val.length
        · rw [List.getElem?_append_left hi] at hie
          exact hval i e hie
        · rw [List.getElem?_append_right (by omega)] at hie
          have hi0 : i - t.entries.val.length = 0 := by
            by_contra hne
            rw [List.getElem?_eq_none (by simp; omega)] at hie
            cases hie
          rw [hi0] at hie
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hie
          subst hie
          simp only
          omega
    · exact absurd hek (hnew e he)
  unfold IxRep at h
  split at h
  · rename_i heq
    subst h
    rw [heq]
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    obtain ⟨t, ht, hte, htw⟩ := spec_imp_exists new_spec
    rw [ht]
    simp only [bind_ok]
    exact key t htw (by simp [hte]) (by intro i e hie; rw [hte] at hie; simp at hie)
  · rename_i t heq
    obtain ⟨hw, hk, hval⟩ := h
    rw [heq]
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      bind_ok]
    exact key t hw hk hval

/-- `insert` keeps an index that holds the path. -/
theorem ix_insert_held {ix : eval.paths.PathIndex} {ps : List Usize} (h : IxRep ix ps)
    (p v : Usize) (hp : p ∈ ps) :
    eval.paths.PathIndex.insert ix p 0#usize v ⦃ r => r.1 = false ∧ r.2 = ix ⦄ := by
  unfold eval.paths.PathIndex.insert
  unfold IxRep at h
  split at h
  · subst h; simp at hp
  · rename_i t heq
    obtain ⟨hw, hk, hval⟩ := h
    rw [heq]
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      bind_ok]
    have hold : ∃ e ∈ t.entries.val, e.key = (p, 0#usize, 0#usize) := by
      have : (p, 0#usize, 0#usize) ∈ t.entries.val.map (·.key) := by
        rw [hk]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      obtain ⟨e, he, hek⟩ := List.mem_map.mp this
      exact ⟨e, he, hek⟩
    refine spec_bind (insert_spec' t (p, 0#usize, 0#usize) v hw
      (fun hn => by obtain ⟨e, he, hek⟩ := hold; exact absurd hek (hn e he))) ?_
    rintro ⟨added, t'⟩ ⟨hins, -⟩
    show (ok (added, ({ table := some t' } : eval.paths.PathIndex)) : Result (Bool × eval.paths.PathIndex)) ⦃ _ ⦄
    simp only [spec_ok]
    rcases hins with ⟨-, hn, -⟩ | ⟨hadd, -, ht⟩
    · obtain ⟨e, he, hek⟩ := hold; exact absurd hek (hn e he)
    · subst ht
      refine ⟨hadd, ?_⟩
      cases ix
      cases heq
      rfl

/-! ## An index that holds any values

`IxRep` holds each path with its position; a builder of a key graph holds each path with its node
(`IxMap`). -/

/-- The index holds the path `q.1` with the value `q.2` for each `q` of `m`, in that order. -/
def IxMap (ix : eval.paths.PathIndex) (m : List (Usize × Usize)) : Prop :=
  match ix.table with
  | none => m = []
  | some t => WfKeyTable t ∧
      t.entries.val.map (fun e => (e.key, e.value)) =
        m.map (fun q => ((q.1, 0#usize, 0#usize), q.2))

theorem ix_new_map : eval.paths.PathIndex.new ⦃ ix => IxMap ix [] ⦄ := by
  unfold eval.paths.PathIndex.new
  simp [IxMap]

theorem IxMap.keys {ix : eval.paths.PathIndex} {m : List (Usize × Usize)} (h : IxMap ix m)
    {t : eval.table.KeyTable} (ht : ix.table = some t) :
    t.entries.val.map (·.key) = m.map (fun q => (q.1, 0#usize, 0#usize)) := by
  unfold IxMap at h
  rw [ht] at h
  have := congrArg (List.map Prod.fst) h.2
  simpa [List.map_map, Function.comp_def] using this

/-- The paths of an index are held once. -/
theorem IxMap.nodup {ix : eval.paths.PathIndex} {m : List (Usize × Usize)} (h : IxMap ix m) :
    (m.map (·.1)).Nodup := by
  cases ht : ix.table with
  | none => unfold IxMap at h; rw [ht] at h; subst h; exact List.nodup_nil
  | some t =>
    have hk := h.keys ht
    unfold IxMap at h; rw [ht] at h
    have hn := h.1.1
    have e : (t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)) =
        (m.map (·.1)).map (fun p => (p.val, 0, 0)) := by
      have := congrArg (List.map fun k : Usize × Usize × Usize => (k.1.val, k.2.1.val, k.2.2.val)) hk
      simpa [List.map_map, Function.comp_def] using this
    rw [e] at hn
    exact List.Nodup.of_map _ hn

/-- `get` gives the value of a path that is held, and none for one that is not. -/
theorem ix_get_map {ix : eval.paths.PathIndex} {m : List (Usize × Usize)} (h : IxMap ix m)
    (p : Usize) :
    eval.paths.PathIndex.get ix p 0#usize ⦃ r => match r with
      | none => p ∉ m.map (·.1)
      | some v => (p, v) ∈ m ⦄ := by
  unfold eval.paths.PathIndex.get
  cases ht : ix.table with
  | none =>
    unfold IxMap at h; rw [ht] at h; subst h
    simp
  | some t =>
    have hk := h.keys ht
    unfold IxMap at h; rw [ht] at h
    obtain ⟨hw, hm⟩ := h
    simp only
    refine spec_mono (get_spec t (p, 0#usize, 0#usize) hw) ?_
    intro r hr
    rw [keyGet_eq] at hr
    replace hr : r.map (·.val) = (t.entries.val.find? (keyIs p.val 0 0)).map (·.value.val) := hr
    cases hf : t.entries.val.find? (keyIs p.val 0 0) with
    | none =>
      rw [hf] at hr
      have hr' : r = none := by simpa using hr
      subst hr'
      simp only
      intro hp
      have : (p, 0#usize, 0#usize) ∈ t.entries.val.map (·.key) := by
        rw [hk]
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact List.mem_map.mpr ⟨q, hq, rfl⟩
      obtain ⟨e, he, hek⟩ := List.mem_map.mp this
      exact List.find?_eq_none.mp hf e he ((keyIs_iff (p, 0#usize, 0#usize) e).mpr hek)
    | some e =>
      rw [hf] at hr
      have hek : e.key = (p, 0#usize, 0#usize) :=
        (keyIs_iff (p, 0#usize, 0#usize) e).mp (List.find?_some hf)
      have hem : (e.key, e.value) ∈ t.entries.val.map (fun e => (e.key, e.value)) :=
        List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some hf, rfl⟩
      rw [hm] at hem
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hem
      rw [hek] at hqe
      simp only [Prod.mk.injEq] at hqe
      obtain ⟨⟨hq1, -, -⟩, hq2⟩ := hqe
      cases r with
      | none => simp at hr
      | some x =>
        simp only [Option.map_some, Option.some.injEq] at hr
        have hx : x = e.value := UScalar.eq_of_val_eq hr
        simp only
        rw [hx, ← hq1, ← hq2]
        exact hq

/-- `insert` holds one more path, after the others, with its value. -/
theorem ix_insert_map {ix : eval.paths.PathIndex} {m : List (Usize × Usize)} (h : IxMap ix m)
    (p v : Usize) (hp : p ∉ m.map (·.1)) (hroom : m.length + 1 ≤ Usize.max) :
    eval.paths.PathIndex.insert ix p 0#usize v ⦃ r => r.1 = true ∧ IxMap r.2 (m ++ [(p, v)]) ⦄ := by
  unfold eval.paths.PathIndex.insert
  have key : ∀ t : eval.table.KeyTable, WfKeyTable t →
      t.entries.val.map (fun e => (e.key, e.value)) =
        m.map (fun q => ((q.1, 0#usize, 0#usize), q.2)) →
      (do
        let (b1, t1) ← eval.table.KeyTable.insert t (p, 0#usize, 0#usize) v
        ok (b1, ({ table := some t1 } : eval.paths.PathIndex))) ⦃ r =>
          r.1 = true ∧ IxMap r.2 (m ++ [(p, v)]) ⦄ := by
    intro t hw hm
    have hlen : t.entries.val.length = m.length := by
      have := congrArg List.length hm; simpa using this
    have hnew : ∀ e ∈ t.entries.val, e.key ≠ (p, 0#usize, 0#usize) := by
      intro e he hek
      have : (e.key, e.value) ∈ t.entries.val.map (fun e => (e.key, e.value)) :=
        List.mem_map.mpr ⟨e, he, rfl⟩
      rw [hm, hek] at this
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp this
      simp only [Prod.mk.injEq] at hqe
      exact hp (List.mem_map.mpr ⟨q, hq, hqe.1.1⟩)
    refine spec_bind (insert_spec' t (p, 0#usize, 0#usize) v hw (fun _ => by omega)) ?_
    rintro ⟨added, t'⟩ ⟨hins, hw'⟩
    show (ok (added, ({ table := some t' } : eval.paths.PathIndex)) : Result (Bool × eval.paths.PathIndex)) ⦃ _ ⦄
    simp only [spec_ok]
    rcases hins with ⟨hadd, -, he⟩ | ⟨-, ⟨e, he, hek⟩, -⟩
    · refine ⟨hadd, ?_⟩
      simp only [IxMap]
      refine ⟨hw', ?_⟩
      rw [he]; simp [hm]
    · exact absurd hek (hnew e he)
  unfold IxMap at h
  split at h
  · rename_i heq
    subst h
    rw [heq]
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    obtain ⟨t, ht, hte, htw⟩ := spec_imp_exists new_spec
    rw [ht]
    simp only [bind_ok]
    exact key t htw (by simp [hte])
  · rename_i t heq
    obtain ⟨hw, hm⟩ := h
    rw [heq]
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      bind_ok]
    exact key t hw hm

/-- `insert` keeps an index that holds the path. -/
theorem ix_insert_map_held {ix : eval.paths.PathIndex} {m : List (Usize × Usize)} (h : IxMap ix m)
    (p v : Usize) (hp : p ∈ m.map (·.1)) :
    eval.paths.PathIndex.insert ix p 0#usize v ⦃ r => r.1 = false ∧ r.2 = ix ⦄ := by
  unfold eval.paths.PathIndex.insert
  cases ht : ix.table with
  | none => unfold IxMap at h; rw [ht] at h; subst h; simp at hp
  | some t =>
    have hk := h.keys ht
    unfold IxMap at h; rw [ht] at h
    obtain ⟨hw, -⟩ := h
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      bind_ok]
    have hold : ∃ e ∈ t.entries.val, e.key = (p, 0#usize, 0#usize) := by
      have : (p, 0#usize, 0#usize) ∈ t.entries.val.map (·.key) := by
        rw [hk]
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact List.mem_map.mpr ⟨q, hq, rfl⟩
      obtain ⟨e, he, hek⟩ := List.mem_map.mp this
      exact ⟨e, he, hek⟩
    refine spec_bind (insert_spec' t (p, 0#usize, 0#usize) v hw
      (fun hn => by obtain ⟨e, he, hek⟩ := hold; exact absurd hek (hn e he))) ?_
    rintro ⟨added, t'⟩ ⟨hins, -⟩
    show (ok (added, ({ table := some t' } : eval.paths.PathIndex)) : Result (Bool × eval.paths.PathIndex)) ⦃ _ ⦄
    simp only [spec_ok]
    rcases hins with ⟨-, hn, -⟩ | ⟨hadd, -, ht'⟩
    · obtain ⟨e, he, hek⟩ := hold; exact absurd hek (hn e he)
    · subst ht'
      refine ⟨hadd, ?_⟩
      cases ix
      cases ht
      rfl

end Lemma.Link.PathsSpec
