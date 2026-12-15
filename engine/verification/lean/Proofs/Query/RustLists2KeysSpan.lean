module

public import Proofs.Query.RustLists2KeysAbs

/-! Part C8 of goal 5, run 8: **the spans of `keys_of_list`** over the pool of `elems_fields`, and
what the full spans make of the rows.

- `kOut_none`: an element with no choice that may give values (its span empty) leaves no rows
  (`KOut` empty).
- `span_nil_none`, `span_one`: an empty span has no such choice; a span that is not empty over an
  element of at most one choice is that choice, which may give values.
- `span_range`: with one such choice per element, the span of element `k` is `[k]`.
- `flat_rows1`: the flat row of `rows1` over the pool. -/

@[expose] public section

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin Lemma.Proofs

/-- A value of a set: the set may be a value and is not empty. -/
theorem mem_values_flags {A : ARep} {u : Value} (h : u ∈ A.values) :
    A.hasValues = true ∧ A.isEmptyB = false := by
  rcases A with p | r | ⟨f, ⟨ls, is, os⟩⟩
  · simp [ARep.values] at h
  · simp [ARep.hasValues, ARep.isEmptyB]
  · have hne : (ls.isEmpty && is.isEmpty && os.isEmpty) = false := by
      cases ls <;> cases is <;> cases os <;> simp_all [ARep.values]
    simp [ARep.hasValues, ARep.isEmptyB, AParts.isEmpty, hne]

theorem forall₂_values_some {A : Place → ARep} :
    ∀ {ps : List Place} {xs : List Value},
      List.Forall₂ (fun p u => u ∈ (A p).values) ps xs → ∀ p ∈ ps, ∃ u, u ∈ (A p).values
  | [], [], .nil, _, h => by simp at h
  | q :: ps, x :: xs, .cons hx hxs, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨x, hx⟩
    · exact forall₂_values_some hxs p hp

/-- **No rows** when an element has no choice that may give values. -/
theorem kOut_none {c : Ctx} {Φ : Frame} {b : Bool} {Rp : Place → ARep} {ts : List Thunk}
    {k : Nat} {t : Thunk} (hk : ts[k]? = some t)
    (hno : ∀ e ∈ elemEs c.prog Rp t, e.2.2 = false) (o : Outcome) : ¬ KOut c Φ b Rp ts o := by
  rintro ⟨rows, hr, -⟩
  obtain ⟨r, -, hj, ps, hp, hF⟩ := Lists.forall₂_getElem?_left hr hk
  have hs := forall₂_values_some hF
  have hall : (ps.all fun p => !(Rp p).isEmptyB) = true := by
    simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
    intro p hp'
    obtain ⟨u, hu⟩ := hs p hp'
    exact (mem_values_flags hu).2
  have hv : (ps.map Rp).all ARep.hasValues = true := by
    simp only [List.all_map, List.all_eq_true, Function.comp_apply]
    intro p hp'
    obtain ⟨u, hu⟩ := hs p hp'
    exact (mem_values_flags hu).1
  have hm : (r.1, ps, true) ∈ elemEs c.prog Rp t :=
    mem_filterMap_choiceE.mpr ⟨hj, hp, hall, hv.symm⟩
  exact absurd (hno _ hm) (by simp)

/-- The choices of element `k` sit in the pool after those of the elements before it. -/
theorem flatMap_getElem?_at {α : Type} (E : Thunk → List α) {ts : List Thunk} {k : Nat}
    {t : Thunk} (hk : ts[k]? = some t) (i : Nat) (hi : i < (E t).length) :
    (ts.flatMap E)[((ts.take k).flatMap E).length + i]? = (E t)[i]? := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  have hts : ts.flatMap E = (ts.take k).flatMap E ++ (E ts[k] ++ (ts.drop (k + 1)).flatMap E) := by
    conv_lhs => rw [← List.take_append_drop k ts]
    rw [List.flatMap_append, List.drop_eq_getElem_cons hlt, List.flatMap_cons]
  rw [hts, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem take_succ_flatMap_len {α : Type} (E : Thunk → List α) {ts : List Thunk} {k : Nat}
    {t : Thunk} (hk : ts[k]? = some t) :
    ((ts.take (k + 1)).flatMap E).length = ((ts.take k).flatMap E).length + (E t).length := by
  rw [List.take_add_one, hk]
  simp

variable {E : Thunk → List (Instance × List Place × Bool)} {ts : List Thunk}
  {pool : List eval.query.astep.lists.Choice}

/-- **An empty span** has no choice that may give values. -/
theorem span_nil_none
    (hvals : List.Forall₂ (fun (ch : eval.query.astep.lists.Choice) e => ch.values = e.2.2) pool
      (ts.flatMap E))
    {k : Nat} {t : Thunk} (hk : ts[k]? = some t) (hsp : spanOf (startsAll E ts) pool k = []) :
    ∀ e ∈ E t, e.2.2 = false := by
  have hlt : k < ts.length := (List.getElem?_eq_some_iff.mp hk).1
  intro e he
  cases hb : e.2.2 with
  | false => rfl
  | true =>
  exfalso
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he
  set a := ((ts.take k).flatMap E).length with ha
  have hes := flatMap_getElem?_at E hk i hi
  rw [List.getElem?_eq_getElem hi, hie] at hes
  obtain ⟨ch, hch, hcv⟩ := Lists.forall₂_getElem?_right hvals hes
  have hmem : a + i ∈ spanOf (startsAll E ts) pool k := by
    unfold spanOf
    rw [startsAll_getD E ts (by omega), startsAll_getD E ts (by omega),
      take_succ_flatMap_len E hk]
    unfold spanFrom
    simp only [List.mem_filter, List.mem_range'_1]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hch]
    simp [hcv, hb]
  rw [hsp] at hmem
  simp at hmem

/-- **A span that is not empty** over an element of at most one choice: that choice, which may
give values. -/
theorem span_one
    (hvals : List.Forall₂ (fun (ch : eval.query.astep.lists.Choice) e => ch.values = e.2.2) pool
      (ts.flatMap E))
    {k : Nat} {t : Thunk} (hk : ts[k]? = some t) (hsp : spanOf (startsAll E ts) pool k ≠ [])
    (h1 : (E t).length ≤ 1) : ∃ e, E t = [e] ∧ e.2.2 = true := by
  have hlt : k < ts.length := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hsp
  set a := ((ts.take k).flatMap E).length with ha
  unfold spanOf at hj
  rw [startsAll_getD E ts (by omega), startsAll_getD E ts (by omega),
    take_succ_flatMap_len E hk] at hj
  have hj' := hj
  unfold spanFrom at hj'
  simp only [List.mem_filter, List.mem_range'_1] at hj'
  obtain ⟨⟨haj, hjb⟩, hv⟩ := hj'
  have hpos : 0 < (E t).length := by omega
  obtain ⟨e, he⟩ : ∃ e, E t = [e] := by
    cases hE : E t with
    | nil => rw [hE] at hpos; simp at hpos
    | cons e l =>
      rw [hE] at h1
      have : l = [] := by simpa using h1
      exact ⟨e, by rw [this]⟩
  have hja : j = a := by
    have h2 : (E t).length = 1 := by rw [he]; rfl
    omega
  refine ⟨e, he, ?_⟩
  have hes := flatMap_getElem?_at E hk 0 hpos
  rw [he] at hes
  simp only [Nat.add_zero, List.getElem?_cons_zero] at hes
  obtain ⟨ch, hch, hcv⟩ := Lists.forall₂_getElem?_right hvals hes
  rw [hja, hch] at hv
  simpa [hcv] using hv

theorem flatMap_one_len {α : Type} {F : Thunk → List α} :
    ∀ {l : List Thunk}, (∀ t ∈ l, (F t).length = 1) → (l.flatMap F).length = l.length
  | [], _ => rfl
  | t :: l, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h t List.mem_cons_self, flatMap_one_len fun t' ht' => h t' (List.mem_cons_of_mem _ ht')]
    omega

/-- **The span of element `k` is `[k]`** with one choice per element, which may give values. -/
theorem span_range
    (hvals : List.Forall₂ (fun (ch : eval.query.astep.lists.Choice) e => ch.values = e.2.2) pool
      (ts.flatMap E))
    (hone : ∀ t ∈ ts, ∃ e, E t = [e] ∧ e.2.2 = true) {k : Nat} (hk : k < ts.length) :
    spanOf (startsAll E ts) pool k = [k] := by
  have hk' : ts[k]? = some ts[k] := List.getElem?_eq_getElem hk
  have hl1 : ∀ t ∈ ts, (E t).length = 1 := fun t ht => by
    obtain ⟨e, he, -⟩ := hone t ht
    simp [he]
  have hpre : ((ts.take k).flatMap E).length = k := by
    rw [flatMap_one_len fun t ht => hl1 t (List.mem_of_mem_take ht)]
    simp; omega
  obtain ⟨e, he, hev⟩ := hone _ (List.getElem_mem hk)
  have hes := flatMap_getElem?_at E hk' 0 (by rw [he]; simp)
  rw [he, hpre] at hes
  simp only [Nat.add_zero, List.getElem?_cons_zero] at hes
  obtain ⟨ch, hch, hcv⟩ := Lists.forall₂_getElem?_right hvals hes
  unfold spanOf
  rw [startsAll_getD E ts (by omega), startsAll_getD E ts (by omega),
    take_succ_flatMap_len E hk', hpre, he]
  unfold spanFrom
  simp [hch, hcv, hev]

/-- The flat row of `rows1` over the pool. -/
theorem flat_rows1 (P : Program) (Rp : Place → ARep) (ts : List Thunk) :
    FKeyed.flat (rows1 P Rp ts) = (ts.flatMap (elemEs P Rp)).flatMap fun e =>
      .inst e.1 :: e.2.1.map fun q => (Rp q).valuesR.headD (.bool false) := by
  simp [FKeyed.flat, rows1, oneRowOf, List.flatMap_assoc, List.flatMap_map]

/-! ## The starts and the lengths -/

theorem flatMap_take_mono {α : Type} (E : Thunk → List α) (ts : List Thunk) {i j : Nat}
    (hij : i ≤ j) : ((ts.take i).flatMap E).length ≤ ((ts.take j).flatMap E).length := by
  have h : ts.take i = (ts.take j).take i := by rw [List.take_take, Nat.min_eq_left hij]
  rw [h]
  conv_rhs => rw [← List.take_append_drop i (ts.take j)]
  rw [List.flatMap_append, List.length_append]
  omega

theorem startsAll_length {α : Type} (E : Thunk → List α) (ts : List Thunk) :
    (startsAll E ts).length = ts.length + 1 := by
  simp [startsAll]

theorem startsAll_mono {α : Type} (E : Thunk → List α) (ts : List Thunk) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ ts.length) : (startsAll E ts).getD i 0 ≤ (startsAll E ts).getD j 0 := by
  rw [startsAll_getD E ts (by omega), startsAll_getD E ts hj]
  exact flatMap_take_mono E ts hij

theorem startsAll_le {α : Type} (E : Thunk → List α) (ts : List Thunk) {i : Nat}
    (hi : i ≤ ts.length) : (startsAll E ts).getD i 0 ≤ (ts.flatMap E).length := by
  rw [startsAll_getD E ts hi]
  have := flatMap_take_mono E ts hi
  rwa [List.take_of_length_le (le_refl _)] at this

theorem getElem_val_of_map {v : List Aeneas.Std.Usize} {S : List Nat} (h : v.map (·.val) = S) (i : Nat)
    (hi : i < v.length) : v[i].val = S.getD i 0 := by
  rw [← h, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem flatMap_len_le {α β : Type} (F : α → List β) (B : Nat) :
    ∀ (l : List α), (∀ a ∈ l, (F a).length ≤ B) → (l.flatMap F).length ≤ l.length * B
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := flatMap_len_le F B l fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem flat_len (rows : List (Instance × List Value)) :
    (FKeyed.flat rows).length = rows.length + (rows.flatMap (·.2)).length := by
  induction rows with
  | nil => simp [FKeyed.flat]
  | cons r rows ih =>
    simp only [FKeyed.flat, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

theorem kdReqs_len_le (b : Bool) (rl : List (Instance × List Value)) :
    (KdReqs b rl).length ≤ (FKeyed.flat rl).length := by
  have h1 : (conflictKeys rl).length ≤ rl.length := by
    unfold conflictKeys
    exact (List.length_filterMap_le _ _).trans (by simp)
  have h2 : (emptyParts rl).length ≤ (rl.flatMap (·.2)).length := by
    unfold emptyParts
    exact List.length_filter_le _ _
  rw [flat_len]
  unfold KdReqs
  cases b <;> simp only [List.length_append, List.length_map] <;> split_ifs <;>
    simp only [List.length_map, List.length_nil] <;> omega

theorem rows1_length (P : Program) (Rp : Place → ARep) (ts : List Thunk) :
    (rows1 P Rp ts).length = (ts.flatMap (elemEs P Rp)).length := by
  simp [rows1, oneRowOf, List.length_flatMap]

/-- The growth of `keyed_out` over `rows1` is at most its flat row and two. -/
theorem kd2OutGrowth_rows1_le (c : Ctx) (Φ : Frame) (b : Bool) (Rp : Place → ARep)
    (ts : List Thunk) :
    Kd2OutGrowth c Φ b (FKeyed.flat (rows1 c.prog Rp ts)) ≤
      2 + (FKeyed.flat (rows1 c.prog Rp ts)).length := by
  unfold Kd2OutGrowth
  rw [rows1_parse]
  show 2 + Kd2Srcs c Φ b (rows1 c.prog Rp ts) ≤ _
  unfold Kd2Srcs
  have h1 := Lemma.Proofs.kr_dedup_le_length
    ((KdReqs b (rows1 c.prog Rp ts)).map fun r => (⟨c.subject Φ, r⟩ : Source))
  rw [List.length_map] at h1
  have h2 := kdReqs_len_le b (rows1 c.prog Rp ts)
  omega

/-- **The flat row of `rows1`** with at most one choice per element and keys of at most `K`
parts (sl-run-6: one row per element, each the instance and its key). -/
theorem flat_rows1_len_K {P : Program} {Rp : Place → ARep} {ts : List Thunk} (K : Nat)
    (hkey : ∀ j ps, keyPlaces P j = some ps → ps.length ≤ K)
    (h1 : ∀ t ∈ ts, (elemEs P Rp t).length ≤ 1) :
    (FKeyed.flat (rows1 P Rp ts)).length ≤ ts.length * (1 + K) := by
  rw [flat_rows1]
  have hE := flatMap_len_le (elemEs P Rp) 1 ts h1
  have hG := flatMap_len_le (fun e : Instance × List Place × Bool =>
      (Value.inst e.1 :: e.2.1.map fun q => (Rp q).valuesR.headD (.bool false))) (1 + K)
    (ts.flatMap (elemEs P Rp)) (by
      intro e he
      obtain ⟨t, -, het⟩ := List.mem_flatMap.mp he
      obtain ⟨-, hk, -, -⟩ := mem_filterMap_choiceE.mp het
      have := hkey _ _ hk
      simp only [List.length_cons, List.length_map]
      omega)
  have : (ts.flatMap (elemEs P Rp)).length * (1 + K) ≤ ts.length * (1 + K) :=
    Nat.mul_le_mul_right _ (by simpa using hE)
  exact le_trans hG this

/-- **The flat row of `rows1`** with at most one choice per element and keys of at most `2 ^ 20`
parts. -/
theorem flat_rows1_len {P : Program} {Rp : Place → ARep} {ts : List Thunk}
    (hkey : ∀ j ps, keyPlaces P j = some ps → ps.length ≤ 2 ^ 20)
    (h1 : ∀ t ∈ ts, (elemEs P Rp t).length ≤ 1) :
    (FKeyed.flat (rows1 P Rp ts)).length ≤ ts.length * (1 + 2 ^ 20) := by
  rw [flat_rows1]
  have hE := flatMap_len_le (elemEs P Rp) 1 ts h1
  have hG := flatMap_len_le (fun e : Instance × List Place × Bool =>
      (Value.inst e.1 :: e.2.1.map fun q => (Rp q).valuesR.headD (.bool false))) (1 + 2 ^ 20)
    (ts.flatMap (elemEs P Rp)) (by
      intro e he
      obtain ⟨t, -, het⟩ := List.mem_flatMap.mp he
      obtain ⟨-, hk, -, -⟩ := mem_filterMap_choiceE.mp het
      have := hkey _ _ hk
      simp only [List.length_cons, List.length_map]
      omega)
  have : (ts.flatMap (elemEs P Rp)).length * (1 + 2 ^ 20) ≤ ts.length * (1 + 2 ^ 20) :=
    Nat.mul_le_mul_right _ (by simpa using hE)
  exact le_trans hG this

end Lemma.Link.QueryLists
