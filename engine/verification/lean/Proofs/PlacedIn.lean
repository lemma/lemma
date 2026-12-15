module
public import Specification.Ir.Theorems
public import Proofs.Determinism

/-! The places of a request reached through entries (`PlacedIn`): every swept place is one of them, so
what is proven of the entries of an answer each of which is of `PlacedIn` or read later holds of an
answer of `sweep`. A property of places holds of every place of `PlacedIn` when it holds of the root
places and is kept by every way that `PlacedIn` reaches a place (`PlacedInd`). -/

@[expose] public section

namespace Lemma.Ir

variable {c : Ctx} {es : List Entry}

mutual

theorem swept_placedIn {π : Place} (h : Swept c (Memo.ofEntries es) π) : PlacedIn c es π :=
  match π, h with
  | _, .root hr => .root hr
  | _, .list hπ hv ht he => .list (swept_placedIn hπ) hv ht he
  | _, .inst _ hv hj hD hm => .inst (sweptValue_placedIn hv) hj hD hm

theorem sweptValue_placedIn {v : Value} (h : SweptValue c (Memo.ofEntries es) v) :
    PlacedInValue c es v :=
  match v, h with
  | _, .place hπ hv => .place (swept_placedIn hπ) hv
  | _, .ready hl ht hr => .ready (sweptValue_placedIn hl) ht hr
  | _, .row hk hr => .row (sweptValue_placedIn hk) hr

end

/-- Every entry of an answer of `sweep` is of `PlacedIn` or read later. -/
theorem SweepLaw.placedIn {n : Nat} (hL : SweepLaw c n es) :
    ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i :=
  fun i e h => (hL.2.2.2 i e h).imp_left swept_placedIn

/-- The memo of the first entries of a list is part of the memo of all of them. -/
theorem ofEntries_take_some {i : Nat} {π : Place} {o : Outcome}
    (h : Memo.ofEntries (es.take i) π = some o) : Memo.ofEntries es π = some o := by
  unfold Memo.ofEntries at h ⊢
  rw [← List.take_append_drop i es, List.find?_append]
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  simp [hx]

/-- The rule of a place that has an entry reads, by the memo of all the entries, what the entry
reads. -/
theorem step_reads_of_entry (hA : IsAnswer c es) {π : Place} (he : HasEntry es π) {rs : List Place}
    {o : Outcome} (h : Step c (Memo.ofEntries es) π rs o) :
    ∃ (i : Nat) (e : Entry), es[i]? = some e ∧ e.place = π ∧ rs = e.reads := by
  obtain ⟨e, hmem, hp⟩ := he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  have hs := hA.2 i e hi
  rw [hp] at hs
  have hag : (Memo.ofEntries (es.take i)).Agree (Memo.ofEntries es) := by
    intro ρ o1 o2 h1 h2
    rw [ofEntries_take_some h1] at h2
    exact Option.some.inj h2
  exact ⟨i, e, hi, hp, (Step.det hag hs h).1.symm⟩

/-- The value of the place of the size of a unit is a number. -/
theorem sizeOf_value (hA : IsAnswer c es) {Φ : Frame} {m u : Nat} {v : Value}
    (h : Memo.ofEntries es ⟨Φ, .sizeOf m u⟩ = some (.val v)) : ∃ q, numOf v = some q := by
  unfold Memo.ofEntries at h
  obtain ⟨e, he, ho⟩ := Option.map_eq_some_iff.mp h
  have hp : e.place = ⟨Φ, .sizeOf m u⟩ := by simpa using List.find?_some he
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some he)
  have hs := hA.2 i e hi
  rw [hp, ho] at hs
  generalize e.reads = rs at hs
  cases hs with
  | sizeOf _ _ _ _ hso =>
    unfold sizeOut at hso
    split at hso
    · simp at hso
    · rename_i w _
      cases hn : numOf w with
      | none => rw [hn] at hso; simp at hso
      | some q =>
        rw [hn] at hso
        simp only at hso
        split at hso
        · simp [Ctx.raise] at hso
        · cases hso; exact ⟨q, hn⟩

/-- The size of a unit of a table of a definition whose tables and units have distinct names. -/
theorem Definition.size_of_mem {P : Program} {D : Definition} (hsh : P.ShapeOk D) {t : Table}
    {r : UnitRow} (ht : t ∈ D.tables) (hr : r ∈ t.rows) : D.size t.measure r.name = some r.size := by
  unfold Definition.size
  obtain ⟨t', ht'⟩ : ∃ t', D.tables.find? (·.measure = t.measure) = some t' :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨t, ht, by simp⟩)
  have hm' : t'.measure = t.measure := by simpa using List.find?_some ht'
  have htt : t' = t := List.inj_on_of_nodup_map hsh.2.1 (List.mem_of_find?_eq_some ht') ht hm'
  subst htt
  obtain ⟨r', hr'⟩ : ∃ r', t'.rows.find? (·.name = r.name) = some r' :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨r, hr, by simp⟩)
  have hn' : r'.name = r.name := by simpa using List.find?_some hr'
  have hrr : r' = r :=
    List.inj_on_of_nodup_map (hsh.2.2.1 t' ht).2 (List.mem_of_find?_eq_some hr') hr hn'
  subst hrr
  simp [ht', hr']

/-- What a property `P` of places, with a property `Q` of their values, must keep to hold of every
place of `PlacedIn`. -/
structure PlacedInd (c : Ctx) (es : List Entry) (P : Place → Prop) (Q : Value → Prop) : Prop where
  root : ∀ π, c.RootPlace π → P π
  part : ∀ (Φ : Frame) (e p : Expr), HasEntry es ⟨Φ, e⟩ → P ⟨Φ, e⟩ → p ∈ e.framedParts →
    P ⟨Φ, p⟩
  element : ∀ (Φ : Frame) (e l b : Expr) (v : Value) (ts : List Thunk) (t : Thunk) (j : Nat),
    HasEntry es ⟨Φ, e⟩ → P ⟨Φ, e⟩ → e.bodyOp? = some (l, b) →
    Memo.ofEntries es ⟨Φ, l⟩ = some (.val v) → v.asList? = some ts → ts[j]? = some t →
    P ⟨Φ.extend e t (j + 1), b⟩
  read : ∀ (i : Nat) (e : Entry), es[i]? = some e → P e.place → ∀ r ∈ e.reads, P r
  list : ∀ (π : Place) (ts : List Thunk) (t : Thunk) (e : Expr) (Φ : Frame), P π →
    Memo.ofEntries es π = some (.val (.list ts)) → t ∈ ts → t = .pending e Φ → P ⟨Φ, e⟩
  value : ∀ (π : Place) (v : Value), P π → Memo.ofEntries es π = some (.val v) → Q v
  ready : ∀ (ts : List Thunk) (t : Thunk) (v : Value), Q (.list ts) → t ∈ ts → t = .ready v → Q v
  row : ∀ (rows : List (Instance × List Value)) (j : Instance) (ks : List Value),
    Q (.keyed rows) → (j, ks) ∈ rows → Q (.inst j)
  inst : ∀ (j : Instance) (D : Definition) (m : MemberDecl), Q (.inst j) →
    c.prog.definitions[j.definition]? = some D → m ∈ D.members → P ⟨j.frame m.label, m.expr⟩
  size : ∀ (j : Instance) (D : Definition) (t : Table) (r : UnitRow), Q (.inst j) →
    c.prog.definitions[j.definition]? = some D → t ∈ D.tables → r ∈ t.rows →
    P ⟨j.sizeFrame, .sizeOf t.measure r.name⟩

variable {P : Place → Prop} {Q : Value → Prop}

mutual

theorem PlacedInd.holds (I : PlacedInd c es P Q) (hA : IsAnswer c es) {π : Place}
    (h : PlacedIn c es π) : P π :=
  match π, h with
  | _, .root hr => I.root _ hr
  | _, .read hπ he hr =>
    match hr with
    | .part hp => I.part _ _ _ he (I.holds hA hπ) hp
    | .element hb hl hv ht => I.element _ _ _ _ _ _ _ _ he (I.holds hA hπ) hb hl hv ht
    | .read hs hr' =>
      match step_reads_of_entry hA he hs with
      | ⟨i, e, hi, hp, hrs⟩ => I.read i e hi (hp ▸ I.holds hA hπ) _ (hrs ▸ hr')
  | _, .list hπ hv ht he => I.list _ _ _ _ _ (I.holds hA hπ) hv ht he
  | _, .inst hv hj hD hm => I.inst _ _ _ (hj ▸ I.holdsV hA hv) hD hm
  | _, .size hv hj hD ht hr => I.size _ _ _ _ (hj ▸ I.holdsV hA hv) hD ht hr

theorem PlacedInd.holdsV (I : PlacedInd c es P Q) (hA : IsAnswer c es) {v : Value}
    (h : PlacedInValue c es v) : Q v :=
  match v, h with
  | _, .place hπ hv => I.value _ _ (I.holds hA hπ) hv
  | _, .ready hl ht hr => I.ready _ _ _ (I.holdsV hA hl) ht hr
  | _, .row hk hr => I.row _ _ _ (I.holdsV hA hk) hr

end

/-- A property kept by `PlacedInd` holds of every entry of an answer each of which is of `PlacedIn`
or read later. -/
theorem PlacedInd.all (I : PlacedInd c es P Q) (hA : IsAnswer c es)
    (hall : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i) :
    ∀ e ∈ es, P e.place := by
  have key : ∀ k i e, es.length - i ≤ k → es[i]? = some e → P e.place := by
    intro k
    induction k with
    | zero =>
      intro i e hk he
      have := (List.getElem?_eq_some_iff.mp he).1
      omega
    | succ k ih =>
      intro i e hk he
      rcases hall i e he with hsw | ⟨j, e1, e2, hij, h1, h2, hr⟩
      · exact I.holds hA hsw
      · have h1' : e1 = e := by rw [he] at h1; exact (Option.some.inj h1).symm
        subst h1'
        have hf2 := ih j e2 (by
          have := (List.getElem?_eq_some_iff.mp h2).1
          omega) h2
        exact I.read j e2 h2 hf2 _ hr
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact key es.length i _ (by omega) (List.getElem?_eq_getElem hi)

end Lemma.Ir
