import LemmaVerified.Analyses
import LemmaVerified.Slots

/-! The table of frames and entries (`core/src/tables.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables Rules

/-! ## Entries -/

/-- Analyses that agree with the entries. -/
def Agree (entries : List Entry) (α : Analyses) : Prop :=
  ∀ e ∈ entries, α e.place = reading e.analysis

/-- The reads are these places, with this demand. -/
def Reads (entries : List Entry) (reads : List Read) (places : List (Place × Bool)) : Prop :=
  readPlaces entries reads = places.map (fun r => (some r.1, r.2))

theorem Agree.extend {es : List Entry} {e : Entry} {α : Analyses} (h : Agree (es ++ [e]) α) :
    Agree es α := fun x hx => h x (List.mem_append_left _ hx)

theorem readPlaces_extend {es : List Entry} (e : Entry) {rs : List Read}
    (h : ∀ r ∈ rs, r.entry.val < es.length) :
    readPlaces (es ++ [e]) rs = readPlaces es rs := by
  apply List.map_congr_left
  intro r hr
  rw [List.getElem?_append_left (h r hr)]

theorem Reads.scope {es : List Entry} {rs : List Read} {ps : List (Place × Bool)}
    (h : Reads es rs ps) : ∀ r ∈ rs, r.entry.val < es.length := by
  intro r hr
  have hm : ((es[r.entry.val]?).map (·.place), r.demanded) ∈ readPlaces es rs :=
    List.mem_map_of_mem hr
  rw [h, List.mem_map] at hm
  obtain ⟨x, -, hx⟩ := hm
  by_contra hn
  rw [List.getElem?_eq_none (by omega)] at hx
  simp at hx

theorem Reads.extend {es : List Entry} (e : Entry) {rs : List Read} {ps : List (Place × Bool)}
    (h : Reads es rs ps) : Reads (es ++ [e]) rs ps := by
  unfold Reads
  rw [readPlaces_extend e h.scope]
  exact h

theorem Reads.nil (es : List Entry) : Reads es [] [] := rfl

theorem Reads.push {es : List Entry} {rs : List Read} {ps : List (Place × Bool)}
    (h : Reads es rs ps) {u : Usize} {e : Entry} (he : es[u.val]? = some e) (b : Bool) :
    Reads es (rs ++ [⟨u, b⟩]) (ps ++ [(e.place, b)]) := by
  unfold Reads readPlaces at *
  rw [List.map_append, List.map_append, h]
  simp [he]

theorem Reads.append {es : List Entry} {rs rs' : List Read} {ps ps' : List (Place × Bool)}
    (h : Reads es rs ps) (h' : Reads es rs' ps') : Reads es (rs ++ rs') (ps ++ ps') := by
  unfold Reads readPlaces at *
  rw [List.map_append, List.map_append, h, h']

/-- The analysis of an entry is what any agreeing analyses give its place. -/
theorem Agree.at {es : List Entry} {α : Analyses} (h : Agree es α) {i : Nat} {e : Entry}
    (he : es[i]? = some e) : α e.place = readingAt es i := by
  rw [h e (List.mem_of_getElem? he), readingAt, he]

/-! ## The order of places (6.2) -/

/-- Where a place is in the order of evaluation: by rank, then by depth among providers, then by
instance, a later one before, then by layer. -/
structure Key where
  rank : Nat
  depth : Nat
  layer : Nat
  inst : Nat

/-- A place of the first key is evaluated before one of the second. -/
def Key.Below (a b : Key) : Prop :=
  a.rank < b.rank ∨ (a.rank = b.rank ∧ (a.depth < b.depth ∨ (a.depth = b.depth ∧
    (b.inst < a.inst ∨ (a.inst = b.inst ∧ a.layer < b.layer)))))

/-- What is below the first key is below the second, which is of the same instance. -/
def Key.AtMost (a b : Key) : Prop :=
  a.inst = b.inst ∧ a.depth ≤ b.depth ∧
    (a.rank < b.rank ∨ (a.rank = b.rank ∧ a.layer ≤ b.layer))

theorem Key.Below.trans {a b c : Key} (h : a.Below b) (h' : b.Below c) : a.Below c := by
  unfold Key.Below at *; omega

theorem Key.Below.irrefl (a : Key) : ¬ a.Below a := by unfold Key.Below; omega

theorem Key.Below.atMost {a b c : Key} (h : a.Below b) (h' : b.AtMost c) : a.Below c := by
  unfold Key.Below Key.AtMost at *; omega

theorem Key.AtMost.refl (a : Key) : a.AtMost a := by unfold Key.AtMost; omega

theorem Key.AtMost.trans {a b c : Key} (h : a.AtMost b) (h' : b.AtMost c) : a.AtMost c := by
  unfold Key.AtMost at *; omega

def keyOf (node : Node) (frame : Frame) : Key :=
  ⟨node.rank.val, frame.depth.val, node.layer.val, frame.instance.val⟩

/-- The key of a place. -/
def keyAt (p : Program) (frames : List Frame) (pl : Place) : Key :=
  match frames[pl.frame.val]?, p.terms.val[pl.term.val]? with
  | some f, some node => keyOf node f
  | _, _ => ⟨0, 0, 0, 0⟩

theorem keyAt_eq {p : Program} {frames : List Frame} {pl : Place} {f : Frame} {node : Node}
    (hf : frames[pl.frame.val]? = some f) (hn : p.terms.val[pl.term.val]? = some node) :
    keyAt p frames pl = keyOf node f := by
  unfold keyAt; rw [hf, hn]

theorem keyAt_extend {p : Program} {frames : List Frame} {pl : Place} (more : List Frame)
    (h : Valid p frames pl) : keyAt p (frames ++ more) pl = keyAt p frames pl := by
  obtain ⟨f, node, hf, hn, -⟩ := h
  rw [keyAt_eq hf hn, keyAt_eq _ hn]
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1, hf]

/-! ## Values (7.13) -/

/-- 7.13: the definition is an owner of the family of a measure type, and it declares every dynamic
unit of the type. -/
def Declares (p : Program) (m : MeasureType) (d : Usize) : Prop :=
  IsOwner p m.family d ∧ ∀ u ∈ m.units.val, IsDeclared p m.family u d

/-- 7.13: the owner of a value of a measure type (3.3) is an instance of an owner of the family that
declares every dynamic unit of the type. -/
def OwnerIs (p : Program) (frames : List Frame) (m : MeasureType) (owner : Option Usize) : Prop :=
  match m.owned with
  | .None => owner = none
  | .By path => ∃ w f d, owner = some w ∧ frames[w.val]? = some f ∧
      scopeAt p f = some (.Definition d) ∧ Declares p m d ∧ d ∈ path.definitions.val
  | .Several => ∀ w, owner = some w → ∃ f d, frames[w.val]? = some f ∧
      scopeAt p f = some (.Definition d) ∧ Declares p m d

/-- An end of a range as a value. -/
def endItem : End → Item
  | .Number q => .Number q
  | .Ratio q => .Ratio q
  | .Date d => .Date d
  | .Time t => .Time t
  | .Measure m => .Measure m

theorem item_endItem (e : End) : item (endItem e) = endVal e := by cases e <;> rfl

/-- 3.1: the ends of a range are in order. -/
def OrderedRange (x : answers.Range) : Prop :=
  ∃ o, compareVals (endVal x.lower) (endVal x.upper) = some o ∧ o ≠ .gt

/-- 7.13: a value, that is no list, of a type, read in an instance. Its numbers are within the
limit, and a row is one of a parameter of the instance. -/
inductive ItemIs (p : Program) (frames : List Frame) (inst : Nat) : Item → Base → Prop
  | boolean {b T} : baseKind T = some .Boolean → ItemIs p frames inst (.Boolean b) T
  | number {r T} : baseKind T = some .Number → Exact r → ItemIs p frames inst (.Number r) T
  | ratio {r T} : baseKind T = some .Ratio → Exact r → ItemIs p frames inst (.Ratio r) T
  | instance' {i ds frame d} : frames[i.val]? = some frame →
      scopeAt p frame = some (.Definition d) → d ∈ ds.val →
      ItemIs p frames inst (.Instance i) (.Instance ds)
  | row {i frame pl j d} : frames[i.val]? = some frame →
      scopeAt p frame = some (.Definition d) → frame.origin = .Row pl j → pl.frame.val = inst →
      ItemIs p frames inst (.Instance i) (.Row d)
  | measure {v T} : v.family = T.family → Exact v.magnitude →
      OwnerIs p frames T v.owner → ItemIs p frames inst (.Measure v) (.Measure T)
  | text {t T} : baseKind T = some .Text → IsText t.val → ItemIs p frames inst (.Text t) T
  | date {d T} : baseKind T = some .Date → Calendar.ValidDate d → ItemIs p frames inst (.Date d) T
  | time {t T} : baseKind T = some .Time → Calendar.ValidTime t → ItemIs p frames inst (.Time t) T
  | range {x T} : ItemIs p frames inst (endItem x.lower) (endBase T) →
      ItemIs p frames inst (endItem x.upper) (endBase T) → OrderedRange x →
      ItemIs p frames inst (.Range x) (.Range T)

/-- The owners of the values of an origin are owners of the other: equal paths are not asked for, as
a path says which instance only in its own scope. -/
inductive OwnedWithin : Owned → Owned → Prop
  | none : OwnedWithin .None .None
  | by' {a b} : (∀ d ∈ a.definitions.val, d ∈ b.definitions.val) → OwnedWithin (.By a) (.By b)
  | several {a} : OwnedWithin a .Several

/-- The values of a type, in any scope, are values of the other. -/
inductive BaseWithin : Base → Base → Prop
  | fits {a b} : BaseFits a b → BaseWithin a b
  | measure {a b} : UnitsFit a b → OwnedWithin a.owned b.owned →
      BaseWithin (.Measure a) (.Measure b)
  | range {a b} : UnitsFit a b → OwnedWithin a.owned b.owned →
      BaseWithin (.Range (.Measure a)) (.Range (.Measure b))

/-- A place whose value is an element, of a type, of a list at a key. -/
structure PlaceIs (p : Program) (frames : List Frame) (key : Key) (pl : Place) (T : Base) :
    Prop where
  valid : Valid p frames pl
  below : (keyAt p frames pl).Below key
  typed : ∃ node, p.terms.val[pl.term.val]? = some node ∧ node.ty.list = none ∧
    BaseWithin node.ty.base T
  read : ∀ node x, p.terms.val[pl.term.val]? = some node → node.term ≠ .Given x
  row : ∀ d, T = .Row d → (keyAt p frames pl).inst = key.inst

/-- An element, of a type, of a list at a key. -/
inductive ElementIs (p : Program) (frames : List Frame) (key : Key) : Element → Base → Prop
  | ready {i T} : ItemIs p frames key.inst i T → ElementIs p frames key (.Ready i) T
  | place {pl T} : PlaceIs p frames key pl T → ElementIs p frames key (.Place pl) T

/-- A value of a type at a key. -/
inductive ValueIs (p : Program) (frames : List Frame) (key : Key) : Value → Ty → Prop
  | item {i T} : T.list = none → ItemIs p frames key.inst i T.base →
      ValueIs p frames key (.Item i) T
  | list {es T} : T.list ≠ none → es.val.length ≤ lengthOf T →
      (∀ e ∈ es.val, ElementIs p frames key e T.base) → ValueIs p frames key (.List es) T

/-- What a variable of a type is bound to, at a key. -/
inductive BoundIs (p : Program) (frames : List Frame) (key : Key) : Bound → Ty → Prop
  | ready {v T} : ValueIs p frames key v T → BoundIs p frames key (.Ready v) T
  | place {pl T} : T.list = none → PlaceIs p frames key pl T.base →
      BoundIs p frames key (.Place pl) T

/-- An outcome of a type: a value of the type, or any veto. -/
def OutcomeIs (p : Program) (frames : List Frame) (key : Key) (o : Outcome) (T : Ty) : Prop :=
  ∀ v, o = .Value v → ValueIs p frames key v T

/-- The outcome has the type of the term of the place. -/
def WellTyped (p : Program) (frames : List Frame) (pl : Place) (o : Outcome) : Prop :=
  ∀ node, p.terms.val[pl.term.val]? = some node → OutcomeIs p frames (keyAt p frames pl) o node.ty

theorem baseKind_fits {a b : Base} (h : BaseFits a b) : baseKind a = baseKind b := by
  cases h <;> rfl

theorem listFits_none {a b : Option Usize} (h : ListFits a b) : a = none ↔ b = none := by
  cases a <;> cases b <;> simp_all [ListFits]

theorem lengthOf_fits {T T' : Ty} (h : ListFits T.list T'.list) : lengthOf T ≤ lengthOf T' := by
  unfold lengthOf
  cases hT : T.list <;> cases hT' : T'.list <;> simp_all [ListFits]

theorem lengthOf_subtype {T T' : Ty} (h : Subtype T T') : lengthOf T ≤ lengthOf T' :=
  lengthOf_fits h.1

theorem kindOfType_subtype {T T' : Ty} (h : Subtype T T') : kindOfType T = kindOfType T' := by
  unfold kindOfType
  rw [baseKind_fits h.2]
  have := listFits_none h.1
  by_cases hT : T.list = none
  · rw [ite_eq_left hT, ite_eq_left (this.mp hT)]
  · rw [ite_eq_right hT, ite_eq_right fun h => hT (this.mpr h)]

theorem ownedFits_trans {a b c : Owned} (h : OwnedFits a b) (h' : OwnedFits b c) :
    OwnedFits a c := by
  cases h' with
  | none => exact h
  | several => exact .several
  | by' hp' => cases h with
    | by' hp => exact .by' ⟨hp.1.trans hp'.1, hp.2.1.trans hp'.2.1, fun d hd =>
        hp'.2.2 d (hp.2.2 d hd)⟩

theorem unitsFit_trans {a b c : MeasureType} (h : UnitsFit a b) (h' : UnitsFit b c) :
    UnitsFit a c := ⟨h.1.trans h'.1, fun u hu => h.2 u (h'.2 u hu)⟩

theorem measureFits_trans {a b c : MeasureType} (h : MeasureFits a b) (h' : MeasureFits b c) :
    MeasureFits a c := ⟨unitsFit_trans h.1 h'.1, ownedFits_trans h.2 h'.2⟩

theorem ownedFits_within {a b : Owned} (h : OwnedFits a b) : OwnedWithin a b := by
  cases h with
  | none => exact .none
  | by' hp => exact .by' hp.2.2
  | several => exact .several

theorem ownedWithin_trans {a b c : Owned} (h : OwnedWithin a b) (h' : OwnedWithin b c) :
    OwnedWithin a c := by
  cases h' with
  | none => exact h
  | several => exact .several
  | by' hp' => cases h with
    | by' hp => exact .by' fun d hd => hp' d (hp d hd)

theorem Declares.fits {p : Program} {a b : MeasureType} {d : Usize} (h : Declares p a d)
    (hu : UnitsFit a b) : Declares p b d :=
  ⟨hu.1 ▸ h.1, fun u hm => hu.1 ▸ h.2 u (hu.2 u hm)⟩

/-- A value without an owner is of every type whose values need none. -/
theorem OwnerIs.unowned {p : Program} {frames : List Frame} {m : MeasureType}
    (h : m.owned = .None ∨ m.owned = .Several) : OwnerIs p frames m none := by
  unfold OwnerIs
  rcases h with h | h <;> rw [h]
  exact fun w hw => by simp at hw

theorem OwnerIs.by' {p : Program} {frames : List Frame} {m : MeasureType} {o : Option Usize}
    {path : Path} (h : OwnerIs p frames m o) (hp : m.owned = .By path) :
    ∃ w f d, o = some w ∧ frames[w.val]? = some f ∧ scopeAt p f = some (.Definition d) ∧
      Declares p m d ∧ d ∈ path.definitions.val := by
  unfold OwnerIs at h
  rw [hp] at h
  exact h

theorem OwnerIs.none {p : Program} {frames : List Frame} {m : MeasureType} {o : Option Usize}
    (h : OwnerIs p frames m o) (hp : m.owned = .None) : o = none := by
  unfold OwnerIs at h
  rw [hp] at h
  exact h

/-- The owner of a value of any origin. -/
theorem OwnerIs.declares {p : Program} {frames : List Frame} {m : MeasureType} {w : Usize}
    (h : OwnerIs p frames m (some w)) : ∃ f d, frames[w.val]? = some f ∧
      scopeAt p f = some (.Definition d) ∧ Declares p m d := by
  cases hm : m.owned with
  | None => exact absurd (h.none hm) (by simp)
  | By path =>
    obtain ⟨w', f, d, h1, h2, h3, h4, -⟩ := h.by' hm
    obtain rfl := Option.some.inj h1
    exact ⟨f, d, h2, h3, h4⟩
  | Several =>
    unfold OwnerIs at h
    rw [hm] at h
    exact h w rfl

theorem OwnerIs.within {p : Program} {frames : List Frame} {o : Option Usize} {a b : MeasureType}
    (h : OwnerIs p frames a o) (hu : UnitsFit a b) (hf : OwnedWithin a.owned b.owned) :
    OwnerIs p frames b o := by
  cases hb : b.owned with
  | None =>
    cases ha : a.owned <;> rw [ha, hb] at hf <;> cases hf
    rw [h.none ha]
    exact .unowned (.inl hb)
  | By path =>
    cases ha : a.owned <;> rw [ha, hb] at hf <;> cases hf
    rename_i hp
    obtain ⟨w, f, d, h1, h2, h3, h4, h5⟩ := h.by' ha
    unfold OwnerIs
    rw [hb]
    exact ⟨w, f, d, h1, h2, h3, h4.fits hu, hp d h5⟩
  | Several =>
    unfold OwnerIs
    rw [hb]
    rintro w rfl
    obtain ⟨f, d, h1, h2, h3⟩ := h.declares
    exact ⟨f, d, h1, h2, h3.fits hu⟩

theorem OwnerIs.lift {p : Program} {frames : List Frame} {o : Option Usize} {a b : MeasureType}
    (h : OwnerIs p frames a o) (hf : MeasureFits a b) : OwnerIs p frames b o :=
  h.within hf.1 (ownedFits_within hf.2)

theorem endFits_trans {a b c : EndType} (h : EndFits a b) (h' : EndFits b c) : EndFits a c := by
  cases h with
  | number => exact h'
  | ratio => exact h'
  | date => exact h'
  | time => exact h'
  | measure hm => cases h' with
    | measure hm' => exact .measure (measureFits_trans hm hm')

theorem endBase_fits {a b : EndType} (h : EndFits a b) : BaseFits (endBase a) (endBase b) := by
  cases h with
  | number => exact .number
  | ratio => exact .ratio
  | date => exact .date
  | time => exact .time
  | measure hm => exact .measure hm

theorem endBase_row (a : EndType) : ∀ d, endBase a ≠ .Row d := by
  intro d
  cases a <;> simp [endBase]

theorem baseFits_trans {a b c : Base} (h : BaseFits a b) (h' : BaseFits b c) : BaseFits a c := by
  cases h with
  | boolean => exact h'
  | number => exact h'
  | ratio => exact h'
  | row => exact h'
  | instance' hs => cases h' with
    | instance' hs' => exact .instance' fun d hd => hs' d (hs d hd)
  | rowInstance hm => cases h' with
    | instance' hs' => exact .rowInstance (hs' _ hm)
  | measure hm => cases h' with
    | measure hm' => exact .measure (measureFits_trans hm hm')
  | text => exact h'
  | date => exact h'
  | time => exact h'
  | range he => cases h' with
    | range he' => exact .range (endFits_trans he he')

theorem baseWithin_trans {a b c : Base} (h : BaseWithin a b) (h' : BaseWithin b c) :
    BaseWithin a c := by
  cases h with
  | fits h => cases h' with
    | fits h' => exact .fits (baseFits_trans h h')
    | measure hf' ho' => cases h with
      | measure hm =>
        exact .measure (unitsFit_trans hm.1 hf')
          (ownedWithin_trans (ownedFits_within hm.2) ho')
    | range hf' ho' => cases h with
      | range he => cases he with
        | measure hm =>
          exact .range (unitsFit_trans hm.1 hf') (ownedWithin_trans (ownedFits_within hm.2) ho')
  | measure hf ho => cases h' with
    | fits h' => cases h' with
      | measure hm =>
        exact .measure (unitsFit_trans hf hm.1)
          (ownedWithin_trans ho (ownedFits_within hm.2))
    | measure hf' ho' => exact .measure (unitsFit_trans hf hf') (ownedWithin_trans ho ho')
  | range hf ho => cases h' with
    | fits h' => cases h' with
      | range he => cases he with
        | measure hm =>
          exact .range (unitsFit_trans hf hm.1)
            (ownedWithin_trans ho (ownedFits_within hm.2))
    | range hf' ho' => exact .range (unitsFit_trans hf hf') (ownedWithin_trans ho ho')

/-- A value of a type is one of a greater type, read elsewhere: in the same instance, or at a type
without rows. -/
theorem ItemIs.lift {p : Program} {frames : List Frame} {i i' : Nat} {v : Item} {T T' : Base}
    (h : ItemIs p frames i v T) (hs : BaseFits T T') (hi : (∀ d, T' ≠ .Row d) ∨ i = i') :
    ItemIs p frames i' v T' := by
  induction h generalizing T' with
  | boolean hk => exact .boolean (baseKind_fits hs ▸ hk)
  | number hk hr => exact .number (baseKind_fits hs ▸ hk) hr
  | ratio hk hr => exact .ratio (baseKind_fits hs ▸ hk) hr
  | instance' hf hsc hd => cases hs with
    | instance' hsub => exact .instance' hf hsc (hsub _ hd)
  | row hf hsc ho hp => cases hs with
    | row =>
      rcases hi with hi | rfl
      · exact absurd rfl (hi _)
      · exact .row hf hsc ho hp
    | rowInstance hm => exact .instance' hf hsc hm
  | measure hfam hr ho => cases hs with
    | measure hm => exact .measure (hfam.trans hm.1.1) hr (ho.lift hm)
  | text hk ht => exact .text (baseKind_fits hs ▸ hk) ht
  | date hk hv => exact .date (baseKind_fits hs ▸ hk) hv
  | time hk hv => exact .time (baseKind_fits hs ▸ hk) hv
  | range _ _ ho ih1 ih2 => cases hs with
    | range he =>
      exact .range (ih1 (endBase_fits he) (.inl (endBase_row _)))
        (ih2 (endBase_fits he) (.inl (endBase_row _))) ho

/-- An end of a range of measures is a measure. -/
theorem ItemIs.end_measure {p : Program} {frames : List Frame} {i : Nat} {e : End}
    {m : MeasureType} (h : ItemIs p frames i (endItem e) (.Measure m)) : ∃ v, e = .Measure v ∧
      v.family = m.family ∧ Exact v.magnitude ∧ OwnerIs p frames m v.owner := by
  cases e with
  | Measure v => cases h with
    | measure h1 h2 h3 => exact ⟨v, rfl, h1, h2, h3⟩
  | Number q => cases h with
    | number hk => simp [baseKind] at hk
  | Ratio q => cases h with
    | ratio hk => simp [baseKind] at hk
  | Date d => cases h with
    | date hk => simp [baseKind] at hk
  | Time t => cases h with
    | time hk => simp [baseKind] at hk

theorem ItemIs.within {p : Program} {frames : List Frame} {i i' : Nat} {v : Item} {T T' : Base}
    (h : ItemIs p frames i v T) (hs : BaseWithin T T') (hi : (∀ d, T' ≠ .Row d) ∨ i = i') :
    ItemIs p frames i' v T' := by
  cases hs with
  | fits hs => exact h.lift hs hi
  | measure hf ho => cases h with
    | boolean hk => simp [baseKind] at hk
    | number hk => simp [baseKind] at hk
    | ratio hk => simp [baseKind] at hk
    | text hk => simp [baseKind] at hk
    | date hk => simp [baseKind] at hk
    | time hk => simp [baseKind] at hk
    | measure hfam hr hown => exact .measure (hfam.trans hf.1) hr (hown.within hf ho)
  | range hf ho => cases h with
    | boolean hk => simp [baseKind] at hk
    | number hk => simp [baseKind] at hk
    | ratio hk => simp [baseKind] at hk
    | text hk => simp [baseKind] at hk
    | date hk => simp [baseKind] at hk
    | time hk => simp [baseKind] at hk
    | range h1 h2 hord =>
      obtain ⟨v, hv, e1, e2, e3⟩ := ItemIs.end_measure h1
      obtain ⟨w, hw, e4, e5, e6⟩ := ItemIs.end_measure h2
      refine .range ?_ ?_ hord
      · rw [hv]; exact .measure (e1.trans hf.1) e2 (e3.within hf ho)
      · rw [hw]; exact .measure (e4.trans hf.1) e5 (e6.within hf ho)

theorem PlaceIs.within {p : Program} {frames : List Frame} {k k' : Key} {pl : Place} {T T' : Base}
    (h : PlaceIs p frames k pl T) (hk : ∀ x : Key, x.Below k → x.Below k') (hs : BaseWithin T T')
    (hi : (∀ d, T' ≠ .Row d) ∨ k.inst = k'.inst) : PlaceIs p frames k' pl T' where
  valid := h.valid
  below := hk _ h.below
  read := h.read
  typed := by
    obtain ⟨node, hn, hl, hb⟩ := h.typed
    exact ⟨node, hn, hl, baseWithin_trans hb hs⟩
  row d hd := by
    subst hd
    rcases hi with hi | hi
    · exact absurd rfl (hi d)
    · cases hs with
      | fits hs => cases hs with
        | row => rw [h.row d rfl, hi]

theorem PlaceIs.lift {p : Program} {frames : List Frame} {k k' : Key} {pl : Place} {T T' : Base}
    (h : PlaceIs p frames k pl T) (hk : ∀ x : Key, x.Below k → x.Below k') (hs : BaseFits T T')
    (hi : (∀ d, T' ≠ .Row d) ∨ k.inst = k'.inst) : PlaceIs p frames k' pl T' :=
  h.within hk (.fits hs) hi

theorem ElementIs.within {p : Program} {frames : List Frame} {k k' : Key} {e : Element}
    {T T' : Base} (h : ElementIs p frames k e T) (hk : ∀ x : Key, x.Below k → x.Below k')
    (hs : BaseWithin T T') (hi : (∀ d, T' ≠ .Row d) ∨ k.inst = k'.inst) :
    ElementIs p frames k' e T' := by
  cases h with
  | ready h => exact .ready (h.within hs hi)
  | place h => exact .place (h.within hk hs hi)

theorem ElementIs.lift {p : Program} {frames : List Frame} {k k' : Key} {e : Element} {T T' : Base}
    (h : ElementIs p frames k e T) (hk : ∀ x : Key, x.Below k → x.Below k') (hs : BaseFits T T')
    (hi : (∀ d, T' ≠ .Row d) ∨ k.inst = k'.inst) : ElementIs p frames k' e T' :=
  h.within hk (.fits hs) hi

/-- A value of a type is one of another that its values are within. -/
theorem ValueIs.within {p : Program} {frames : List Frame} {k k' : Key} {v : Value} {T T' : Ty}
    (h : ValueIs p frames k v T) (hk : ∀ x : Key, x.Below k → x.Below k')
    (hl : ListFits T.list T'.list) (hb : BaseWithin T.base T'.base)
    (hi : Rowless T' ∨ k.inst = k'.inst) : ValueIs p frames k' v T' := by
  cases h with
  | item hn h => exact .item ((listFits_none hl).mp hn) (h.within hb hi)
  | list hn hlen h =>
    exact .list (fun h => hn ((listFits_none hl).mpr h)) (hlen.trans (lengthOf_fits hl))
      fun e he => (h e he).within hk hb hi

theorem ValueIs.lift {p : Program} {frames : List Frame} {k k' : Key} {v : Value} {T T' : Ty}
    (h : ValueIs p frames k v T) (hk : ∀ x : Key, x.Below k → x.Below k') (hs : Subtype T T')
    (hi : Rowless T' ∨ k.inst = k'.inst) : ValueIs p frames k' v T' :=
  h.within hk hs.1 (.fits hs.2) hi

theorem ValueIs.subtype {p : Program} {frames : List Frame} {k : Key} {v : Value} {T T' : Ty}
    (h : ValueIs p frames k v T) (hs : Subtype T T') : ValueIs p frames k v T' :=
  h.lift (fun _ hx => hx) hs (.inr rfl)

theorem OutcomeIs.lift {p : Program} {frames : List Frame} {k k' : Key} {o : Outcome} {T T' : Ty}
    (h : OutcomeIs p frames k o T) (hk : ∀ x : Key, x.Below k → x.Below k') (hs : Subtype T T')
    (hi : Rowless T' ∨ k.inst = k'.inst) : OutcomeIs p frames k' o T' :=
  fun v hv => (h v hv).lift hk hs hi

theorem OutcomeIs.subtype {p : Program} {frames : List Frame} {k : Key} {o : Outcome} {T T' : Ty}
    (h : OutcomeIs p frames k o T) (hs : Subtype T T') : OutcomeIs p frames k o T' :=
  fun v hv => (h v hv).subtype hs

theorem OutcomeIs.veto {p : Program} {frames : List Frame} {k : Key} {r : Reason} {T : Ty} :
    OutcomeIs p frames k (.Veto r) T := fun v hv => by simp at hv

theorem BoundIs.lift {p : Program} {frames : List Frame} {k k' : Key} {b : Bound} {T T' : Ty}
    (h : BoundIs p frames k b T) (hk : ∀ x : Key, x.Below k → x.Below k') (hs : Subtype T T')
    (hi : Rowless T' ∨ k.inst = k'.inst) : BoundIs p frames k' b T' := by
  cases h with
  | ready h => exact .ready (h.lift hk hs hi)
  | place hl h => exact .place ((listFits_none hs.1).mp hl) (h.lift hk hs.2 hi)

theorem get_extend {α : Type} {l : List α} {i : Nat} {a : α} (more : List α)
    (h : l[i]? = some a) : (l ++ more)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

theorem OwnerIs.extend {p : Program} {frames : List Frame} {m : MeasureType} {o : Option Usize}
    (more : List Frame) (h : OwnerIs p frames m o) : OwnerIs p (frames ++ more) m o := by
  unfold OwnerIs at h ⊢
  cases hm : m.owned with
  | None => rw [hm] at h; exact h
  | By path =>
    rw [hm] at h
    obtain ⟨w, f, d, h1, h2, h3⟩ := h
    exact ⟨w, f, d, h1, get_extend more h2, h3⟩
  | Several =>
    rw [hm] at h
    intro w hw
    obtain ⟨f, d, h1, h2⟩ := h w hw
    exact ⟨f, d, get_extend more h1, h2⟩

theorem ItemIs.extend {p : Program} {frames : List Frame} {i : Nat} {v : Item} {T : Base}
    (more : List Frame) (h : ItemIs p frames i v T) : ItemIs p (frames ++ more) i v T := by
  induction h with
  | boolean hk => exact .boolean hk
  | number hk hr => exact .number hk hr
  | ratio hk hr => exact .ratio hk hr
  | instance' hf hsc hd => exact .instance' (get_extend more hf) hsc hd
  | row hf hsc ho hp => exact .row (get_extend more hf) hsc ho hp
  | measure hfam hr ho => exact .measure hfam hr (ho.extend more)
  | text hk ht => exact .text hk ht
  | date hk hv => exact .date hk hv
  | time hk hv => exact .time hk hv
  | range _ _ ho ih1 ih2 => exact .range ih1 ih2 ho

theorem PlaceIs.extend {p : Program} {frames : List Frame} {k : Key} {pl : Place} {T : Base}
    (more : List Frame) (h : PlaceIs p frames k pl T) : PlaceIs p (frames ++ more) k pl T where
  valid := h.valid.extend more
  below := by rw [keyAt_extend more h.valid]; exact h.below
  typed := h.typed
  read := h.read
  row d hd := by rw [keyAt_extend more h.valid]; exact h.row d hd

theorem ElementIs.extend {p : Program} {frames : List Frame} {k : Key} {e : Element} {T : Base}
    (more : List Frame) (h : ElementIs p frames k e T) : ElementIs p (frames ++ more) k e T := by
  cases h with
  | ready h => exact .ready (h.extend more)
  | place h => exact .place (h.extend more)

theorem ValueIs.extend {p : Program} {frames : List Frame} {k : Key} {v : Value} {T : Ty}
    (more : List Frame) (h : ValueIs p frames k v T) : ValueIs p (frames ++ more) k v T := by
  cases h with
  | item hl h => exact .item hl (h.extend more)
  | list hl hn h => exact .list hl hn fun e he => (h e he).extend more

theorem BoundIs.extend {p : Program} {frames : List Frame} {k : Key} {b : Bound} {T : Ty}
    (more : List Frame) (h : BoundIs p frames k b T) : BoundIs p (frames ++ more) k b T := by
  cases h with
  | ready h => exact .ready (h.extend more)
  | place hl h => exact .place hl (h.extend more)

theorem OutcomeIs.extend {p : Program} {frames : List Frame} {k : Key} {o : Outcome} {T : Ty}
    (more : List Frame) (h : OutcomeIs p frames k o T) : OutcomeIs p (frames ++ more) k o T :=
  fun v hv => (h v hv).extend more

/-! ## Frames -/

/-- What the variables of a scope are bound to, in an instance. -/
structure VariablesOk (p : Program) (frames : List Frame) (depth inst : Nat) (vs : List Variable)
    (bounds : List Bound) : Prop where
  count : bounds.length = vs.length
  bound : ∀ (k : Nat) b v, bounds[k]? = some b → vs[k]? = some v →
    BoundIs p frames ⟨v.rank.val, depth, v.layer.val, inst⟩ b v.declared

/-- The bindings that a frame has received are of the implicit parameters. -/
structure BindingsOk (p : Program) (frames : List Frame) (outer : List Binding) : Prop where
  count : outer.length = p.implicits.val.length
  bound : ∀ (g : Nat) pl, outer[g]? = some (.Place pl) → ∃ implicit,
    p.implicits.val[g]? = some implicit ∧ Valid p frames pl ∧
    HasType p pl.term implicit.declared ∧ HasRankBelow p pl.term implicit.rank ∧
    (implicit.applied = true → IsApply p pl.term)

/-- The depth of a frame, where it is among the frames: that of the providers of an instance is
more than that of what they are made from. -/
structure DepthOk (frames : List Frame) (i : Nat) (frame : Frame) (scope : Scope) : Prop where
  provider : ∀ d, scope = .Provider d → frame.depth.val = 2 * i
  application : ∀ d pl, scope = .Definition d → frame.origin = .Application pl →
    frame.depth.val = 2 * pl.frame.val + 1
  row : ∀ d pl j, scope = .Definition d → frame.origin = .Row pl j → ∃ caller,
    frames[pl.frame.val]? = some caller ∧ frame.depth = caller.depth
  predicate : ∀ pl, frame.origin = .Predicate pl → ∃ caller,
    frames[pl.frame.val]? = some caller ∧ frame.depth = caller.depth
  element : ∀ pl j, frame.origin = .Element pl j → ∃ caller,
    frames[pl.frame.val]? = some caller ∧ frame.depth = caller.depth
  bindings : ∀ (g : Nat) pl, frame.implicits.val[g]? = some (.Place pl) → pl.frame.val < i
  within : frame.depth.val ≤ 2 * i
  first : scope = .Root → frame.instance.val = 2
  root : ∀ d, scope = .Definition d → frame.origin = .Root → frame.depth.val = 0

/-- What every frame satisfies. -/
structure FrameOk (p : Program) (frames : List Frame) (i : Nat) (frame : Frame) (scope : Scope) :
    Prop where
  atScope : scopeAt p frame = some scope
  /-- The instance frame of its instance. -/
  instance' : ∀ d, definitionOf scope = some d → ∃ inst definition,
    frames[frame.instance.val]? = some inst ∧ inst.instance = frame.instance ∧
    p.definitions.val[d.val]? = some definition ∧ inst.scope = definition.scope ∧
    inst.part = frame.part ∧ inst.depth.val ≤ frame.depth.val
  own : ∀ d, scope = .Definition d → frame.instance.val = i
  bindings : BindingsOk p frames frame.implicits.val
  bounds : VariablesOk p frames frame.depth.val frame.instance.val (variablesOf p frame.scope)
    frame.variables.val
  deep : DepthOk frames i frame scope

/-- The invariant of the frames. -/
structure FramesOk (p : Program) (request : Request) (frames : List Frame) : Prop where
  root : IsRoot p frames
  each : ∀ (i : Nat) frame, frames[i]? = some frame → ∃ scope, FrameOk p frames i frame scope
  tree : FrameTree p request frames
  formed : ∀ k : Usize, k.val < frames.length → Formed p frames k

/-! ## The table -/

/-- What an entry is under any analyses that agree with the entries. -/
def Ruled (p : Program) (request : Request) (frames : List Frame) (entries : List Entry)
    (place : Place) (a : Reading) (reads : List Read) (term : Term) : Prop :=
  ∃ places, Reads entries reads places ∧
    ∀ α, Agree entries α → Rule p request frames α place a places term

/-- The invariant of the table. `pending` are the places without an entry for which frames are
made: of the parameters whose predicates are being read, of the list operators whose elements
are, of an application and of rows. -/
structure TableOk (p : Program) (layout : Layout) (request : Request)
    (pending : List Place) (frames : List Frame)
    (entries : List Entry) (slots : List (Option Usize)) : Prop where
  made : FramesOk p request frames
  bases : BasesOk p frames
  length : slots.length = (frames.map fun frame => sizeOf p frame.scope.val).sum
  valid : ∀ e ∈ entries, Valid p frames e.place
  slot : ∀ (i : Nat) (e : Entry), entries[i]? = some e →
    ∃ u : Usize, u.val = i ∧ slots[slotOf layout frames e.place]? = some (some u)
  entry : ∀ (n : Nat) (u : Usize), slots[n]? = some (some u) →
    ∃ e, entries[u.val]? = some e ∧ slotOf layout frames e.place = n
  wf : ∀ e ∈ entries, Wf (placesOf p frames) e.analysis
  typed : ∀ e ∈ entries, WellTyped p frames e.place e.analysis.outcome
  before : ∀ (i : Nat) (e : Entry), entries[i]? = some e → ∀ r ∈ e.reads.val, r.entry.val < i
  ruled : ∀ e ∈ entries, ∃ node, p.terms.val[e.place.term.val]? = some node ∧
    Ruled p request frames entries e.place (reading e.analysis) e.reads.val node.term
  origins : ∀ (i : Nat) frame place, frames[i]? = some frame →
    originPlace frame.origin = some place → (∃ e ∈ entries, e.place = place) ∨ place ∈ pending

/-- What is known of the program, the plan and the request. -/
structure Setting (plan : Plan) (request : Request) (owners : List intake.Owner) : Prop where
  size : Sized plan.program
  premises : ∀ site, failing plan.program site = none
  layout : IsLayout plan.program plan.layout
  bound : IsBound plan.program plan.limits.rows.val plan.bound.val
  small : plan.bound.val ≤ 1073741823
  instant : Calendar.ValidDate request.instant
  owners : OwnersOk plan.program plan.limits.rows.val request owners

abbrev TableIs (plan : Plan) (request : Request) (pending : List Place) (t : tables.Table) :
    Prop :=
  TableOk plan.program plan.layout request pending t.frames.val t.entries.val t.slots.val

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table}

theorem TableOk.unique (h : TableIs plan request pending t)
    {i j : Nat} {e e' : Entry}
    (hi : t.entries.val[i]? = some e) (hj : t.entries.val[j]? = some e')
    (hp : e.place = e'.place) : i = j := by
  obtain ⟨u, rfl, hu⟩ := h.slot i e hi
  obtain ⟨v, rfl, hv⟩ := h.slot j e' hj
  rw [hp, hv] at hu
  simp at hu
  rw [hu]

theorem TableOk.card (h : TableIs plan request pending t) :
    (placesOf plan.program t.frames.val).card ≤ Usize.max := by
  refine le_trans (placesOf_card _ _) ?_
  rw [← h.length]
  exact t.slots.property

theorem TableOk.agree (h : TableIs plan request pending t) :
    Agree t.entries.val (analysisAt t.entries.val) := by
  intro e he
  unfold analysisAt
  cases hf : t.entries.val.find? (fun x => x.place = e.place) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp) (hf e he)
  | some e' =>
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
    have := TableOk.unique h (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hp.symm
    subst this
    rfl

@[step]
theorem slot_spec (hs : Setting plan request owners) (h : TableIs plan request pending t)
    {pl : Place} (hv : Valid plan.program t.frames.val pl) :
    tables.slot plan.layout t pl ⦃ r => r.val = slotOf plan.layout t.frames.val pl ∧
      r.val < t.slots.val.length ⦄ := by
  unfold tables.slot
  obtain ⟨f, k, hf, hk, hsl, hlt⟩ := slot_bounds hs.layout hv
  have hb := slot_lt hs.layout h.bases hv
  rw [← h.length] at hb
  have hcap := t.slots.property
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨hkl, hke⟩ := List.getElem?_eq_some_iff.mp hk
  step as ⟨f', hf'⟩
  step as ⟨k', hk'⟩
  rw [hfe] at hf'
  rw [hke] at hk'
  subst hf' hk'
  step as ⟨r, hr⟩
  exact ⟨by rw [hr, hsl], by rw [hr, ← hsl]; exact hb⟩

/-- What `find` gives. -/
theorem find_spec (hs : Setting plan request owners) (h : TableIs plan request pending t)
    {pl : Place} (hv : Valid plan.program t.frames.val pl) :
    tables.find plan.layout t pl ⦃ r =>
      match r with
      | none => t.slots.val[slotOf plan.layout t.frames.val pl]? = some none
      | some u => ∃ e, t.entries.val[u.val]? = some e ∧ e.place = pl ⦄ := by
  unfold tables.find
  have hsp := slot_spec hs h hv
  step with hsp as ⟨s, hse, hlt⟩
  step as ⟨o, ho⟩
  have ho' : t.slots.val[slotOf plan.layout t.frames.val pl]? = some o := by
    rw [← hse, List.getElem?_eq_getElem hlt, ho]
  cases o with
  | none => simpa using ho'
  | some u =>
    simp only
    obtain ⟨e, he, hn⟩ := h.entry _ _ ho'
    refine ⟨e, he, ?_⟩
    exact slot_inj hs.layout h.bases (h.valid e (List.mem_of_getElem? he)) hv hn

@[step]
theorem with_read_spec (rs : alloc.vec.Vec Read) (u : Usize) (b : Bool)
    (h : rs.length < Usize.max) :
    tables.with_read rs u b ⦃ r => r.val = rs.val ++ [⟨u, b⟩] ⦄ := by
  unfold tables.with_read
  step*

/-- Reading the analysis of an entry. -/
theorem entry_index {u : Usize} {e : Entry} (h : t.entries.val[u.val]? = some e) :
    ∃ hl : u.val < t.entries.val.length, t.entries.val[u.val] = e := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨hl, he⟩

theorem index_entry {u : Usize} {e : Entry} (h : t.entries.val[u.val]? = some e) :
    alloc.vec.Vec.index_usize t.entries u ⦃ r => r = e ⦄ := by
  obtain ⟨hl, he⟩ := entry_index h
  step as ⟨r, hr⟩
  rw [hr, he]

end Lemma.Proofs
