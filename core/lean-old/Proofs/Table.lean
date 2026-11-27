import Proofs.Analyses
import Proofs.Slots

/-! The table of frames and entries (`core/src/evaluation/table.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table Specification

/-! ## Entries -/

/-- Analyses that agree with the entries. -/
def Agree (entries : List Entry) (α : Analyses) : Prop :=
  ∀ e ∈ entries, α e.place = out e.outcome

/-- The reads are these places. -/
def Reads (entries : List Entry) (reads : List Usize) (places : List Place) : Prop :=
  readPlaces entries reads = places.map some

theorem Agree.extend {es : List Entry} {e : Entry} {α : Analyses} (h : Agree (es ++ [e]) α) :
    Agree es α := fun x hx => h x (List.mem_append_left _ hx)

theorem readPlaces_extend {es : List Entry} (e : Entry) {rs : List Usize}
    (h : ∀ r ∈ rs, r.val < es.length) :
    readPlaces (es ++ [e]) rs = readPlaces es rs := by
  apply List.map_congr_left
  intro r hr
  rw [List.getElem?_append_left (h r hr)]

theorem Reads.scope {es : List Entry} {rs : List Usize} {ps : List Place}
    (h : Reads es rs ps) : ∀ r ∈ rs, r.val < es.length := by
  intro r hr
  have hm : (es[r.val]?).map (·.place) ∈ readPlaces es rs :=
    List.mem_map_of_mem hr
  rw [h, List.mem_map] at hm
  obtain ⟨x, -, hx⟩ := hm
  by_contra hn
  rw [List.getElem?_eq_none (by omega)] at hx
  simp at hx

theorem Reads.extend {es : List Entry} (e : Entry) {rs : List Usize} {ps : List Place}
    (h : Reads es rs ps) : Reads (es ++ [e]) rs ps := by
  unfold Reads
  rw [readPlaces_extend e h.scope]
  exact h

theorem Reads.nil (es : List Entry) : Reads es [] [] := rfl

theorem Reads.push {es : List Entry} {rs : List Usize} {ps : List Place}
    (h : Reads es rs ps) {u : Usize} {e : Entry} (he : es[u.val]? = some e) :
    Reads es (rs ++ [u]) (ps ++ [e.place]) := by
  unfold Reads readPlaces at *
  rw [List.map_append, List.map_append, h]
  simp [he]

theorem Reads.append {es : List Entry} {rs rs' : List Usize} {ps ps' : List Place}
    (h : Reads es rs ps) (h' : Reads es rs' ps') : Reads es (rs ++ rs') (ps ++ ps') := by
  unfold Reads readPlaces at *
  rw [List.map_append, List.map_append, h, h']

/-- The analysis of an entry is what any agreeing analyses give its place. -/
theorem Agree.at {es : List Entry} {α : Analyses} (h : Agree es α) {i : Nat} {e : Entry}
    (he : es[i]? = some e) : α e.place = outAt es i := by
  rw [h e (List.mem_of_getElem? he), outAt, he]

/-! ## The order of places (6.2) -/

/-- What is below the first key is below the second, which is of the same instance. -/
def _root_.Lemma.Specification.Key.AtMost (a b : Key) : Prop :=
  a.inst = b.inst ∧ a.depth ≤ b.depth ∧
    (a.rank < b.rank ∨ (a.rank = b.rank ∧ a.layer ≤ b.layer))

theorem _root_.Lemma.Specification.Key.Below.trans {a b c : Key} (h : a.Below b) (h' : b.Below c) : a.Below c := by
  unfold Key.Below at *; omega

theorem _root_.Lemma.Specification.Key.Below.irrefl (a : Key) : ¬ a.Below a := by unfold Key.Below; omega

theorem _root_.Lemma.Specification.Key.Below.atMost {a b c : Key} (h : a.Below b) (h' : b.AtMost c) : a.Below c := by
  unfold Key.Below Key.AtMost at *; omega

theorem _root_.Lemma.Specification.Key.AtMost.refl (a : Key) : a.AtMost a := by unfold Key.AtMost; omega

theorem _root_.Lemma.Specification.Key.AtMost.trans {a b c : Key} (h : a.AtMost b) (h' : b.AtMost c) : a.AtMost c := by
  unfold Key.AtMost at *; omega

/-- The key of the value of a parameter before its predicates. -/
noncomputable abbrev rawKey (p : Program) (parameter : Parameter) (frame : Frame)
    (place : Place) : Key :=
  ⟨(levelAt p parameter.term).rank.val, frame.depth.val, 0, place.frame.val⟩

theorem keyAt_eq {p : Program} {frames : List Frame} {pl : Place} {f : Frame}
    (hf : frames[pl.frame.val]? = some f) : keyAt p frames pl = keyOf p pl.term f := by
  unfold keyAt; rw [hf]

theorem keyAt_extend {p : Program} {frames : List Frame} {pl : Place} (more : List Frame)
    (h : Valid p frames pl) : keyAt p (frames ++ more) pl = keyAt p frames pl := by
  obtain ⟨f, node, hf, hn, -⟩ := h
  rw [keyAt_eq hf, keyAt_eq]
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1, hf]

/-! ## Values (7.13) -/

theorem item_endItem (e : End) : item (endItem e) = endVal e := by cases e <;> rfl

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

theorem _root_.Lemma.Specification.Declares.fits {p : Program} {a b : MeasureType} {d : Usize} (h : Declares p a d)
    (hu : UnitsFit a b) : Declares p b d :=
  ⟨hu.1 ▸ h.1, fun u hm => hu.1 ▸ h.2 u (hu.2 u hm)⟩

/-- A value without an owner is of every type whose values need none. -/
theorem _root_.Lemma.Specification.OwnerIs.unowned {p : Program} {frames : List Frame} {m : MeasureType}
    (h : m.owned = .None ∨ m.owned = .Several) : OwnerIs p frames m none := by
  unfold OwnerIs
  rcases h with h | h <;> rw [h]
  exact fun w hw => by simp at hw

theorem _root_.Lemma.Specification.OwnerIs.by' {p : Program} {frames : List Frame} {m : MeasureType} {o : Option Usize}
    {path : Path} (h : OwnerIs p frames m o) (hp : m.owned = .By path) :
    ∃ w f d, o = some w ∧ frames[w.val]? = some f ∧ scopeAt p f = some (.Definition d) ∧
      Declares p m d ∧ d ∈ path.definitions.val := by
  unfold OwnerIs at h
  rw [hp] at h
  exact h

theorem _root_.Lemma.Specification.OwnerIs.none {p : Program} {frames : List Frame} {m : MeasureType} {o : Option Usize}
    (h : OwnerIs p frames m o) (hp : m.owned = .None) : o = none := by
  unfold OwnerIs at h
  rw [hp] at h
  exact h

/-- The owner of a value of any origin. -/
theorem _root_.Lemma.Specification.OwnerIs.declares {p : Program} {frames : List Frame} {m : MeasureType} {w : Usize}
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

theorem _root_.Lemma.Specification.OwnerIs.within {p : Program} {frames : List Frame} {o : Option Usize} {a b : MeasureType}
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

theorem _root_.Lemma.Specification.OwnerIs.lift {p : Program} {frames : List Frame} {o : Option Usize} {a b : MeasureType}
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
  | index hx => cases h' with
    | index hx' => exact .index ⟨hx.1.trans hx'.1, fun d hd => hx'.2.1 d (hx.2.1 d hd),
        hx.2.2.trans hx'.2.2⟩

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

theorem _root_.Lemma.Specification.IndexIs.lift {p : Program} {frames : List Frame}
    {x : evaluation.values.Index} {T T' : IndexType} (h : IndexIs p frames x T) (hs : IndexFits T T') :
    IndexIs p frames x T' where
  length := h.length.trans hs.1
  rows e he := by
    obtain ⟨frame, d, h1, h2, h3⟩ := h.rows e he
    exact ⟨frame, d, h1, h2, hs.2.1 d h3⟩
  keys e he := hs.2.2 ▸ h.keys e he
  positions := h.positions
  comparable := h.comparable
  distinct := h.distinct
  ascending := h.ascending

/-- A value of a type is one of a greater type, read elsewhere: in the same instance, or at a type
without rows. -/
theorem _root_.Lemma.Specification.ItemIs.lift {p : Program} {frames : List Frame} {i i' : Nat} {v : Item} {T T' : Base}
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
  | index hx => cases hs with
    | index hf => exact .index (hx.lift hf)

/-- An end of a range of measures is a measure. -/
theorem _root_.Lemma.Specification.ItemIs.end_measure {p : Program} {frames : List Frame} {i : Nat} {e : End}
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

theorem _root_.Lemma.Specification.ItemIs.within {p : Program} {frames : List Frame} {i i' : Nat} {v : Item} {T T' : Base}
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

theorem _root_.Lemma.Specification.PlaceIs.within {p : Program} {frames : List Frame} {k k' : Key} {pl : Place} {T T' : Base}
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

theorem _root_.Lemma.Specification.PlaceIs.lift {p : Program} {frames : List Frame} {k k' : Key} {pl : Place} {T T' : Base}
    (h : PlaceIs p frames k pl T) (hk : ∀ x : Key, x.Below k → x.Below k') (hs : BaseFits T T')
    (hi : (∀ d, T' ≠ .Row d) ∨ k.inst = k'.inst) : PlaceIs p frames k' pl T' :=
  h.within hk (.fits hs) hi

theorem _root_.Lemma.Specification.ElementIs.within {p : Program} {frames : List Frame} {k k' : Key} {e : Element}
    {T T' : Base} (h : ElementIs p frames k e T) (hk : ∀ x : Key, x.Below k → x.Below k')
    (hs : BaseWithin T T') (hi : (∀ d, T' ≠ .Row d) ∨ k.inst = k'.inst) :
    ElementIs p frames k' e T' := by
  cases h with
  | ready h => exact .ready (h.within hs hi)
  | place h => exact .place (h.within hk hs hi)

theorem _root_.Lemma.Specification.ElementIs.lift {p : Program} {frames : List Frame} {k k' : Key} {e : Element} {T T' : Base}
    (h : ElementIs p frames k e T) (hk : ∀ x : Key, x.Below k → x.Below k') (hs : BaseFits T T')
    (hi : (∀ d, T' ≠ .Row d) ∨ k.inst = k'.inst) : ElementIs p frames k' e T' :=
  h.within hk (.fits hs) hi

/-- A value of a type is one of another that its values are within. -/
theorem _root_.Lemma.Specification.ValueIs.within {p : Program} {frames : List Frame} {k k' : Key} {v : Value} {T T' : Ty}
    (h : ValueIs p frames k v T) (hk : ∀ x : Key, x.Below k → x.Below k')
    (hl : ListFits T.list T'.list) (hb : BaseWithin T.base T'.base)
    (hi : Rowless T' ∨ k.inst = k'.inst) : ValueIs p frames k' v T' := by
  cases h with
  | item hn h => exact .item ((listFits_none hl).mp hn) (h.within hb hi)
  | list hn hlen h =>
    exact .list (fun h => hn ((listFits_none hl).mpr h)) (hlen.trans (lengthOf_fits hl))
      fun e he => (h e he).within hk hb hi

theorem _root_.Lemma.Specification.ValueIs.lift {p : Program} {frames : List Frame} {k k' : Key} {v : Value} {T T' : Ty}
    (h : ValueIs p frames k v T) (hk : ∀ x : Key, x.Below k → x.Below k') (hs : Subtype T T')
    (hi : Rowless T' ∨ k.inst = k'.inst) : ValueIs p frames k' v T' :=
  h.within hk hs.1 (.fits hs.2) hi

theorem _root_.Lemma.Specification.ValueIs.subtype {p : Program} {frames : List Frame} {k : Key} {v : Value} {T T' : Ty}
    (h : ValueIs p frames k v T) (hs : Subtype T T') : ValueIs p frames k v T' :=
  h.lift (fun _ hx => hx) hs (.inr rfl)

theorem _root_.Lemma.Specification.OutcomeIs.lift {p : Program} {frames : List Frame} {k k' : Key} {o : Outcome} {T T' : Ty}
    (h : OutcomeIs p frames k o T) (hk : ∀ x : Key, x.Below k → x.Below k') (hs : Subtype T T')
    (hi : Rowless T' ∨ k.inst = k'.inst) : OutcomeIs p frames k' o T' :=
  fun v hv => (h v hv).lift hk hs hi

theorem _root_.Lemma.Specification.OutcomeIs.subtype {p : Program} {frames : List Frame} {k : Key} {o : Outcome} {T T' : Ty}
    (h : OutcomeIs p frames k o T) (hs : Subtype T T') : OutcomeIs p frames k o T' :=
  fun v hv => (h v hv).subtype hs

theorem _root_.Lemma.Specification.OutcomeIs.veto {p : Program} {frames : List Frame} {k : Key} {m : Message} {T : Ty} :
    OutcomeIs p frames k (.Veto m) T := fun v hv => by simp at hv

theorem _root_.Lemma.Specification.OutcomeIs.waits {p : Program} {frames : List Frame} {k : Key}
    {ns : alloc.vec.Vec Need} {T : Ty} : OutcomeIs p frames k (.Waits ns) T := fun v hv => by simp at hv

theorem _root_.Lemma.Specification.BoundIs.lift {p : Program} {frames : List Frame} {k k' : Key} {b : Bound} {T T' : Ty}
    (h : BoundIs p frames k b T) (hk : ∀ x : Key, x.Below k → x.Below k') (hs : Subtype T T')
    (hi : Rowless T' ∨ k.inst = k'.inst) : BoundIs p frames k' b T' := by
  cases h with
  | ready h => exact .ready (h.lift hk hs hi)
  | place hl h => exact .place ((listFits_none hs.1).mp hl) (h.lift hk hs.2 hi)

theorem get_extend {α : Type} {l : List α} {i : Nat} {a : α} (more : List α)
    (h : l[i]? = some a) : (l ++ more)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

theorem _root_.Lemma.Specification.OwnerIs.extend {p : Program} {frames : List Frame} {m : MeasureType} {o : Option Usize}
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

theorem _root_.Lemma.Specification.ItemIs.extend {p : Program} {frames : List Frame} {i : Nat} {v : Item} {T : Base}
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
  | index hx =>
    refine .index { hx with rows := fun e he => ?_ }
    obtain ⟨frame, d, h1, h2, h3⟩ := hx.rows e he
    exact ⟨frame, d, get_extend more h1, h2, h3⟩

theorem _root_.Lemma.Specification.PlaceIs.extend {p : Program} {frames : List Frame} {k : Key} {pl : Place} {T : Base}
    (more : List Frame) (h : PlaceIs p frames k pl T) : PlaceIs p (frames ++ more) k pl T where
  valid := h.valid.extend more
  below := by rw [keyAt_extend more h.valid]; exact h.below
  typed := h.typed
  read := h.read
  row d hd := by rw [keyAt_extend more h.valid]; exact h.row d hd

theorem _root_.Lemma.Specification.ElementIs.extend {p : Program} {frames : List Frame} {k : Key} {e : Element} {T : Base}
    (more : List Frame) (h : ElementIs p frames k e T) : ElementIs p (frames ++ more) k e T := by
  cases h with
  | ready h => exact .ready (h.extend more)
  | place h => exact .place (h.extend more)

theorem _root_.Lemma.Specification.ValueIs.extend {p : Program} {frames : List Frame} {k : Key} {v : Value} {T : Ty}
    (more : List Frame) (h : ValueIs p frames k v T) : ValueIs p (frames ++ more) k v T := by
  cases h with
  | item hl h => exact .item hl (h.extend more)
  | list hl hn h => exact .list hl hn fun e he => (h e he).extend more

theorem _root_.Lemma.Specification.BoundIs.extend {p : Program} {frames : List Frame} {k : Key} {b : Bound} {T : Ty}
    (more : List Frame) (h : BoundIs p frames k b T) : BoundIs p (frames ++ more) k b T := by
  cases h with
  | ready h => exact .ready (h.extend more)
  | place hl h => exact .place hl (h.extend more)

theorem _root_.Lemma.Specification.OutcomeIs.extend {p : Program} {frames : List Frame} {k : Key} {o : Outcome} {T : Ty}
    (more : List Frame) (h : OutcomeIs p frames k o T) : OutcomeIs p (frames ++ more) k o T :=
  fun v hv => (h v hv).extend more

/-! ## Frames -/

/-- The invariant of the frames. -/
structure FramesOk (p : Program) (request : Request) (frames : List Frame) : Prop where
  root : IsRoot p frames
  each : ∀ (i : Nat) frame, frames[i]? = some frame → ∃ scope, FrameOk p frames i frame scope
  tree : FrameTree p request frames
  formed : ∀ k : Usize, k.val < frames.length → Formed p frames k

/-! ## What frames are made of -/

/-- The entry at the index is before every entry in the frame. -/
def Precedes (entries : List Entry) (n k : Nat) : Prop :=
  ∀ (m : Nat) (e : Entry), entries[m]? = some e → e.place.frame.val = k → n < m

/-- The entry at the index is of the place, with the value, and before every entry in the frame. -/
structure Feeds (entries : List Entry) (k n : Nat) (pl : Place) (v : Val) : Prop where
  entry : ∃ e, entries[n]? = some e ∧ e.place = pl ∧ out e.outcome = .value v
  before : Precedes entries n k

/-- The frame is of an element of the list that the list operator of the place reads. -/
def ElementBorn (p : Program) (frames : List Frame) (entries : List Entry) (k : Usize) (pl : Place)
    (j : Usize) : Prop :=
  ∃ node each n es x, p.terms.val[pl.term.val]? = some node ∧ node.term = .Each each ∧
    Feeds entries k.val n ⟨pl.frame, each.list⟩ (.list es) ∧ es[j.val]? = some x ∧
    IsElement frames k pl j each.scope x

/-- The frame is for the predicates of a value that the parameter of the place reads. -/
def PredicateBorn (p : Program) (request : Request) (frames : List Frame) (entries : List Entry)
    (k : Usize) (pl : Place) : Prop :=
  ∃ frame d definition x parameter s n v, frames[pl.frame.val]? = some frame ∧
    scopeAt p frame = some (.Definition d) ∧ p.definitions.val[d.val]? = some definition ∧
    definition.parameters.val[x.val]? = some parameter ∧ pl.term = parameter.term ∧
    (∀ α, (Specification.raw p request α frame parameter pl x).reads = [s]) ∧
    Feeds entries k.val n s v ∧ IsPredicate frames k pl parameter.scope v

/-- What a frame is made of. -/
structure FrameBorn (p : Program) (request : Request) (frames : List Frame) (entries : List Entry)
    (k : Usize) (frame : Frame) : Prop where
  element : ∀ pl j, frame.origin = .Element pl j → ElementBorn p frames entries k pl j
  predicate : ∀ pl, frame.origin = .Predicate pl → PredicateBorn p request frames entries k pl

/-- What every frame is made of. -/
def Born (p : Program) (request : Request) (frames : List Frame) (entries : List Entry) : Prop :=
  ∀ (k : Usize) frame, frames[k.val]? = some frame → FrameBorn p request frames entries k frame

/-- A place with a value has an entry. -/
theorem analysisAt_value {entries : List Entry} {pl : Place} {v : Val}
    (h : analysisAt entries pl = .value v) : ∃ e ∈ entries, e.place = pl ∧
      out e.outcome = .value v := by
  unfold analysisAt at h
  split at h
  · rename_i e he
    exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, h⟩
  · simp at h

/-- What a parameter is before its predicates is the outcome of one place. -/
theorem raw_place (p : Program) (request : Request) (frame : Frame) (parameter : Parameter)
    (place : Place) (x : Usize) : ∃ s, ∀ α,
      (Specification.raw p request α frame parameter place x).outcome = α s ∧
      (Specification.raw p request α frame parameter place x).reads = [s] := by
  unfold Specification.raw
  cases argumentPlace p frame place.frame x with
  | some a => exact ⟨a, fun α => ⟨rfl, rfl⟩⟩
  | none =>
    cases provided request frame x with
    | some g => exact ⟨_, fun α => ⟨rfl, rfl⟩⟩
    | none =>
      cases parameter.default with
      | some t => exact ⟨_, fun α => ⟨rfl, rfl⟩⟩
      | none => exact ⟨_, fun α => ⟨rfl, rfl⟩⟩

open Classical in
/-- The request gives the value of a parameter. -/
noncomputable def isProvided (p : Program) (request : Request) (frame : Frame) (place : Place)
    (x : Usize) : Bool :=
  decide (argumentPlace p frame place.frame x = none ∧ provided request frame x ≠ none)

theorem raw_isProvided (p : Program) (request : Request) (α : Analyses) (frame : Frame)
    (parameter : Parameter) (place : Place) (x : Usize) :
    (Specification.raw p request α frame parameter place x).provided =
      isProvided p request frame place x := by
  unfold Specification.raw isProvided
  cases argumentPlace p frame place.frame x with
  | some a => simp
  | none =>
    cases provided request frame x with
    | some g => simp
    | none => cases parameter.default <;> simp

/-! ## What can be waited for -/

/-- The needs of a frame: what predicates with the frame can refuse. -/
def refusalsOf (p : Program) (f : Frame) : List Need :=
  match f.origin, scopeAt p f with
  | .Predicate pl, some (.Predicate d x) => match scopeParameter p (.Definition d) x with
    | some parameter => if parameter.scope = f.scope then
        parameter.predicates.val.map fun c => ⟨pl, .Refused c.message⟩ else []
    | none => []
  | _, _ => []

/-- The needs of frames: their places without a value, and what predicates can refuse. -/
noncomputable def needsOf (p : Program) (frames : List Frame) : Universe :=
  open Classical in
  (placesOf p frames).image (fun pl => ⟨pl, .Missing⟩) ∪
    (placesOf p frames).image (fun pl => ⟨pl, .Shape⟩) ∪ (frames.flatMap (refusalsOf p)).toFinset

theorem needsOf_missing {p : Program} {frames : List Frame} {pl : Place} (h : Valid p frames pl) :
    (⟨pl, .Missing⟩ : Need) ∈ needsOf p frames := by
  classical
  unfold needsOf
  simp [mem_placesOf h]

theorem needsOf_shape {p : Program} {frames : List Frame} {pl : Place} (h : Valid p frames pl) :
    (⟨pl, .Shape⟩ : Need) ∈ needsOf p frames := by
  classical
  unfold needsOf
  simp [mem_placesOf h]

theorem needsOf_refused {p : Program} {frames : List Frame} {k : Nat} {f : Frame} {pl : Place}
    {d x : Usize} {parameter : Parameter} {c : ir.program.Predicate} (hf : frames[k]? = some f)
    (ho : f.origin = .Predicate pl) (hs : scopeAt p f = some (.Predicate d x))
    (hp : scopeParameter p (.Definition d) x = some parameter) (hsc : parameter.scope = f.scope)
    (hc : c ∈ parameter.predicates.val) : (⟨pl, .Refused c.message⟩ : Need) ∈ needsOf p frames := by
  classical
  unfold needsOf
  refine Finset.mem_union_right _ ?_
  rw [List.mem_toFinset, List.mem_flatMap]
  refine ⟨f, List.mem_of_getElem? hf, ?_⟩
  unfold refusalsOf
  simp only [ho, hs, hp, ite_eq_left hsc]
  exact List.mem_map_of_mem hc

theorem needsOf_mono (p : Program) (frames more : List Frame) :
    needsOf p frames ⊆ needsOf p (frames ++ more) := by
  classical
  unfold needsOf
  refine Finset.union_subset_union (Finset.union_subset_union ?_ ?_) ?_
  · exact Finset.image_subset_image (placesOf_mono p frames more)
  · exact Finset.image_subset_image (placesOf_mono p frames more)
  · intro n hn
    rw [List.mem_toFinset] at hn ⊢
    rw [List.flatMap_append]
    exact List.mem_append_left _ hn

theorem needsOf_card {p : Program} {frames : List Frame}
    (h : ∀ D ∈ p.definitions.val, ∀ x ∈ D.parameters.val,
      x.predicates.val.length ≤ sizeOf p x.scope.val) :
    (needsOf p frames).card ≤ 3 * (frames.map fun frame => sizeOf p frame.scope.val).sum := by
  classical
  have h1 := placesOf_card p frames
  have h2 : (frames.flatMap (refusalsOf p)).length ≤
      (frames.map fun frame => sizeOf p frame.scope.val).sum := by
    rw [List.length_flatMap]
    refine List.sum_le_sum fun f _ => ?_
    unfold refusalsOf
    split
    · rename_i pl d x ho hs
      split
      · rename_i parameter hp
        split_ifs with hsc
        · rw [List.length_map, ← hsc]
          simp only [scopeParameter, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
          obtain ⟨D, hD, hx⟩ := hp
          exact h D (List.mem_of_getElem? hD) parameter (List.mem_of_getElem? hx)
        · simp
      · simp
    · simp
  unfold needsOf
  have h3 := Finset.card_union_le ((placesOf p frames).image (fun pl => (⟨pl, .Missing⟩ : Need)) ∪
    (placesOf p frames).image (fun pl => ⟨pl, .Shape⟩)) (frames.flatMap (refusalsOf p)).toFinset
  have h4 := Finset.card_union_le ((placesOf p frames).image (fun pl => (⟨pl, .Missing⟩ : Need)))
    ((placesOf p frames).image (fun pl => ⟨pl, .Shape⟩))
  have h5 : ((placesOf p frames).image (fun pl => (⟨pl, .Missing⟩ : Need))).card ≤ _ :=
    Finset.card_image_le
  have h6 : ((placesOf p frames).image (fun pl => (⟨pl, .Shape⟩ : Need))).card ≤ _ :=
    Finset.card_image_le
  have h7 := List.toFinset_card_le (frames.flatMap (refusalsOf p))
  omega

/-! ## The table -/

/-- What an entry is under any analyses that agree with the entries. -/
def Ruled (p : Program) (request : Request) (frames : List Frame) (entries : List Entry)
    (place : Place) (a : Out) (reads : List Usize) (term : Term) : Prop :=
  ∃ places, Reads entries reads places ∧
    ∀ α, Agree entries α → Rule p request frames α place a places term

/-- The invariant of the table. `pending` are the places without an entry for which frames are
made: of the parameters whose predicates are being read, of the list operators whose elements
are, of an application and of rows. -/
structure TableOk (p : Program) (layout : Layout) (request : Request)
    (pending : List Place) (frames : List Frame) (bases : List Usize)
    (entries : List Entry) (slots : List (Option Usize)) : Prop where
  made : FramesOk p request frames
  bases : BasesOk p frames bases
  length : slots.length = (frames.map fun frame => sizeOf p frame.scope.val).sum
  valid : ∀ e ∈ entries, Valid p frames e.place
  slot : ∀ (i : Nat) (e : Entry), entries[i]? = some e →
    ∃ u : Usize, u.val = i ∧ slots[slotOf p layout frames e.place]? = some (some u)
  entry : ∀ (n : Nat) (u : Usize), slots[n]? = some (some u) →
    ∃ e, entries[u.val]? = some e ∧ slotOf p layout frames e.place = n
  wf : ∀ e ∈ entries, Wf (needsOf p frames) e.outcome
  typed : ∀ e ∈ entries, WellTyped p frames e.place e.outcome
  before : ∀ (i : Nat) (e : Entry), entries[i]? = some e → ∀ r ∈ e.reads.val, r.val < i
  ruled : ∀ e ∈ entries, ∃ node, p.terms.val[e.place.term.val]? = some node ∧
    Ruled p request frames entries e.place (out e.outcome) e.reads.val node.term
  origins : ∀ (i : Nat) frame place, frames[i]? = some frame →
    originPlace frame.origin = some place → (∃ e ∈ entries, e.place = place) ∨ place ∈ pending
  born : Born p request frames entries

/-- What is known of the program, the plan and the request. -/
structure Setting (plan : Plan) (request : Request) (owners : List evaluation.intake.Owner) : Prop where
  size : Sized plan.program
  premises : Premises plan.program
  layout : IsLayout plan.program plan.layout
  bound : IsBound plan.program plan.limits.rows.val plan.bound.val
  small : plan.bound.val ≤ 1073741823
  instant : Calendar.ValidDate request.instant
  /-- A parameter has no more predicates than the scope of their conditions has terms. -/
  conditions : ∀ D ∈ plan.program.definitions.val, ∀ x ∈ D.parameters.val,
    x.predicates.val.length ≤ sizeOf plan.program x.scope.val
  owners : OwnersOk plan.program plan.limits.rows.val request owners

abbrev TableIs (plan : Plan) (request : Request) (pending : List Place) (t : evaluation.table.Table) :
    Prop :=
  TableOk plan.program plan.layout request pending t.frames.val t.bases.val t.entries.val
    t.slots.val

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {t : evaluation.table.Table}

theorem TableOk.unique (h : TableIs plan request pending t)
    {i j : Nat} {e e' : Entry}
    (hi : t.entries.val[i]? = some e) (hj : t.entries.val[j]? = some e')
    (hp : e.place = e'.place) : i = j := by
  obtain ⟨u, rfl, hu⟩ := h.slot i e hi
  obtain ⟨v, rfl, hv⟩ := h.slot j e' hj
  rw [hp, hv] at hu
  simp at hu
  rw [hu]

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
    evaluation.table.slot plan.layout t pl ⦃ r => r.val = slotOf plan.program plan.layout t.frames.val pl ∧
      r.val < t.slots.val.length ⦄ := by
  unfold evaluation.table.slot
  obtain ⟨f, k, hf, hk, hsl, hlt⟩ := slot_bounds hs.layout hv
  have hb := slot_lt hs.layout hv
  rw [← h.length] at hb
  have hcap := t.slots.property
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨hkl, hke⟩ := List.getElem?_eq_some_iff.mp hk
  have hbl : pl.frame.val < t.bases.val.length := by rw [h.bases.count]; exact hfl
  step as ⟨b, hb'⟩
  have hbe := h.bases.base pl.frame.val b (by rw [hb', List.getElem?_eq_getElem hbl])
  step as ⟨k', hk'⟩
  rw [hke] at hk'
  subst hk'
  step as ⟨r, hr⟩
  exact ⟨by rw [hr, hsl, hbe], by rw [hr, hbe, ← hsl]; exact hb⟩

/-- What `find` gives. -/
theorem find_spec (hs : Setting plan request owners) (h : TableIs plan request pending t)
    {pl : Place} (hv : Valid plan.program t.frames.val pl) :
    evaluation.table.find plan.layout t pl ⦃ r =>
      match r with
      | none => t.slots.val[slotOf plan.program plan.layout t.frames.val pl]? = some none
      | some u => ∃ e, t.entries.val[u.val]? = some e ∧ e.place = pl ⦄ := by
  unfold evaluation.table.find
  have hsp := slot_spec hs h hv
  step with hsp as ⟨s, hse, hlt⟩
  step as ⟨o, ho⟩
  have ho' : t.slots.val[slotOf plan.program plan.layout t.frames.val pl]? = some o := by
    rw [← hse, List.getElem?_eq_getElem hlt, ho]
  cases o with
  | none => simpa using ho'
  | some u =>
    simp only
    obtain ⟨e, he, hn⟩ := h.entry _ _ ho'
    refine ⟨e, he, ?_⟩
    exact slot_inj hs.layout (h.valid e (List.mem_of_getElem? he)) hv hn

/-- Reading an entry. -/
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
