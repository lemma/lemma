import Proofs.Machine
import Proofs.StabilityFrames
import Proofs.Room
import Specification.Sweeps

/-! The swept places (`core/src/evaluation/sweep.rs`, `CORE.md` 10.4). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.sweep Specification

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner}

/-! ## What values hold -/

theorem holds_extend {p : Program} {frames : List Frame} {v : Val} {pl : Place}
    (more : List Frame) (h : Holds p frames v pl) : Holds p (frames ++ more) v pl := by
  induction h with
  | element hm => exact .element hm
  | item hm _ ih => exact .item hm ih
  | field hd hf => exact .field (definitionAt_extend more hd) hf

/-- The frame of an instance that a value of a type is. -/
theorem _root_.Lemma.Specification.ItemIs.instance_frame {p : Program} {frames : List Frame} {i : Nat} {w : Usize} {T : Base}
    (h : ItemIs p frames i (.Instance w) T) : ∃ frame d, frames[w.val]? = some frame ∧
      scopeAt p frame = some (.Definition d) := by
  cases h with
  | instance' h1 h2 h3 => exact ⟨_, _, h1, h2⟩
  | row h1 h2 => exact ⟨_, _, h1, h2⟩

theorem item_holds {p : Program} {frames : List Frame} {i : Item} {pl : Place}
    (h : Holds p frames (item i) pl) : ∃ w definition f, i = .Instance w ∧
      definitionAt p frames w = some definition ∧ f ∈ fields definition ∧
      pl = ⟨w, f.2.2⟩ := by
  cases i with
  | Instance w =>
    generalize hv : item (.Instance w) = v at h
    cases h with
    | field hd hf =>
      simp only [item, Val.instance.injEq] at hv
      subst hv
      exact ⟨_, _, _, rfl, hd, hf, rfl⟩
    | element _ => simp [item] at hv
    | item _ _ => simp [item] at hv
  | _ => cases h

theorem list_holds {p : Program} {frames : List Frame} {es : List Element} {pl : Place}
    (h : Holds p frames (.list (es.map element)) pl) : ∃ e ∈ es, e = .Place pl ∨
      ∃ i, e = .Ready i ∧ Holds p frames (item i) pl := by
  cases h with
  | element hm =>
    obtain ⟨e, he, hx⟩ := List.mem_map.mp hm
    cases e with
    | Ready i => simp [element] at hx
    | Place q =>
      simp only [element, Thunk.place.injEq] at hx
      exact ⟨_, he, .inl (by rw [hx])⟩
  | item hm hi =>
    obtain ⟨e, he, hx⟩ := List.mem_map.mp hm
    cases e with
    | Ready i =>
      simp only [element, Thunk.ready.injEq] at hx
      exact ⟨_, he, .inr ⟨i, rfl, hx ▸ hi⟩⟩
    | Place q => simp [element] at hx

/-- The instances that an item is have frames. -/
def ItemFrames (p : Program) (frames : List Frame) (i : Item) : Prop :=
  ∀ w, i = .Instance w → ∃ frame d, frames[w.val]? = some frame ∧
    scopeAt p frame = some (.Definition d)

/-- The instances that a value holds have frames, and the places that it holds are valid. -/
def ValueFrames (p : Program) (frames : List Frame) : Value → Prop
  | .Item i => ItemFrames p frames i
  | .List es => ∀ e ∈ es.val, (∀ i, e = .Ready i → ItemFrames p frames i) ∧
      ∀ pl, e = .Place pl → Valid p frames pl

theorem _root_.Lemma.Specification.ItemIs.frames {p : Program} {frames : List Frame} {n : Nat} {i : Item} {T : Base}
    (h : ItemIs p frames n i T) : ItemFrames p frames i := by
  rintro w rfl
  exact h.instance_frame

theorem _root_.Lemma.Specification.ValueIs.frames {p : Program} {frames : List Frame} {k : Key} {v : Value} {T : Ty}
    (h : ValueIs p frames k v T) : ValueFrames p frames v := by
  cases h with
  | item _ h => exact h.frames
  | list _ _ h =>
    intro e he
    refine ⟨?_, ?_⟩
    · rintro i rfl
      cases h _ he with
      | ready hi => exact hi.frames
    · rintro pl rfl
      cases h _ he with
      | place hp => exact hp.valid

/-- What an item holds does not change as frames are made. -/
theorem item_holds_base {p : Program} {frames more : List Frame} {i : Item} {pl : Place}
    (hi : ItemFrames p frames i) (h : Holds p (frames ++ more) (item i) pl) :
    Holds p frames (item i) pl := by
  obtain ⟨w, definition, f, rfl, hd, hf, rfl⟩ := item_holds h
  obtain ⟨frame, d, h1, h2⟩ := hi w rfl
  refine .field ?_ hf
  unfold definitionAt at hd ⊢
  rw [get_extend more h1] at hd
  rw [h1]
  exact hd

/-- What a value holds does not change as frames are made. -/
theorem value_holds_base {p : Program} {frames more : List Frame} {v : Value} {pl : Place}
    (hv : ValueFrames p frames v) (h : Holds p (frames ++ more) (val v) pl) :
    Holds p frames (val v) pl := by
  cases v with
  | Item i => exact item_holds_base hv h
  | List es =>
    obtain ⟨e, he, rfl | ⟨i, rfl, hi⟩⟩ := list_holds h
    · exact .element (List.mem_map.mpr ⟨_, he, rfl⟩)
    · exact .item (List.mem_map.mpr ⟨_, he, rfl⟩) (item_holds_base ((hv _ he).1 i rfl) hi)

/-! ## Sweeping -/

/-- The answer that a sweep has so far. -/
def answerOf (s : Sweeping) : Answer := ⟨s.table.frames, s.table.entries, s.swept⟩

/-- The invariant of a sweep. -/
structure Marking (plan : Plan) (request : Request) (s : Sweeping) : Prop where
  table : TableIs plan request [] s.table
  nodup : s.swept.val.Nodup
  marks : s.marks.val.length ≤ s.table.entries.val.length
  marked : ∀ n : Usize, s.marks.val[n.val]? = some true ↔ n ∈ s.swept.val
  made : ∀ (k : Nat) (n : Usize), s.swept.val[k]? = some n → ∃ e,
    s.table.entries.val[n.val]? = some e ∧ SweptBy plan.program (answerOf s) k e.place

/-- A sweep in which every entry is swept, or read by a later one. -/
structure SweepingOk (plan : Plan) (request : Request) (s : Sweeping) : Prop
    extends Marking plan request s where
  needed : ∀ i < s.table.entries.val.length,
    (∃ n ∈ s.swept.val, n.val = i) ∨ ReadLater s.table.entries.val i

/-- A sweep that goes on. -/
structure Grows (s s' : Sweeping) : Prop where
  frames : s.table.frames.val <+: s'.table.frames.val
  entries : s.table.entries.val <+: s'.table.entries.val
  swept : s.swept.val <+: s'.swept.val

theorem Grows.refl (s : Sweeping) : Grows s s :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩

theorem Grows.trans {a b c : Sweeping} (h : Grows a b) (h' : Grows b c) : Grows a c :=
  ⟨h.frames.trans h'.frames, h.entries.trans h'.entries, h.swept.trans h'.swept⟩

theorem get_prefix {α : Type} {l l' : List α} (h : l <+: l') {i : Nat} {a : α}
    (ha : l[i]? = some a) : l'[i]? = some a := by
  obtain ⟨more, rfl⟩ := h
  exact get_extend more ha

theorem Grows.sweptAt {s s' : Sweeping} (h : Grows s s') {pl : Place}
    (hp : SweptAt (answerOf s) pl) : SweptAt (answerOf s') pl := by
  obtain ⟨n, hn, hx⟩ := hp
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hx
  refine ⟨n, h.swept.subset hn, ?_⟩
  have : (answerOf s').entries.val[n.val]? = some e := get_prefix h.entries he
  rw [this]
  rfl

theorem Grows.holds {s s' : Sweeping} (h : Grows s s') {p : Program} {v : Val} {pl : Place}
    (hp : Holds p s.table.frames.val v pl) : Holds p s'.table.frames.val v pl := by
  obtain ⟨more, hm⟩ := h.frames
  rw [← hm]
  exact holds_extend more hp

theorem Grows.sweptBy {s s' : Sweeping} (h : Grows s s') {p : Program} {k k' : Nat} (hk : k ≤ k')
    {pl : Place} (hp : SweptBy p (answerOf s) k pl) : SweptBy p (answerOf s') k' pl := by
  rcases hp with hp | ⟨j, n, e, v, hj, hn, he, ho, hh⟩
  · exact .inl hp
  · exact .inr ⟨j, n, e, v, by omega, get_prefix h.swept hn, get_prefix h.entries he, ho,
      h.holds hh⟩

/-- A place that is to be swept. -/
def ToSweep (plan : Plan) (s : Sweeping) (pl : Place) : Prop :=
  Valid plan.program s.table.frames.val pl ∧
    SweptBy plan.program (answerOf s) s.swept.val.length pl

theorem Grows.toSweep {s s' : Sweeping} (h : Grows s s') {pl : Place} (hp : ToSweep plan s pl) :
    ToSweep plan s' pl := by
  refine ⟨?_, h.sweptBy h.swept.length_le hp.2⟩
  obtain ⟨more, hm⟩ := h.frames
  rw [← hm]
  exact hp.1.extend more

theorem Marking.scope {s : Sweeping} (h : Marking plan request s) {n : Usize}
    (hn : n ∈ s.swept.val) : n.val < s.table.entries.val.length := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hn
  obtain ⟨e, he, -⟩ := h.made k n hk
  exact (List.getElem?_eq_some_iff.mp he).1

theorem entries_room (hs : Setting plan request owners) {t : evaluation.table.Table}
    (h : TableIs plan request [] t) : t.entries.val.length ≤ plan.bound.val := by
  have h1 := room (ks := []) hs h (by simp) (by simp)
  have h2 := TableOk.room hs h
  simp only [List.length_nil] at h1
  omega

theorem Marking.room (hs : Setting plan request owners) {s : Sweeping}
    (h : Marking plan request s) : s.swept.val.length ≤ plan.bound.val := by
  refine le_trans ?_ (entries_room hs h.table)
  have hnd : (s.swept.val.map UScalar.val).Nodup :=
    h.nodup.map fun a b hab => UScalar.eq_of_val_eq hab
  have hsub : s.swept.val.map UScalar.val ⊆ List.range s.table.entries.val.length := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h.scope hn)
  have := (hnd.subperm hsub).length_le
  simpa using this

theorem with_marks_spec (marks : alloc.vec.Vec Bool) (count : Usize)
    (h : marks.val.length ≤ count.val) : evaluation.sweep.with_marks marks count
      ⦃ r => r.val.length = count.val ∧ marks.val <+: r.val ∧
        ∀ i : Nat, r.val[i]? = some true ↔ marks.val[i]? = some true ⦄ := by
  unfold evaluation.sweep.with_marks evaluation.sweep.with_marks_loop
  apply loop.spec_decr_nat (measure := fun q : alloc.vec.Vec Bool => count.val - q.val.length)
    (inv := fun q => q.val.length ≤ count.val ∧ marks.val <+: q.val ∧
      ∀ i : Nat, q.val[i]? = some true ↔ marks.val[i]? = some true)
  · rintro q ⟨h1, h2, h3⟩
    unfold evaluation.sweep.with_marks_loop.body
    simp only
    split_ifs with hc
    · have hc' : q.val.length < count.val := by scalar_tac
      have hmax : q.length < Usize.max := by scalar_tac
      step as ⟨q', hq'⟩
      have hql : q'.val.length = q.val.length + 1 := by simp [hq']
      refine ⟨by omega, ?_, fun i => ?_, by omega⟩
      · rw [hq']; exact h2.trans (List.prefix_append _ _)
      · rw [← h3 i, hq', List.getElem?_append]
        split_ifs with hi
        · rfl
        · rw [List.getElem?_eq_none (l := q.val) (by omega)]
          cases i - q.val.length <;> simp
    · simp only [spec_ok]
      exact ⟨by scalar_tac, h2, h3⟩
  · exact ⟨h, List.prefix_refl _, fun _ => Iff.rfl⟩

theorem mark_spec (hs : Setting plan request owners) {s : Sweeping}
    (h : Marking plan request s) {u : Usize} {e : Entry}
    (hn : ∀ i < s.table.entries.val.length, i = u.val ∨ (∃ n ∈ s.swept.val, n.val = i) ∨
      ReadLater s.table.entries.val i)
    (he : s.table.entries.val[u.val]? = some e)
    (hb : SweptBy plan.program (answerOf s) s.swept.val.length e.place) :
    evaluation.sweep.mark s u ⦃ r => SweepingOk plan request r ∧ Grows s r ∧
      SweptAt (answerOf r) e.place ⦄ := by
  unfold evaluation.sweep.mark
  have hlen : u.val < s.table.entries.val.length := (List.getElem?_eq_some_iff.mp he).1
  have hentries := entries_room hs h.table
  have hswept := h.room hs
  have hsmall := hs.small
  simp only
  step with with_marks_spec s.marks (alloc.vec.Vec.len s.table.entries)
    (by simpa using h.marks) as ⟨v, hv1, _hv2, hv3⟩
  have hvl : v.val.length = s.table.entries.val.length := by simpa using hv1
  step as ⟨b, hb'⟩
  have hbv : v.val[u.val]? = some b := by
    rw [List.getElem?_eq_getElem (by omega), hb']
  split_ifs with hc
  · subst hc
    rw [spec_ok]
    have hmem : u ∈ s.swept.val := (h.marked u).mp ((hv3 _).mp hbv)
    refine ⟨⟨⟨h.table, h.nodup, by simp [hvl], fun n => ?_, h.made⟩, fun i hi => ?_⟩,
      ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩, u, hmem, ?_⟩
    · rw [hv3]; exact h.marked n
    · rcases hn i hi with rfl | hn
      · exact .inl ⟨u, hmem, rfl⟩
      · exact hn
    · simp [answerOf, he]
  · step as ⟨x, back, _hx, hback⟩
    have hmax : s.swept.length < Usize.max := by scalar_tac
    step as ⟨w, hw⟩
    have hgrow : Grows s ⟨s.table, w, back true⟩ :=
      ⟨List.prefix_refl _, List.prefix_refl _, by rw [hw]; exact List.prefix_append _ _⟩
    have hnot : u ∉ s.swept.val := by
      intro hm
      have := (hv3 _).mpr ((h.marked u).mpr hm)
      rw [hbv] at this
      exact hc (by simpa using this)
    refine ⟨⟨⟨h.table, ?_, by simp [hback, hvl], fun n => ?_, fun k n hk => ?_⟩,
      fun i hi => ?_⟩,
      hgrow, u, ?_, ?_⟩
    · simp only [hw]
      rw [List.nodup_append]
      refine ⟨h.nodup, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      exact hnot (hb ▸ hab ▸ ha)
    · simp only [hback, hw, alloc.vec.Vec.set_val_eq, List.mem_append, List.mem_singleton]
      rw [List.getElem?_set]
      split_ifs with hun
      · have : n = u := UScalar.eq_of_val_eq hun.symm
        subst this
        simp
      · omega
      · rw [hv3, h.marked]
        constructor
        · exact .inl
        · rintro (hm | rfl)
          · exact hm
          · exact absurd rfl hun
    · simp only [hw] at hk
      rcases Nat.lt_or_ge k s.swept.val.length with hl | hl
      · rw [List.getElem?_append_left hl] at hk
        obtain ⟨e', he', hb'⟩ := h.made k n hk
        exact ⟨e', he', hgrow.sweptBy (le_refl _) hb'⟩
      · rw [List.getElem?_append_right hl] at hk
        obtain ⟨hk0, hk1⟩ := List.getElem?_eq_some_iff.mp hk
        simp only [List.length_singleton] at hk0
        simp only [List.getElem_singleton] at hk1
        subst hk1
        exact ⟨e, he, hgrow.sweptBy (by omega) hb⟩
    · simp only [hw, List.mem_append, List.mem_singleton]
      rcases hn i hi with rfl | ⟨n, hm, rfl⟩ | hn
      · exact .inl ⟨u, .inr rfl, rfl⟩
      · exact .inl ⟨n, .inl hm, rfl⟩
      · exact .inr hn
    · simp [answerOf, hw]
    · simp [answerOf, he]

/-- 10.4: a place is swept. -/
theorem sweep_place_spec (hs : Setting plan request owners) {s : Sweeping}
    (h : SweepingOk plan request s) {pl : Place} (hg : ToSweep plan s pl) :
    evaluation.sweep.sweep_place plan request s pl ⦃ r => SweepingOk plan request r ∧ Grows s r ∧
      SweptAt (answerOf r) pl ⦄ := by
  unfold evaluation.sweep.sweep_place
  step with evaluate_spec hs h.table hg.1 as ⟨r, hr, e, hee, hep, hpre, hfpre, hnd⟩
  have hgrow : Grows s { s with table := r.table } := ⟨hfpre, hpre, List.prefix_refl _⟩
  have hok : Marking plan request { s with table := r.table } := by
    refine ⟨hr, h.nodup, h.marks.trans hpre.length_le, h.marked, fun k n hk => ?_⟩
    obtain ⟨e', he', hb'⟩ := h.made k n hk
    exact ⟨e', get_prefix hpre he', hgrow.sweptBy (le_refl _) hb'⟩
  subst hep
  have hall : ∀ i < r.table.entries.val.length, i = r.entry.val ∨ (∃ n ∈ s.swept.val, n.val = i) ∨
      ReadLater r.table.entries.val i := by
    intro i hi
    rcases Nat.lt_or_ge i s.table.entries.val.length with hl | hl
    · rcases h.needed i hl with hm | ⟨j, e', hj, he', hx⟩
      · exact .inr (.inl hm)
      · exact .inr (.inr ⟨j, e', hj, get_prefix hpre he', hx⟩)
    · exact (hnd i hl hi).imp_right .inr
  refine spec_mono (mark_spec hs hok hall hee (hgrow.toSweep hg).2) ?_
  rintro x ⟨h1, h2, h3⟩
  exact ⟨h1, hgrow.trans h2, h3⟩

/-! ## Places, results and fields -/

/-- A sweep goes on until these places are swept. -/
def SweptThen (plan : Plan) (request : Request) (s r : Sweeping) (P : Place → Prop) : Prop :=
  SweepingOk plan request r ∧ Grows s r ∧ ∀ pl, P pl → SweptAt (answerOf r) pl

theorem sweep_outlets_spec (hs : Setting plan request owners) {s : Sweeping}
    (h : SweepingOk plan request s) {definition : Definition}
    (hd : plan.program.definitions.val[plan.program.root.val]? = some definition) :
    evaluation.sweep.sweep_outlets plan request s ⦃ r => SweptThen plan request s r
      fun pl => ∃ o ∈ definition.outlets.val, pl = ⟨2#usize, o.body⟩ ⦄ := by
  obtain ⟨hdl, hde⟩ := List.getElem?_eq_some_iff.mp hd
  unfold evaluation.sweep.sweep_outlets evaluation.sweep.sweep_outlets_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Sweeping × Usize) => definition.outlets.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ definition.outlets.val.length ∧
      SweptThen plan request s q.1 fun pl => ∃ (j : Nat) (o : Outlet), j < q.2.val ∧
        definition.outlets.val[j]? = some o ∧ pl = ⟨2#usize, o.body⟩)
  · rintro ⟨a, i⟩ ⟨hi, ha, hga, hall⟩
    unfold evaluation.sweep.sweep_outlets_loop.body
    simp only at hi ha hga hall ⊢
    step as ⟨def', hdef⟩
    rw [hde] at hdef
    subst hdef
    split_ifs with hc
    · have hi' : i.val < def'.outlets.val.length := by scalar_tac
      have hone : evaluation.sweep.sweep_outlet plan request a i ⦃ r => SweepingOk plan request r ∧
          Grows a r ∧ SweptAt (answerOf r) ⟨2#usize, (def'.outlets.val[i.val]).body⟩ ⦄ := by
        unfold evaluation.sweep.sweep_outlet
        step as ⟨def'', hdef⟩
        rw [hde] at hdef
        subst hdef
        step as ⟨o, ho⟩
        subst ho
        have hmem : def''.outlets.val[i.val] ∈ def''.outlets.val := List.getElem_mem hi'
        obtain ⟨⟨-, -, -, -, -, -, hos, -⟩, -, -⟩ := premises_definition hs.premises hd
        obtain ⟨n, hn, hns⟩ := hos _ hmem
        obtain ⟨d', k, f, g, q1, q2, q3, q4, q5, q6, -⟩ := ha.table.made.root.instance'.exists'
        rw [hd] at q1
        have e1 := Option.some.inj q1
        subst e1
        exact sweep_place_spec hs ha ⟨⟨g, n, q4, hn, q6.trans hns.1.symm⟩,
          .inl ⟨_, hd, _, hmem, rfl⟩⟩
      step with hone as ⟨a', ha', hg', hp'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ⟨ha', hga.trans hg', ?_⟩, by scalar_tac⟩
      rintro pl ⟨j, o, hj, ho, rfl⟩
      rcases Nat.lt_or_ge j i.val with hl | hl
      · exact hg'.sweptAt (hall _ ⟨j, o, hl, ho, rfl⟩)
      · have hji : j = i.val := by omega
        subst hji
        rw [List.getElem?_eq_getElem hi'] at ho
        rw [← Option.some.inj ho]
        exact hp'
    · rw [spec_ok]
      refine ⟨ha, hga, ?_⟩
      rintro pl ⟨o, ho, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      exact hall _ ⟨j, _, by scalar_tac, List.getElem?_eq_getElem hj, rfl⟩
  · refine ⟨by simp, h, Grows.refl s, ?_⟩
    rintro pl ⟨j, o, hj, -, -⟩
    simp at hj

theorem sweep_instance_spec (hs : Setting plan request owners) {s : Sweeping}
    (h : SweepingOk plan request s) {w : Usize} {frame : Frame} {d : Usize}
    (hf : s.table.frames.val[w.val]? = some frame)
    (hsc : scopeAt plan.program frame = some (.Definition d)) {definition : Definition}
    (hd : plan.program.definitions.val[d.val]? = some definition)
    (hg : ∀ f ∈ fields definition, ToSweep plan s ⟨w, f.2.2⟩) :
    evaluation.sweep.sweep_instance plan request s w ⦃ r => SweptThen plan request s r
      fun pl => ∃ f ∈ fields definition, pl = ⟨w, f.2.2⟩ ⦄ := by
  unfold evaluation.sweep.sweep_instance
  step with definition_at_spec (plan := plan) hf hsc as ⟨d', hd'⟩
  subst hd'
  obtain ⟨hdl, hde⟩ := List.getElem?_eq_some_iff.mp hd
  unfold evaluation.sweep.sweep_instance_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Sweeping × Usize) => (fields definition).length - q.2.val)
    (inv := fun q => q.2.val ≤ (fields definition).length ∧
      SweptThen plan request s q.1 fun pl => ∃ (j : Nat) (f : Usize × Ty × Usize), j < q.2.val ∧
        (fields definition)[j]? = some f ∧ pl = ⟨w, f.2.2⟩)
  · rintro ⟨a, i⟩ ⟨hi, ha, hga, hall⟩
    unfold evaluation.sweep.sweep_instance_loop.body
    simp only at hi ha hga hall ⊢
    step as ⟨def', hdef⟩
    rw [hde] at hdef
    subst hdef
    step with field_count_spec (Sized.fields hs.size hd) as ⟨n, hn⟩
    split_ifs with hc
    · have hi' : i.val < (fields def').length := by scalar_tac
      have hone : evaluation.sweep.sweep_field plan request a w d' i ⦃ r => SweepingOk plan request r ∧
          Grows a r ∧ SweptAt (answerOf r) ⟨w, ((fields def')[i.val]).2.2⟩ ⦄ := by
        unfold evaluation.sweep.sweep_field
        step as ⟨def'', hdef⟩
        rw [hde] at hdef
        subst hdef
        step with field_term_spec (List.getElem?_eq_getElem hi') as ⟨x, hx⟩
        subst hx
        exact sweep_place_spec hs ha (hga.toSweep (hg _ (List.getElem_mem hi')))
      step with hone as ⟨a', ha', hg', hp'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ⟨ha', hga.trans hg', ?_⟩, by scalar_tac⟩
      rintro pl ⟨j, f, hj, hjf, rfl⟩
      rcases Nat.lt_or_ge j i.val with hl | hl
      · exact hg'.sweptAt (hall _ ⟨j, f, hl, hjf, rfl⟩)
      · have hji : j = i.val := by omega
        subst hji
        rw [List.getElem?_eq_getElem hi'] at hjf
        rw [← Option.some.inj hjf]
        exact hp'
    · rw [spec_ok]
      refine ⟨ha, hga, ?_⟩
      rintro pl ⟨f, hfm, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
      exact hall _ ⟨j, _, by scalar_tac, List.getElem?_eq_getElem hj, rfl⟩
  · refine ⟨by simp, h, Grows.refl s, ?_⟩
    rintro pl ⟨j, f, hj, -, -⟩
    simp at hj

/-! ## Values -/

theorem sweep_nothing {s : Sweeping} (h : SweepingOk plan request s) {i : Item}
    (hi : ∀ w, i ≠ .Instance w) : SweptThen plan request s s
      fun pl => Holds plan.program s.table.frames.val (item i) pl := by
  refine ⟨h, Grows.refl s, fun pl hp => ?_⟩
  obtain ⟨w, -, -, hw, -⟩ := item_holds hp
  exact absurd hw (hi w)

theorem sweep_item_spec (hs : Setting plan request owners) {s : Sweeping}
    (h : SweepingOk plan request s) {i : Item}
    (hf : ItemFrames plan.program s.table.frames.val i)
    (hg : ∀ pl, Holds plan.program s.table.frames.val (item i) pl →
      SweptBy plan.program (answerOf s) s.swept.val.length pl) :
    evaluation.sweep.sweep_item plan request s i ⦃ r => SweptThen plan request s r
      fun pl => Holds plan.program s.table.frames.val (item i) pl ⦄ := by
  unfold evaluation.sweep.sweep_item
  cases i with
  | Instance w =>
    obtain ⟨frame, d, h1, h2⟩ := hf w rfl
    obtain ⟨definition, hd, hsc⟩ := h.table.made.tree.own _ _ _ h1 h2
    have hat := definitionAt_of h1 h2 hd
    refine spec_mono (sweep_instance_spec hs h h1 h2 hd fun f hm =>
      ⟨(field_valid hs h1 hsc hd hm).1, hg _ (.field hat hm)⟩) ?_
    rintro r ⟨hr, hgr, hall⟩
    refine ⟨hr, hgr, fun pl hp => ?_⟩
    obtain ⟨w', definition', f, hw, hd', hm, rfl⟩ := item_holds hp
    obtain rfl : w = w' := by simpa using hw
    rw [hat] at hd'
    exact hall _ ⟨f, Option.some.inj hd' ▸ hm, rfl⟩
  | _ =>
    simp only [spec_ok]
    exact sweep_nothing h fun w hw => by simp at hw

theorem sweep_elements_spec (hs : Setting plan request owners) {s : Sweeping}
    (h : SweepingOk plan request s) (es : Slice Element)
    (hf : ∀ e ∈ es.val, (∀ i, e = .Ready i → ItemFrames plan.program s.table.frames.val i) ∧
      ∀ pl, e = .Place pl → Valid plan.program s.table.frames.val pl)
    (hg : ∀ pl, Holds plan.program s.table.frames.val (.list (es.val.map element)) pl →
      SweptBy plan.program (answerOf s) s.swept.val.length pl) :
    evaluation.sweep.sweep_elements plan request s es ⦃ r => SweptThen plan request s r
      fun pl => Holds plan.program s.table.frames.val (.list (es.val.map element)) pl ⦄ := by
  unfold evaluation.sweep.sweep_elements evaluation.sweep.sweep_elements_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Sweeping × Usize) => es.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ es.val.length ∧
      SweptThen plan request s q.1 fun pl => ∃ (j : Nat) (e : Element), j < q.2.val ∧
        es.val[j]? = some e ∧ (e = .Place pl ∨
          ∃ i, e = .Ready i ∧ Holds plan.program s.table.frames.val (item i) pl))
  · rintro ⟨a, i⟩ ⟨hi, ha, hga, hall⟩
    unfold evaluation.sweep.sweep_elements_loop.body
    simp only at hi ha hga hall ⊢
    split_ifs with hc
    · have hi' : i.val < es.val.length := by scalar_tac
      have hmem : es.val[i.val] ∈ es.val := List.getElem_mem hi'
      have hone : evaluation.sweep.sweep_element plan request a es i ⦃ r => SweepingOk plan request r ∧
          Grows a r ∧ ∀ pl, (es.val[i.val] = .Place pl ∨ ∃ x, es.val[i.val] = .Ready x ∧
            Holds plan.program s.table.frames.val (item x) pl) → SweptAt (answerOf r) pl ⦄ := by
        unfold evaluation.sweep.sweep_element
        step as ⟨e, he⟩
        rw [← he] at hmem ⊢
        obtain ⟨more, hmore⟩ := hga.frames
        cases e with
        | Place pl =>
          simp only
          refine spec_mono (sweep_place_spec hs ha (hga.toSweep ⟨(hf _ hmem).2 pl rfl,
            hg pl (.element (List.mem_map.mpr ⟨_, hmem, rfl⟩))⟩)) ?_
          rintro r ⟨h1, h2, h3⟩
          refine ⟨h1, h2, fun q hq => ?_⟩
          rcases hq with hq | ⟨x, hx, -⟩
          · simp only [Element.Place.injEq] at hq
            exact hq ▸ h3
          · simp at hx
        | Ready x =>
          simp only
          have hfx := (hf _ hmem).1 x rfl
          refine spec_mono (sweep_item_spec hs ha (i := x) ?_ fun pl hp => ?_) ?_
          · intro w hw
            obtain ⟨frame, d, h1, h2⟩ := hfx w hw
            exact ⟨frame, d, get_prefix hga.frames h1, h2⟩
          · rw [← hmore] at hp
            exact hga.sweptBy hga.swept.length_le
              (hg pl (.item (List.mem_map.mpr ⟨_, hmem, rfl⟩) (item_holds_base hfx hp)))
          · rintro r ⟨h1, h2, h3⟩
            refine ⟨h1, h2, fun q hq => ?_⟩
            rcases hq with hq | ⟨y, hy, hh⟩
            · simp at hq
            · simp only [Element.Ready.injEq] at hy
              subst hy
              exact h3 q (hga.holds hh)
      step with hone as ⟨a', ha', hg', hp'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ⟨ha', hga.trans hg', ?_⟩, by scalar_tac⟩
      rintro pl ⟨j, e, hj, hje, hx⟩
      rcases Nat.lt_or_ge j i.val with hl | hl
      · exact hg'.sweptAt (hall _ ⟨j, e, hl, hje, hx⟩)
      · have hji : j = i.val := by omega
        subst hji
        rw [List.getElem?_eq_getElem hi'] at hje
        exact hp' pl ((Option.some.inj hje) ▸ hx)
    · rw [spec_ok]
      refine ⟨ha, hga, fun pl hp => ?_⟩
      obtain ⟨e, he, hx⟩ := list_holds hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      exact hall _ ⟨j, _, by scalar_tac, List.getElem?_eq_getElem hj, hx⟩
  · refine ⟨by simp, h, Grows.refl s, ?_⟩
    rintro pl ⟨j, e, hj, -, -⟩
    simp at hj

theorem sweep_value_spec (hs : Setting plan request owners) {s : Sweeping}
    (h : SweepingOk plan request s) {v : Value}
    (hf : ValueFrames plan.program s.table.frames.val v)
    (hg : ∀ pl, Holds plan.program s.table.frames.val (val v) pl →
      SweptBy plan.program (answerOf s) s.swept.val.length pl) :
    evaluation.sweep.sweep_value plan request s v ⦃ r => SweptThen plan request s r
      fun pl => Holds plan.program s.table.frames.val (val v) pl ⦄ := by
  unfold evaluation.sweep.sweep_value
  cases v with
  | Item i => exact sweep_item_spec hs h hf hg
  | List es =>
    simp only
    step with copied_spec (alloc.vec.Vec.deref es) as ⟨x, hx⟩
    rw [deref_val] at hx
    have hx' : (alloc.vec.Vec.deref x).val = es.val := by rw [deref_val, hx]
    have := sweep_elements_spec hs h (alloc.vec.Vec.deref x) (by rw [hx']; exact hf)
      (by rw [hx']; exact hg)
    rw [hx'] at this
    exact this

/-- The values of an entry have frames. -/
theorem entry_frames {t : evaluation.table.Table} (h : TableIs plan request [] t) {i : Nat} {e : Entry}
    (he : t.entries.val[i]? = some e) {v : Value} (hv : e.outcome = .Value v) :
    ValueFrames plan.program t.frames.val v := by
  have hm := List.mem_of_getElem? he
  obtain ⟨f, n, -, hn, -⟩ := h.valid e hm
  exact (h.typed e hm n hn v hv).frames

theorem sweep_entry_spec (hs : Setting plan request owners) {s : Sweeping}
    (h : SweepingOk plan request s) (i : Usize) (hi : i.val < s.swept.val.length) :
    evaluation.sweep.sweep_entry plan request s i ⦃ r => SweptThen plan request s r
      fun pl => ∃ (n : Usize) (e : Entry) (v : Val), s.swept.val[i.val]? = some n ∧
        s.table.entries.val[n.val]? = some e ∧ out e.outcome = .value v ∧
        Holds plan.program s.table.frames.val v pl ⦄ := by
  unfold evaluation.sweep.sweep_entry
  step as ⟨n, hn⟩
  have hn' : s.swept.val[i.val]? = some n := by rw [List.getElem?_eq_getElem hi, hn]
  have hl : n.val < s.table.entries.val.length :=
    h.scope (List.mem_of_getElem? hn')
  step as ⟨e, he⟩
  have he' : s.table.entries.val[n.val]? = some e := by rw [List.getElem?_eq_getElem hl, he]
  step with outcome_clone_spec e.outcome as ⟨o, ho⟩
  unfold evaluation.sweep.sweep_outcome
  cases o with
  | Value v =>
    simp only
    have hout : out e.outcome = .value (val v) := by rw [← ho]; rfl
    refine spec_mono (sweep_value_spec hs h (entry_frames h.table he' ho.symm) fun pl hp =>
      .inr ⟨i.val, n, e, val v, hi, hn', he', hout, hp⟩) ?_
    rintro r ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rintro pl ⟨n', e', v', q1, q2, q3, q4⟩
    rw [hn'] at q1
    obtain rfl := Option.some.inj q1
    rw [he'] at q2
    obtain rfl := Option.some.inj q2
    rw [hout] at q3
    simp only [Out.value.injEq] at q3
    subst q3
    exact h3 pl q4
  | Veto r =>
    simp only [spec_ok]
    refine ⟨h, Grows.refl s, ?_⟩
    rintro pl ⟨n', e', v', q1, q2, q3, q4⟩
    rw [hn'] at q1
    obtain rfl := Option.some.inj q1
    rw [he'] at q2
    obtain rfl := Option.some.inj q2
    rw [← ho] at q3
    simp [out] at q3
  | Waits ns =>
    simp only [spec_ok]
    refine ⟨h, Grows.refl s, ?_⟩
    rintro pl ⟨n', e', v', q1, q2, q3, q4⟩
    rw [hn'] at q1
    obtain rfl := Option.some.inj q1
    rw [he'] at q2
    obtain rfl := Option.some.inj q2
    rw [← ho] at q3
    simp [out] at q3

/-! ## The sweep -/

/-- The results of the root are swept, and what is held by the first swept entries. -/
structure SweptTo (plan : Plan) (definition : Definition) (s : Sweeping) (i : Nat) : Prop where
  roots : ∀ o ∈ definition.outlets.val, SweptAt (answerOf s) ⟨2#usize, o.body⟩
  holds : ∀ (j : Nat) (n : Usize) (e : Entry) (v : Val) pl, j < i → s.swept.val[j]? = some n →
    s.table.entries.val[n.val]? = some e → out e.outcome = .value v →
    Holds plan.program s.table.frames.val v pl → SweptAt (answerOf s) pl

theorem out_value {o : Outcome} {v : Val} (h : out o = .value v) :
    ∃ x, o = .Value x ∧ v = val x := by
  cases o with
  | Value x =>
    simp only [out, Out.value.injEq] at h
    exact ⟨x, rfl, h.symm⟩
  | Veto r => simp [out] at h
  | Waits ns => simp [out] at h

theorem sweep_entries_loop_spec (hs : Setting plan request owners) {definition : Definition}
    {s : Sweeping} (h : SweepingOk plan request s) (h0 : SweptTo plan definition s 0) :
    evaluation.sweep.sweep_entries_loop plan request s 0#usize ⦃ q => ∃ r : Sweeping,
      q = (r.table, r.swept, r.marks) ∧ SweepingOk plan request r ∧
      SweptTo plan definition r r.swept.val.length ⦄ := by
  unfold evaluation.sweep.sweep_entries_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Sweeping × Usize) => plan.bound.val - q.2.val)
    (inv := fun q => q.2.val ≤ q.1.swept.val.length ∧ SweepingOk plan request q.1 ∧
      SweptTo plan definition q.1 q.2.val)
  · rintro ⟨a, i⟩ ⟨hi, ha, hto⟩
    unfold evaluation.sweep.sweep_entries_loop.body
    simp only at hi ha hto ⊢
    split_ifs with hc
    · have hi' : i.val < a.swept.val.length := by scalar_tac
      have hroom := ha.room hs
      have hsmall := hs.small
      step with sweep_entry_spec hs ha i hi' as ⟨r, hrr⟩
      obtain ⟨hr, hgr, hall⟩ := hrr
      step as ⟨i', hi''⟩
      have hlen := hgr.swept.length_le
      refine ⟨by omega, hr, ⟨fun o ho => hgr.sweptAt (hto.roots o ho), ?_⟩, by omega⟩
      intro j n e v pl hj hn he ho hh
      have hjl : j < a.swept.val.length := by omega
      have hn' : a.swept.val[j]? = some n := by
        obtain ⟨more, hm⟩ := hgr.swept
        rw [← hm, List.getElem?_append_left hjl] at hn
        exact hn
      have hnl := ha.scope (List.mem_of_getElem? hn')
      have he' : a.table.entries.val[n.val]? = some e := by
        obtain ⟨more, hm⟩ := hgr.entries
        rw [← hm, List.getElem?_append_left hnl] at he
        exact he
      have hh' : Holds plan.program a.table.frames.val v pl := by
        obtain ⟨x, hx, rfl⟩ := out_value ho
        obtain ⟨more, hm⟩ := hgr.frames
        rw [← hm] at hh
        exact value_holds_base (entry_frames ha.table he' hx) hh
      rcases Nat.lt_or_ge j i.val with hl | hl
      · exact hgr.sweptAt (hto.holds j n e v pl hl hn' he' ho hh')
      · have hji : j = i.val := by omega
        subst hji
        exact hall pl ⟨n, e, v, hn', he', ho, hh'⟩
    · rw [spec_ok]
      refine ⟨a, rfl, ha, ?_⟩
      have : a.swept.val.length = i.val := by scalar_tac
      rw [this]
      exact hto
  · exact ⟨by simp, h, h0⟩

/-- The places of the results of the root have entries, so there is an answer. -/
theorem sweep_answer {t : evaluation.table.Table} (hok : TableIs plan request [] t)
    {definition : Definition}
    (hd : plan.program.definitions.val[plan.program.root.val]? = some definition)
    (h : ∀ o ∈ definition.outlets.val, ∃ n : Usize,
      (t.entries.val[n.val]?).map (·.place) = some (⟨2#usize, o.body⟩ : Place)) :
    ∃ outlets, IsAnswer plan.program request ⟨t.frames, t.entries, outlets⟩ := by
  classical
  let pick (o : Outlet) : Usize :=
    if ho : o ∈ definition.outlets.val then (h o ho).choose else 0#usize
  have hpick : ∀ o ∈ definition.outlets.val,
      (t.entries.val[(pick o).val]?).map (·.place) = some (⟨2#usize, o.body⟩ : Place) := by
    intro o ho
    simp only [pick, dite_eq_left ho]
    exact (h o ho).choose_spec
  refine ⟨alloc.vec.Vec.from (definition.outlets.val.map pick) (by simp),
    hok.isAnswer fun d hd' => ?_⟩
  rw [hd] at hd'
  obtain rfl := Option.some.inj hd'
  refine ⟨by simp, fun i o ho => ⟨pick o, by simp [ho], hpick o (List.mem_of_getElem? ho)⟩⟩

theorem sweep_entries_spec (hs : Setting plan request owners) {definition : Definition}
    {s : Sweeping} (h : SweepingOk plan request s) (h0 : SweptTo plan definition s 0) :
    evaluation.sweep.sweep_entries plan request s ⦃ r => SweepingOk plan request r ∧
      SweptTo plan definition r r.swept.val.length ⦄ := by
  unfold evaluation.sweep.sweep_entries
  step with sweep_entries_loop_spec hs h h0 as ⟨t, w, m, r, ht, hw, hm, hr, hto⟩
  subst ht hw hm
  exact ⟨hr, hto⟩

theorem sweep_all_spec (hs : Setting plan request owners) {definition : Definition}
    (hd : plan.program.definitions.val[plan.program.root.val]? = some definition) :
    evaluation.sweep.sweep_all plan request ⦃ r => SweepingOk plan request r ∧
      SweptTo plan definition r r.swept.val.length ⦄ := by
  unfold evaluation.sweep.sweep_all
  step with root_table_spec hs as ⟨t0, ht0, he0⟩
  have hstart : SweepingOk plan request
      ⟨t0, alloc.vec.Vec.new Usize, alloc.vec.Vec.new Bool⟩ :=
    ⟨⟨ht0, by simp, by simp, fun n => by simp, fun k n hk => by simp at hk⟩,
      fun i hi => by simp [he0] at hi⟩
  step with sweep_outlets_spec hs hstart hd as ⟨s, hsr⟩
  obtain ⟨hs1, -, hs3⟩ := hsr
  exact sweep_entries_spec hs hs1
    ⟨fun o ho => hs3 _ ⟨o, ho, rfl⟩, fun j n e v pl hj => absurd hj (by omega)⟩

/-- 10.4: a sweep gives an answer for the swept places, from a table without pending places, and as
many entries as the bound at most. -/
theorem sweep_spec (hs : Setting plan request owners) :
    evaluation.sweep.sweep ⟨plan, request⟩ ⦃ answer => IsSweep plan.program request answer ∧
      answer.entries.val.length ≤ plan.bound.val ∧
      Born plan.program request answer.frames.val answer.entries.val ∧
      ∃ t, TableIs plan request [] t ∧ answer.frames = t.frames ∧ answer.entries = t.entries ⦄ := by
  unfold evaluation.sweep.sweep
  obtain ⟨-, -, -, hroot, -⟩ := (premises_root hs.premises).1
  obtain ⟨definition, hd⟩ : ∃ definition,
      plan.program.definitions.val[plan.program.root.val]? = some definition :=
    ⟨_, List.getElem?_eq_getElem hroot⟩
  step with sweep_all_spec hs hd as ⟨r, hr, hto⟩
  refine ⟨⟨sweep_answer hr.table hd fun o ho => ?_, hr.nodup, fun d hd' o ho => ?_, ?_, hr.made,
    hr.needed⟩,
    entries_room hs hr.table, hr.table.born, r.table, hr.table, rfl, rfl⟩
  · obtain ⟨n, -, hn⟩ := hto.roots o ho
    exact ⟨n, hn⟩
  · rw [hd] at hd'
    obtain rfl := Option.some.inj hd'
    exact hto.roots o ho
  · intro n hn e v pl he ho hh
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hn
    exact hto.holds j n e v pl (List.getElem?_eq_some_iff.mp hj).1 hj he ho hh

end Lemma.Proofs
