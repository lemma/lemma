import LemmaVerified.Constancy
import LemmaVerified.Determinism
import LemmaVerified.SweepLaw

/-! Theorem 8 of `CORE.md` 12 on the functions: between two change points, a sweep and an
evaluation give what the segment gives. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs planning sweeps Rules

/-! ## Entries of two answers -/

/-- Entries of two answers at the same place, with the same outcome and the same open and asked
keys. -/
structure SameEntry (A A' : Answer) (e e' : Entry) : Prop where
  place : SamePlace A.frames.val A'.frames.val e.place e'.place
  outcome : SameOut A.frames.val A'.frames.val (out e.analysis.outcome) (out e'.analysis.outcome)
  openKeys : SameKeys A.frames.val A'.frames.val (reading e.analysis).openKeys
    (reading e'.analysis).openKeys
  askedKeys : SameKeys A.frames.val A'.frames.val (reading e.analysis).askedKeys
    (reading e'.analysis).askedKeys

/-- The entry is swept, and at the index. -/
def SweptEntry (A : Answer) (n : Usize) (e : Entry) : Prop :=
  n ∈ A.outlets.val ∧ A.entries.val[n.val]? = some e

/-- Two answers have the same swept entries. -/
structure SameSwept (A A' : Answer) : Prop where
  left : ∀ n e, SweptEntry A n e → ∃ n' e', SweptEntry A' n' e' ∧ SameEntry A A' e e'
  right : ∀ n' e', SweptEntry A' n' e' → ∃ n e, SweptEntry A n e ∧ SameEntry A A' e e'

theorem SameEntry.symm {A A' : Answer} {e e' : Entry} (h : SameEntry A A' e e') :
    SameEntry A' A e' e :=
  ⟨h.place.symm, h.outcome.symm, h.openKeys.symm, h.askedKeys.symm⟩

section

variable {p : Program} {request : Request} {A A' : Answer} {os os' : alloc.vec.Vec Usize}

theorem entry_agrees (hp : ∀ site, failing p site = none)
    (h : Good p request { A with outlets := os }) (h' : Good p request { A' with outlets := os' })
    {e e' : Entry} (he : e ∈ A.entries.val) (he' : e' ∈ A'.entries.val)
    (hs : SamePlace A.frames.val A'.frames.val e.place e'.place) : SameEntry A A' e e' := by
  obtain ⟨h1, h2, h3, -⟩ := Determinism.determinism p request _ _ hp h h' e he e' he' hs
  exact ⟨hs, h1, h2, h3⟩

/-- The same value holds the same places. -/
theorem holds_agree {F F' : List Frame} {v v' : Val} {pl : Place} (h : Holds p F v pl)
    (hv : SameVal F F' v v') : ∃ pl', Holds p F' v' pl' ∧ SamePlace F F' pl pl' := by
  have other : ∀ {es es' : List Thunk} {t : Thunk}, SameThunks F F' es es' → t ∈ es →
      ∃ t' ∈ es', SameThunk F F' t t' := by
    intro es es' t hs ht
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ht
    have hl : j < es'.length := hs.length ▸ (List.getElem?_eq_some_iff.mp hj).1
    have hj' := List.getElem?_eq_getElem hl
    exact ⟨_, List.mem_of_getElem? hj', hs.get hj hj'⟩
  induction h generalizing v' with
  | element ht =>
    cases hv with
    | list hs =>
      obtain ⟨t', ht', hst⟩ := other hs ht
      cases hst with
      | place h1 h2 => exact ⟨_, .element ht', h1, h2⟩
  | item ht _ ih =>
    cases hv with
    | list hs =>
      obtain ⟨t', ht', hst⟩ := other hs ht
      cases hst with
      | ready hw =>
        obtain ⟨pl', hh, hpl⟩ := ih hw
        exact ⟨pl', .item ht' hh, hpl⟩
  | field hd hf =>
    cases hv with
    | instance' hw =>
      rw [Stability.definitionAt_same hw] at hd
      exact ⟨_, .field hd hf, rfl, hw⟩

/-- A swept place of an answer is the same as one of every other answer of its request. -/
theorem swept_left (hp : ∀ site, failing p site = none)
    (h : Good p request { A with outlets := os }) (h' : Good p request { A' with outlets := os' })
    (hs : IsSwept p A) (hs' : IsSwept p A') {k : Nat} {n : Usize} {e : Entry}
    (hk : A.outlets.val[k]? = some n) (he : A.entries.val[n.val]? = some e) :
    ∃ n' e', SweptEntry A' n' e' ∧ SameEntry A A' e e' := by
  induction k using Nat.strong_induction_on generalizing n e with
  | _ k ih =>
    suffices hx : ∃ pl, SweptAt A' pl ∧ SamePlace A.frames.val A'.frames.val e.place pl by
      obtain ⟨pl, ⟨n', hn', hat⟩, hpl⟩ := hx
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp hat
      exact ⟨n', e', ⟨hn', he'⟩, entry_agrees hp h h' (List.mem_of_getElem? he)
        (List.mem_of_getElem? he') hpl⟩
    obtain ⟨e₀, he₀, hb⟩ := hs.made k n hk
    obtain rfl := Option.some.inj (he₀.symm.trans he)
    rcases hb with ⟨d, hd, o, ho, hpl⟩ | ⟨j, m, x, v, hj, hm, hx, hv, hh⟩
    · refine ⟨_, hs'.roots d hd o ho, ?_⟩
      rw [hpl]
      exact ⟨rfl, (same_root h.isAnswer.root h'.isAnswer.root h.tree h'.tree hp).2.2⟩
    · obtain ⟨m', x', ⟨hm', hx'⟩, hxx⟩ := ih j hj hm hx
      have ho := hxx.outcome
      rw [hv] at ho
      generalize ho' : out x'.analysis.outcome = o' at ho
      cases ho with
      | value hvv =>
        obtain ⟨pl, hpl, hsame⟩ := holds_agree hh hvv
        exact ⟨pl, hs'.holds m' hm' x' _ pl hx' ho' hpl, hsame⟩

/-- The swept places are determined: two answers for the swept places of one program and one
request have the same swept entries. -/
theorem swept_agree (hp : ∀ site, failing p site = none)
    (h : Good p request { A with outlets := os }) (h' : Good p request { A' with outlets := os' })
    (hs : IsSwept p A) (hs' : IsSwept p A') : SameSwept A A' := by
  refine ⟨fun n e he => ?_, fun n' e' he' => ?_⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he.1
    exact swept_left hp h h' hs hs' hk he.2
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he'.1
    obtain ⟨n, e, hne, hee⟩ := swept_left hp h' h hs' hs hk he'.2
    exact ⟨n, e, hne, hee.symm⟩

end

/-! ## Requests at another instant -/

section

variable {p : Program} {limits : Limits} {plan : Plan} {request : Request}

/-- 7.2: a request is accepted at every instant when it is at one. -/
theorem intake_atInstant (h : planning.plan p limits = ok (.Accepted plan))
    (hi : intake.intake plan request = ok .Accepted) {s : calendar.Date}
    (hs : Calendar.ValidDate s) : intake.intake plan (atInstant request s) = ok .Accepted := by
  have hw : WellFormed p limits request := by
    rcases intake_law p limits plan request h with ⟨hw, -⟩ | ⟨-, f, hf⟩
    · exact hw
    · rw [hi] at hf
      simp at hf
  rcases intake_law p limits plan (atInstant request s) h with ⟨-, ha⟩ | ⟨hn, -⟩
  · exact ha
  · exact absurd ⟨hs, hw.2⟩ hn

end

/-! ## Segments -/

/-- Where a segment ends: where the next one starts, or the period ends. -/
def segmentEnd (segments : List Segment) (upTo : calendar.Date) (i : Nat) : calendar.Date :=
  match segments[i + 1]? with
  | some g => g.from
  | none => upTo

/-- What is known of a segment of a period, and of the boundary after it. -/
structure Between (p : Program) (request : Request) (upTo : calendar.Date)
    (segments : List Segment) (last : Option calendar.Date) (i : Nat) (g : Segment) (ds : List Dep)
    (next : Option calendar.Date) : Prop where
  sweep : IsSweep p (atInstant request g.from) g.answer
  deps : AreDeps p g.answer.entries.val ds
  noClock : NoClock g.answer ds
  isNext : IsNext p g.answer.entries.val ds g.from next
  valid : Calendar.ValidDate g.from
  offset : offsetOf g.from = offsetOf request.instant
  /-- The boundary after it is where the next segment starts, or where one is to start, or it is
  not before the end of the period. -/
  ends : ∀ d, next = some d → (∃ g', segments[i + 1]? = some g' ∧ g'.from = d) ∨
    i + 1 = segments.length ∧
      (last = some d ∨ last = none ∧ Calendar.instant upTo ≤ Calendar.instant d)

theorem offsetOf_eq {a b : calendar.Date} (h : Calendar.offset a = Calendar.offset b) :
    offsetOf a = offsetOf b := by
  cases a <;> cases b <;> exact IScalar.eq_of_val_eq h

theorem chain_between {p : Program} {request : Request} {upTo : calendar.Date}
    (hv : Calendar.ValidDate request.instant) {segments : List Segment}
    {last : Option calendar.Date} (h : Chain p request upTo segments last) :
    (∀ s, last = some s → Calendar.ValidDate s ∧ offsetOf s = offsetOf request.instant) ∧
    ∀ (i : Nat) g, segments[i]? = some g →
      ∃ ds next, Between p request upTo segments last i g ds next := by
  induction h with
  | empty => exact ⟨by simp, by simp⟩
  | start =>
    refine ⟨fun s hs => ?_, by simp⟩
    obtain rfl := Option.some.inj hs
    exact ⟨hv, rfl⟩
  | @more segments s answer ds next _ hsweep hdeps hno hnext ih =>
    obtain ⟨hvs, hos⟩ := ih.1 s rfl
    refine ⟨fun d hd => ?_, fun i g hg => ?_⟩
    · obtain ⟨rfl, -⟩ := Option.filter_eq_some_iff.mp hd
      exact ⟨hnext.2.1.valid, (offsetOf_eq hnext.2.1.offset).trans hos⟩
    · rcases Nat.lt_trichotomy i segments.length with hlt | rfl | hgt
      · rw [List.getElem?_append_left hlt] at hg
        obtain ⟨ds', next', hb⟩ := ih.2 i g hg
        refine ⟨ds', next', hb.sweep, hb.deps, hb.noClock, hb.isNext, hb.valid, hb.offset,
          fun d hd => .inl ?_⟩
        rcases hb.ends d hd with ⟨g', hg', hd'⟩ | ⟨hlen, hl⟩
        · exact ⟨g', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg').1, hg'],
            hd'⟩
        · rcases hl with hl | ⟨hl, -⟩
          · obtain rfl := Option.some.inj hl
            exact ⟨⟨s, answer⟩, by rw [hlen, List.getElem?_concat_length], rfl⟩
          · cases hl
      · rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hg
        subst hg
        refine ⟨ds, next, hsweep, hdeps, hno, hnext, hvs, hos, fun d hd => .inr ⟨by simp, ?_⟩⟩
        rcases Int.lt_or_le (Calendar.instant d) (Calendar.instant upTo) with hdl | hdl
        · exact .inl (Option.filter_eq_some_iff.mpr ⟨hd, by simpa using hdl⟩)
        · refine .inr ⟨?_, hdl⟩
          rw [hd, Option.filter_some, ite_eq_right (by simpa using hdl)]
      · have := (List.getElem?_eq_some_iff.mp hg).1
        simp at this
        omega

/-! ## Between two change points -/

section

variable {p : Program} {limits : Limits} {plan : Plan} {request : Request} {upTo : calendar.Date}
  {segments : alloc.vec.Vec Segment} {i : Nat} {g : Segment} {s : calendar.Date}

/-- An answer at the other instant with the swept entries of the segment. -/
theorem moved_segment (h : planning.plan p limits = ok (.Accepted plan))
    (hi : intake.intake plan request = ok .Accepted)
    (hc : sweeps.change_points plan request upTo = ok (.Segments segments))
    (hg : segments.val[i]? = some g) (hs : Calendar.ValidDate s)
    (ho : offsetOf s = offsetOf request.instant)
    (hle : Calendar.instant g.from ≤ Calendar.instant s)
    (hlt : Calendar.instant s < Calendar.instant (segmentEnd segments.val upTo i)) :
    ∃ A os, Good p (atInstant request s) { A with outlets := os } ∧ IsSwept p A ∧
      A.frames = g.answer.frames ∧ A.outlets = g.answer.outlets ∧
      ∀ n ∈ A.outlets.val, (A.entries.val[n.val]?).map (fun e => (e.place, e.analysis)) =
        (g.answer.entries.val[n.val]?).map fun e => (e.place, e.analysis) := by
  have hcp : IsChangePoints p limits request upTo (.Segments segments) := by
    obtain ⟨r, hr, hcr⟩ := sweep_law p limits plan request upTo h hi
    rw [hc] at hr
    obtain rfl : ChangePoints.Segments segments = r := by simpa using hr
    exact hcr
  obtain ⟨_, _, hchain⟩ := hcp
  have hv : Calendar.ValidDate request.instant := by
    obtain ⟨-, -, _, hset⟩ := accepted_setting h hi
    exact hset.instant
  obtain ⟨ds, next, hb⟩ := (chain_between hv hchain).2 i g hg
  obtain ⟨A, hsweep, hframes, houtlets, hlen, hsame⟩ := Constancy.nothing_changes p
    (atInstant request g.from) g.answer ds next s hb.valid hb.sweep hb.deps hb.noClock hb.isNext hs
    (ho.trans hb.offset.symm) hle (by
      intro d hd
      unfold segmentEnd at hlt
      rcases hb.ends d hd with ⟨g', hg', rfl⟩ | ⟨hl, hl' | ⟨-, hl'⟩⟩
      · rw [hg'] at hlt
        exact hlt
      · cases hl'
      · rw [List.getElem?_eq_none (by omega)] at hlt
        simp only at hlt
        omega)
  have hplace (j : Nat) : ∀ e, g.answer.entries.val[j]? = some e → ∃ e',
      A.entries.val[j]? = some e' ∧ e'.place = e.place ∧
        (ds[j]? ≠ some .clock → e'.analysis = e.analysis) := by
    intro e he
    have hj : j < A.entries.val.length := hlen ▸ (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨h1, -, h3⟩ := hsame j e _ he (List.getElem?_eq_getElem hj)
    exact ⟨_, List.getElem?_eq_getElem hj, h1, h3⟩
  obtain ⟨os, hanswer⟩ := hsweep.1
  obtain ⟨os', hof⟩ := segment_answers h hi hc (List.mem_of_getElem? hg)
  refine ⟨A, os, ⟨hanswer, ?_, ?_, ?_⟩, hsweep.2, hframes, houtlets, fun n hn => ?_⟩
  · rw [show ({ A with outlets := os } : Answer).frames = g.answer.frames from hframes]
    exact ⟨hof.good.tree.made, hof.good.tree.once, hof.good.tree.own⟩
  · intro j f pl hf hpl
    obtain ⟨e, he, rfl⟩ := hof.good.made j f pl
      (by rw [← hframes]; exact hf) hpl
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨e', he', hpe, -⟩ := hplace m e hm
    exact ⟨e', List.mem_of_getElem? he', hpe⟩
  · rw [show ({ A with outlets := os } : Answer).frames = g.answer.frames from hframes]
    exact hof.good.formed
  · rw [houtlets] at hn
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hn
    obtain ⟨e, he, -⟩ := hb.sweep.2.made k n hk
    obtain ⟨e', he', hpe, han⟩ := hplace n.val e he
    rw [he, he', Option.map_some, Option.map_some, hpe, han (hb.noClock n hn)]

/-- 12, theorem 8: between two change points, a sweep has the swept entries of the segment: at the
same places, with the same outcomes and the same open and asked keys. -/
theorem nothing_changes_between (h : planning.plan p limits = ok (.Accepted plan))
    (hi : intake.intake plan request = ok .Accepted)
    (hc : sweeps.change_points plan request upTo = ok (.Segments segments))
    (hg : segments.val[i]? = some g) (hs : Calendar.ValidDate s)
    (ho : offsetOf s = offsetOf request.instant)
    (hle : Calendar.instant g.from ≤ Calendar.instant s)
    (hlt : Calendar.instant s < Calendar.instant (segmentEnd segments.val upTo i)) :
    ∃ a, sweeps.sweep plan (atInstant request s) = ok a ∧ SameSwept g.answer a := by
  obtain ⟨A, os, hgood, hswept, hframes, houtlets, hsame⟩ := moved_segment h hi hc hg hs ho hle hlt
  have hi' := intake_atInstant h hi hs
  obtain ⟨a, ha, hsw, -⟩ := sweep_exists h hi'
  obtain ⟨os', hof⟩ := sweep_answers h hi' ha
  have hss := swept_agree hof.premises hgood hof.good hswept hsw.2
  refine ⟨a, ha, fun n e hne => ?_, fun n' e' he' => ?_⟩
  · have hx := hsame n (houtlets ▸ hne.1)
    rw [hne.2, Option.map_some] at hx
    obtain ⟨x, hxe, hxx⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨n', e', hne', hee⟩ := hss.left n x ⟨houtlets ▸ hne.1, hxe⟩
    simp only [Prod.mk.injEq] at hxx
    refine ⟨n', e', hne', ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hee
    rw [hxx.1, hframes] at h1
    rw [hxx.2, hframes] at h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨n, x, hnx, hee⟩ := hss.right n' e' he'
    have hx := hsame n hnx.1
    rw [hnx.2, Option.map_some] at hx
    obtain ⟨e, he, hxx⟩ := Option.map_eq_some_iff.mp hx.symm
    simp only [Prod.mk.injEq] at hxx
    refine ⟨n, e, ⟨houtlets ▸ hnx.1, he⟩, ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hee
    rw [← hxx.1, hframes] at h1
    rw [← hxx.2, hframes] at h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩

/-- 12, theorem 8, for the results: between two change points, an evaluation gives every result the
outcome and the open and asked keys that it has in the segment. -/
theorem results_between (h : planning.plan p limits = ok (.Accepted plan))
    (hi : intake.intake plan request = ok .Accepted)
    (hc : sweeps.change_points plan request upTo = ok (.Segments segments))
    (hg : segments.val[i]? = some g) (hs : Calendar.ValidDate s)
    (ho : offsetOf s = offsetOf request.instant)
    (hle : Calendar.instant g.from ≤ Calendar.instant s)
    (hlt : Calendar.instant s < Calendar.instant (segmentEnd segments.val upTo i)) :
    ∃ a, evaluation.eval plan (atInstant request s) = ok a ∧
      ∀ d, p.definitions.val[p.root.val]? = some d →
        a.outlets.val.length = d.outlets.val.length ∧
        ∀ (k : Nat) (o : Outlet), d.outlets.val[k]? = some o → ∃ n e m e',
          SweptEntry g.answer n e ∧ a.outlets.val[k]? = some m ∧ a.entries.val[m.val]? = some e' ∧
          e.place = (⟨2#usize, o.body⟩ : Place) ∧ e'.place = e.place ∧
          SameEntry g.answer a e e' := by
  obtain ⟨A, os, hgood, hswept, hframes, houtlets, hsame⟩ := moved_segment h hi hc hg hs ho hle hlt
  have hi' := intake_atInstant h hi hs
  obtain ⟨a, ha, hanswer, -⟩ := eval_law p limits plan (atInstant request s) h hi'
  have hof := eval_answer h hi' ha
  refine ⟨a, ha, fun d hd => ⟨(hanswer.outlets d hd).1, fun k o hk => ?_⟩⟩
  obtain ⟨m, hm, hmp⟩ := (hanswer.outlets d hd).2 k o hk
  obtain ⟨e', he', hpe'⟩ := Option.map_eq_some_iff.mp hmp
  obtain ⟨n, hn, hnp⟩ := hswept.roots d hd o (List.mem_of_getElem? hk)
  obtain ⟨x, hx, hpx⟩ := Option.map_eq_some_iff.mp hnp
  have hxe := hsame n hn
  rw [hx, Option.map_some] at hxe
  obtain ⟨e, he, hee⟩ := Option.map_eq_some_iff.mp hxe.symm
  simp only [Prod.mk.injEq] at hee
  have hagree : SameEntry A a x e' :=
    entry_agrees (os' := a.outlets) hof.premises hgood hof.good (List.mem_of_getElem? hx)
      (List.mem_of_getElem? he') (by
        rw [hpx, hpe']
        exact ⟨rfl, (same_root hgood.isAnswer.root hanswer.root hgood.tree hof.good.tree
          hof.premises).2.2⟩)
  obtain ⟨h1, h2, h3, h4⟩ := hagree
  rw [← hee.1, hframes] at h1
  rw [← hee.2, hframes] at h2 h3 h4
  exact ⟨n, e, m, e', ⟨houtlets ▸ hn, he⟩, hm, he', hee.1.trans hpx,
    hpe'.trans (hee.1.trans hpx).symm, h1, h2, h3, h4⟩

end

end Lemma.Proofs
