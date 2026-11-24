import Proofs.Evaluation
import Specification.ChangePoints

/-! The machine (`core/src/evaluation/steps.rs`), and `EvalLaw`. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation.walks evaluation.choices evaluation evaluation.steps evaluation.rules evaluation.parameters evaluation.elements evaluation.quantities evaluation.machine Specification

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {t : evaluation.table.Table} {place : Place} {node : Node} {state : State}

/-! ## States and more entries or frames -/

theorem ElementsIn.entry {p : Program} {frames : List Frame} {es : List Entry} {each : Each}
    {ts : List Thunk} {ks : List Usize} {s : Elements} (e : Entry)
    (h : ElementsIn p frames es place node each ts ks s) :
    ElementsIn p frames (es ++ [e]) place node each ts ks s where
  list α hα := h.list α hα.extend
  made := h.made
  consecutive := h.consecutive
  state := by
    have hst := h.state
    cases ho : each.operator <;> rw [ho] at hst <;> simp only at hst ⊢
    case Map => exact hst
    case Find y => exact ⟨hst.1, hst.2.extend e⟩
    all_goals exact hst.extend e

theorem ElementsIn.frames {p : Program} {frames : List Frame} {es : List Entry} {each : Each}
    {ts : List Thunk} {ks : List Usize} {s : Elements} (more : List Frame)
    (hv : Valid p frames place) (h : ElementsIn p frames es place node each ts ks s) :
    ElementsIn p (frames ++ more) es place node each ts ks s where
  list := h.list
  made := elements_extend more h.made
  consecutive := h.consecutive
  state := by
    have hst := h.state
    cases ho : each.operator <;> rw [ho] at hst <;> simp only at hst ⊢
    case Find y =>
      rw [keyAt_extend more hv]
      exact ⟨hst.1, hst.2.frames more⟩
    all_goals exact hst

theorem HeadedAt.entry {p : Program} {frames : List Frame} {es : List Entry} {ps : List Place}
    {term : Term} (e : Entry) (h : HeadedAt p request frames es place ps term) :
    HeadedAt p request frames (es ++ [e]) place ps term := by
  cases term with
  | Quantity q =>
    obtain ⟨o, w, d, h1, h2, h3⟩ := h
    exact ⟨o, w, d, h1, fun α hα => h2 α hα.extend, h3⟩
  | Magnitude m =>
    obtain ⟨q, family, owner, h1, h2⟩ := h
    exact ⟨q, family, owner, fun α hα => h1 α hα.extend, h2⟩
  | Given x =>
    obtain ⟨f, definition, parameter, g, m, o, w, d, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨f, definition, parameter, g, m, o, w, d, h1, h2, h3, h4, h5, h6,
      fun α hα => h7 α hα.extend, h8⟩
  | Sized op terms sizing =>
    cases sizing with
    | Keep j => exact h.elim
    | Fresh family owner =>
      cases owner with
      | none => exact h.elim
      | some o =>
        obtain ⟨h1, w, h2⟩ := h
        exact ⟨h1, w, fun α hα => h2 α hα.extend⟩
  | _ => exact h.elim

theorem HeadedAt.frames {p : Program} {frames : List Frame} {es : List Entry} {ps : List Place}
    {term : Term} (more : List Frame) (h : HeadedAt p request frames es place ps term) :
    HeadedAt p request (frames ++ more) es place ps term := by
  cases term with
  | Quantity q =>
    obtain ⟨o, w, d, h1, h2, h3, h4⟩ := h
    exact ⟨o, w, d, h1, h2, ownedBy_extend more h3, h4⟩
  | Magnitude m =>
    obtain ⟨q, family, owner, h1, h2⟩ := h
    refine ⟨q, family, owner, h1, ?_⟩
    rcases h2 with h2 | ⟨w, d, h2, h3, h4⟩
    · exact .inl h2
    · exact .inr ⟨w, d, h2, ownedBy_extend more h3, h4⟩
  | Given x =>
    obtain ⟨f, definition, parameter, g, m, o, w, d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    exact ⟨f, definition, parameter, g, m, o, w, d, get_extend more h1,
      definitionAt_extend more h2, h3, h4, h5, h6, h7, ownedBy_extend more h8, h9⟩
  | Sized op terms sizing =>
    cases sizing with
    | Keep j => exact h.elim
    | Fresh family owner =>
      cases owner with
      | none => exact h.elim
      | some o => exact h
  | _ => exact h.elim

theorem StateOk.entry {p : Program} {frames : List Frame} {es : List Entry} (e : Entry)
    (h : StateOk p request frames es place node state) :
    StateOk p request frames (es ++ [e]) place node state := by
  cases state with
  | Start => trivial
  | Walk w => obtain ⟨mode, ts, hw, h⟩ := h; exact ⟨mode, ts, hw, h.extend e⟩
  | Choice c => obtain ⟨d, bs, h0, h1, h2⟩ := h; exact ⟨d, bs, h0, h1, h2.extend e⟩
  | Refining r =>
    obtain ⟨x, hx, ⟨fr, df, pm, v, h1, h2, h3, h4, h5, h6, h7⟩⟩ := h
    exact ⟨x, hx, ⟨fr, df, pm, v, h1, h2, h3, h4, fun α hα => h5 α hα.extend, h6, h7.extend e⟩⟩
  | Elements s =>
    obtain ⟨each, ts, ks, ht, h⟩ := h
    exact ⟨each, ts, ks, ht, h.entry e⟩
  | Headed w => obtain ⟨ps, h1, h2⟩ := h; exact ⟨ps, h1.entry e, h2.extend e⟩

theorem StateOk.frames {p : Program} {frames : List Frame} {es : List Entry} (more : List Frame)
    (hv : Valid p frames place) (h : StateOk p request frames es place node state) :
    StateOk p request (frames ++ more) es place node state := by
  cases state with
  | Start => trivial
  | Walk w => exact h
  | Choice c =>
    obtain ⟨d, bs, h0, h1, h2⟩ := h
    exact ⟨d, bs, h0, h1, keyAt_extend more hv ▸ h2.frames more⟩
  | Refining r =>
    obtain ⟨x, hx, ⟨fr, df, pm, v, h1, h2, h3, h4, h5, h6, h7⟩⟩ := h
    exact ⟨x, hx, ⟨fr, df, pm, v, get_extend more h1, definitionAt_extend more h2, h3, h4, h5,
      predicate_extend more h6, h7⟩⟩
  | Elements s =>
    obtain ⟨each, ts, ks, ht, h⟩ := h
    exact ⟨each, ts, ks, ht, h.frames more hv⟩
  | Headed w => obtain ⟨ps, h1, h2⟩ := h; exact ⟨ps, h1.frames more, h2⟩

/-! ## Tasks -/

/-- A task that is begun and not ended. -/
structure TaskOk (plan : Plan) (request : Request) (t : evaluation.table.Table) (k : Task) : Prop where
  valid : Valid plan.program t.frames.val k.place
  absent : Absent plan t k.place
  state : ∃ node, plan.program.terms.val[k.place.term.val]? = some node ∧
    StateOk plan.program request t.frames.val t.entries.val k.place node k.state

/-- The tasks of a running machine: each is of a place below the one it was begun by. -/
structure TasksOk (plan : Plan) (request : Request) (t : evaluation.table.Table) (root : Place)
    (ks : List Task) : Prop where
  each : ∀ k ∈ ks, TaskOk plan request t k
  descending : ks.Pairwise
    (fun a b => (keyAt plan.program t.frames.val b.place).Below
      (keyAt plan.program t.frames.val a.place))
  root : ks.head?.map (·.place) = some root

/-- The places of the tasks for which frames are made. -/
def pendingOf (ks : List Task) : List Place :=
  (ks.filter fun k => hasFrames k.state).map (·.place)

theorem pendingOf_append (a b : List Task) : pendingOf (a ++ b) = pendingOf a ++ pendingOf b := by
  simp [pendingOf]

theorem pendingOf_length (ks : List Task) : (pendingOf ks).length ≤ ks.length := by
  unfold pendingOf
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem mem_pendingOf {ks : List Task} {pl : Place} (h : pl ∈ pendingOf ks) :
    ∃ k ∈ ks, k.place = pl := by
  unfold pendingOf at h
  rw [List.mem_map] at h
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, (List.mem_filter.mp hk).1, rfl⟩

/-- The places with entries and the places being evaluated have different slots. -/
theorem room {ks : List Task} (hs : Setting plan request owners)
    (hok : TableIs plan request pending t) (heach : ∀ k ∈ ks, TaskOk plan request t k)
    (hdesc : ks.Pairwise
      (fun a b => (keyAt plan.program t.frames.val b.place).Below
      (keyAt plan.program t.frames.val a.place))) :
    t.entries.val.length + ks.length ≤ t.slots.val.length := by
  have hnd : (t.entries.val.map (fun e => slotOf plan.program plan.layout t.frames.val e.place) ++
      ks.map (fun k => slotOf plan.program plan.layout t.frames.val k.place)).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_iff_injective_get]
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [List.length_map] at hi hj
      simp only [List.get_eq_getElem, List.getElem_map] at hij
      have hp := slot_inj hs.layout (hok.valid _ (List.getElem_mem hi))
        (hok.valid _ (List.getElem_mem hj)) hij
      simpa using TableOk.unique hok (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hp
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hdesc
      intro he
      have hp := slot_inj hs.layout (heach a ha).valid (heach b hb).valid he
      rw [hp] at hab
      exact Key.Below.irrefl _ hab
    · rintro a ha b hb rfl
      rw [List.mem_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨k, hk, hkx⟩ := hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨u, -, hu⟩ := hok.slot i _ (List.getElem?_eq_getElem hi)
      have := (heach k hk).absent
      unfold Absent at this
      rw [hkx, hu] at this
      simp at this
  have hsub : (t.entries.val.map (fun e => slotOf plan.program plan.layout t.frames.val e.place) ++
      ks.map (fun k => slotOf plan.program plan.layout t.frames.val k.place)) ⊆
      List.range t.slots.val.length := by
    intro a ha
    rw [List.mem_range, hok.length]
    rcases List.mem_append.mp ha with ha | ha
    · rw [List.mem_map] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      exact slot_lt hs.layout (hok.valid x hx)
    · rw [List.mem_map] at ha
      obtain ⟨k, hk, rfl⟩ := ha
      exact slot_lt hs.layout (heach k hk).valid
  have := (hnd.subperm hsub).length_le
  simpa using this

/-! ## Entries -/

/-- An entry more. -/
theorem TableOk.push {slots : List (Option Usize)} {p : Program} {layout : Layout}
    {frames : List Frame} {bases : List Usize} {es : List Entry}
    (hok : TableOk p layout request pending frames bases es slots) {pending' : List Place}
    {pl : Place} (hv : Valid p frames pl)
    (ha : slots[slotOf p layout frames pl]? = some none) {node : Node}
    (ht : p.terms.val[pl.term.val]? = some node) {c : Conclusion}
    (hw : Wf (placesOf p frames) c.analysis) 
    (hT : OutcomeIs p frames (keyAt p frames pl) c.analysis.outcome node.ty)
    (hr : Ruled p request frames es pl (reading c.analysis) c.reads.val node.term) {u : Usize}
    (hu : u.val = es.length) (hpend : ∀ x ∈ pending, x = pl ∨ x ∈ pending') :
    TableOk p layout request pending' frames bases (es ++ [⟨pl, c.analysis, c.reads⟩])
      (slots.set (slotOf p layout frames pl) (some u)) where
  made := hok.made
  bases := hok.bases
  length := by rw [List.length_set]; exact hok.length
  valid e he := by
    rcases List.mem_append.mp he with he | he
    · exact hok.valid e he
    · rw [List.mem_singleton.mp he]; exact hv
  slot i e hi := by
    rcases get_one hi with hi | ⟨hi', rfl⟩
    · obtain ⟨v, hv', hs⟩ := hok.slot i e hi
      refine ⟨v, hv', ?_⟩
      rw [List.getElem?_set_ne, hs]
      intro heq
      rw [heq, hs] at ha
      simp at ha
    · refine ⟨u, by omega, ?_⟩
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp ha).1]
  entry n v hv' := by
    by_cases hn : n = slotOf p layout frames pl
    · subst hn
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp ha).1] at hv'
      simp only [Option.some.injEq] at hv'
      subst hv'
      exact ⟨_, by rw [hu, List.getElem?_concat_length], rfl⟩
    · rw [List.getElem?_set_ne (fun h => hn h.symm)] at hv'
      obtain ⟨e, he, hp⟩ := hok.entry n v hv'
      exact ⟨e, get_extend _ he, hp⟩
  wf e he := by
    rcases List.mem_append.mp he with he | he
    · exact hok.wf e he
    · rw [List.mem_singleton.mp he]; exact hw
  typed e he := by
    rcases List.mem_append.mp he with he | he
    · exact hok.typed e he
    · rw [List.mem_singleton.mp he]
      intro n hn
      simp only at hn ⊢
      rw [ht] at hn
      exact Option.some.inj hn ▸ hT
  before i e hi r hr' := by
    rcases get_one hi with hi | ⟨hi', rfl⟩
    · exact hok.before i e hi r hr'
    · obtain ⟨places, hrd, -⟩ := hr
      rw [hi']
      exact hrd.scope r hr'
  ruled e he := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨n, h1, places, h2, h3⟩ := hok.ruled e he
      exact ⟨n, h1, places, h2.extend _, fun α hα => h3 α hα.extend⟩
    · rw [List.mem_singleton.mp he]
      obtain ⟨places, h2, h3⟩ := hr
      exact ⟨node, ht, places, h2.extend _, fun α hα => h3 α hα.extend⟩
  origins i f q hf ho := by
    rcases hok.origins i f q hf ho with ⟨e, he, hep⟩ | hp
    · exact .inl ⟨e, List.mem_append_left _ he, hep⟩
    · rcases hpend q hp with rfl | hp'
      · exact .inl ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
      · exact .inr hp'
  born := hok.born.grow (List.prefix_refl _) (List.prefix_append _ _) fun k f hk hl => by
    have := (List.getElem?_eq_some_iff.mp hk).1
    omega

theorem finish_spec (hs : Setting plan request owners)
    (hok : TableIs plan request pending t) {pending' : List Place} {pl : Place}
    (hv : Valid plan.program t.frames.val pl) (ha : Absent plan t pl) {node : Node}
    (ht : plan.program.terms.val[pl.term.val]? = some node) {c : Conclusion}
    (hw : Wf (placesOf plan.program t.frames.val) c.analysis)
    (hT : OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val pl)
      c.analysis.outcome node.ty)
    (hr : Ruled plan.program request t.frames.val t.entries.val pl (reading c.analysis)
      c.reads.val node.term)
    (hlt : t.entries.val.length < t.slots.val.length)
    (hpend : ∀ x ∈ pending, x = pl ∨ x ∈ pending') :
    evaluation.machine.finish plan.layout t pl c ⦃ r => TableIs plan request pending' r ∧
      r.entries.val = t.entries.val ++ [⟨pl, c.analysis, c.reads⟩] ∧ r.frames = t.frames ∧
      ∀ q, Valid plan.program t.frames.val q → q ≠ pl → Absent plan t q → Absent plan r q ⦄ := by
  unfold evaluation.machine.finish
  have hsp := slot_spec hs hok hv
  step with hsp as ⟨sl, hsl, hlt2⟩
  step as ⟨_, back, h1, h2⟩
  have hcap := t.slots.property
  have : t.entries.length < Usize.max := by scalar_tac
  step as ⟨v, hv'⟩
  have hpush := hok.push hv ha ht hw hT hr (u := alloc.vec.Vec.len t.entries) (by simp)
    hpend
  refine ⟨?_, hv', ?_⟩
  · unfold TableIs
    simp only [hv', h2, alloc.vec.Vec.set_val_eq, hsl]
    exact hpush
  · intro q hq hne habs
    unfold Absent at habs ⊢
    simp only [h2, alloc.vec.Vec.set_val_eq, hsl]
    rw [List.getElem?_set_ne]
    · exact habs
    · intro he
      exact hne (slot_inj hs.layout hv hq he).symm

/-! ## What is needed (10.1) -/

/-- The term of a place needs the other place. -/
def PlaceNeeds (plan : Plan) (request : Request) (t : evaluation.table.Table) (q pl : Place) : Prop :=
  ∃ node, plan.program.terms.val[q.term.val]? = some node ∧ Needs plan request t q node.term pl

/-- The places being evaluated: each but the first is needed by the one before, and every entry
from a position is read by a later one, or needed by one of the places. -/
structure NeededOk (plan : Plan) (request : Request) (t : evaluation.table.Table) (n : Nat)
    (ps : List Place) : Prop where
  chain : ps.IsChain (PlaceNeeds plan request t)
  entries : ∀ (i : Nat) e, n ≤ i → t.entries.val[i]? = some e →
    ReadLater t.entries.val i ∨ ∃ q ∈ ps, PlaceNeeds plan request t q e.place

theorem _root_.Lemma.Specification.ReadLater.extend {es : List Entry} {i : Nat} (more : List Entry) (h : ReadLater es i) :
    ReadLater (es ++ more) i := by
  obtain ⟨j, e, h1, h2, h3⟩ := h
  exact ⟨j, e, h1, get_extend more h2, h3⟩

theorem Agree.prefix {es es' : List Entry} {α : Analyses} (h : Agree es' α) (hp : es <+: es') :
    Agree es α := fun e he => h e (hp.subset he)

theorem PlaceNeeds.grow {t' : evaluation.table.Table} {q pl : Place} (h : PlaceNeeds plan request t q pl)
    (he : t.entries.val <+: t'.entries.val) (hf : t.frames.val <+: t'.frames.val) :
    PlaceNeeds plan request t' q pl := by
  obtain ⟨node, hn, h⟩ := h
  obtain ⟨some', hsome⟩ := hf
  refine ⟨node, hn, fun more α a reads htree hα hrule => ?_⟩
  rw [← hsome, List.append_assoc] at htree hrule
  exact h _ α a reads htree (hα.prefix he) hrule

theorem NeededOk.grow {t' : evaluation.table.Table} {n : Nat} {ps : List Place}
    (h : NeededOk plan request t n ps) (hg : Grown t t') : NeededOk plan request t' n ps where
  chain := h.chain.imp fun _ _ hn => hn.grow (by rw [hg.entries]) hg.frames
  entries i e hi he := by
    rw [hg.entries] at he ⊢
    refine (h.entries i e hi he).imp_right ?_
    rintro ⟨q, hq, hn⟩
    exact ⟨q, hq, hn.grow (by rw [hg.entries]) hg.frames⟩

/-- A place more is evaluated, which the last one needs. -/
theorem NeededOk.push {n : Nat} {ps : List Place} {q pl : Place}
    (h : NeededOk plan request t n (ps ++ [q])) (hn : PlaceNeeds plan request t q pl) :
    NeededOk plan request t n (ps ++ [q] ++ [pl]) where
  chain := by
    rw [List.isChain_append]
    refine ⟨h.chain, List.isChain_singleton _, fun x hx y hy => ?_⟩
    rw [List.getLast?_concat] at hx
    cases hx
    cases hy
    exact hn
  entries i e hi he := (h.entries i e hi he).imp_right fun ⟨q', hq', h'⟩ =>
    ⟨q', List.mem_append_left _ hq', h'⟩

/-- An entry that a place needs is read by the entry of the place. -/
theorem PlaceNeeds.read (hok : TableIs plan request pending t) {q : Place} {i : Nat} {e : Entry}
    (hi : t.entries.val[i]? = some e) (h : PlaceNeeds plan request t q e.place) {node : Node}
    (hn : plan.program.terms.val[q.term.val]? = some node) {a : Reading} {reads : List Read}
    (hr : Ruled plan.program request t.frames.val t.entries.val q a reads node.term) :
    ∃ x ∈ reads, x.entry.val = i := by
  obtain ⟨node', hn', h⟩ := h
  obtain rfl := Option.some.inj (hn'.symm.trans hn)
  obtain ⟨places, hreads, hrule⟩ := hr
  obtain ⟨b, hb⟩ := h [] _ a places (by rw [List.append_nil]; exact hok.made.tree) hok.agree
    (by rw [List.append_nil]; exact hrule _ hok.agree)
  have hm : (some e.place, b) ∈ readPlaces t.entries.val reads := by
    rw [hreads]
    exact List.mem_map.mpr ⟨_, hb, rfl⟩
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
  refine ⟨x, hx, ?_⟩
  simp only [Prod.mk.injEq] at hxe
  obtain ⟨e', he', hp⟩ := Option.map_eq_some_iff.mp hxe.1
  exact TableOk.unique hok he' hi hp

/-- The last place has its entry: what it needed is read by it. -/
theorem NeededOk.finish {t' : evaluation.table.Table} {n : Nat} {ps : List Place} {q : Place}
    (h : NeededOk plan request t n (ps ++ [q])) (hok : TableIs plan request pending t)
    {node : Node} (hn : plan.program.terms.val[q.term.val]? = some node) {c : Conclusion}
    (hr : Ruled plan.program request t.frames.val t.entries.val q (reading c.analysis)
      c.reads.val node.term) (hf : t'.frames = t.frames)
    (he : t'.entries.val = t.entries.val ++ [⟨q, c.analysis, c.reads⟩]) :
    (∀ i, n ≤ i → i < t.entries.val.length → ReadLater t'.entries.val i ∨
      ∃ q' ∈ ps, ∃ e, t'.entries.val[i]? = some e ∧ PlaceNeeds plan request t' q' e.place) ∧
    (ps ≠ [] → NeededOk plan request t' n ps) := by
  have hpre : t.entries.val <+: t'.entries.val := by rw [he]; exact List.prefix_append _ _
  have hfpre : t.frames.val <+: t'.frames.val := by rw [hf]
  have hold : ∀ i, n ≤ i → i < t.entries.val.length → ReadLater t'.entries.val i ∨
      ∃ q' ∈ ps, ∃ e, t'.entries.val[i]? = some e ∧ PlaceNeeds plan request t' q' e.place := by
    intro i hi hlt
    have hie := List.getElem?_eq_getElem hlt
    rcases h.entries i _ hi hie with hl | ⟨q', hq', hnd⟩
    · rw [he]
      exact .inl (hl.extend _)
    · rcases List.mem_append.mp hq' with hq' | hq'
      · exact .inr ⟨q', hq', _, by rw [he]; exact get_extend _ hie, hnd.grow hpre hfpre⟩
      · rw [List.mem_singleton.mp hq'] at hnd
        obtain ⟨x, hx, hxi⟩ := hnd.read hok hie hn hr
        refine .inl ⟨t.entries.val.length, ⟨q, c.analysis, c.reads⟩, hlt, ?_, x, hx, hxi⟩
        rw [he, List.getElem?_concat_length]
  refine ⟨hold, fun hne => ⟨?_, fun i e hi hie => ?_⟩⟩
  · have hc := h.chain
    rw [List.isChain_append] at hc
    exact hc.1.imp fun _ _ hnd => hnd.grow hpre hfpre
  · rcases Nat.lt_or_ge i t.entries.val.length with hlt | hge
    · rcases hold i hi hlt with hl | ⟨q', hq', e', he', hnd⟩
      · exact .inl hl
      · rw [hie] at he'
        obtain rfl := Option.some.inj he'
        exact .inr ⟨q', hq', hnd⟩
    · rw [he] at hie
      rcases get_one hie with hie | ⟨-, rfl⟩
      · have := (List.getElem?_eq_some_iff.mp hie).1
        omega
      · right
        have hc := h.chain
        rw [List.isChain_append] at hc
        obtain ⟨l, hl⟩ : ∃ l, ps.getLast? = some l := ⟨_, List.getLast?_eq_some_getLast hne⟩
        exact ⟨l, List.mem_of_getLast? hl, (hc.2.2 l hl q rfl).grow hpre hfpre⟩

/-! ## The machine -/

/-- The suspended tasks, the last one last. -/
def suspended : Stack → List Task
  | .Empty => []
  | .Suspended k s => suspended s ++ [k]

/-- The tasks of a machine that is at one. -/
def tasks (m : Machine) (k : Task) : List Task := suspended m.stack ++ [k]

/-- The places that the machine is evaluating. -/
def placesIn (m : Machine) (k : Task) : List Place := (tasks m k).map (·.place)

/-- What is known of a machine that is at a task. -/
structure Running (plan : Plan) (request : Request) (root : Place) (m : Machine) (k : Task) :
    Prop where
  depth : m.depth.val = (suspended m.stack).length
  table : TableIs plan request (pendingOf (tasks m k)) m.table
  tasks : TasksOk plan request m.table root (tasks m k)

/-- The table of a run. -/
def tableOf : Run → evaluation.table.Table
  | .Going m _ => m.table
  | .Done t => t

/-- What is known of a run. -/
def RunOk (plan : Plan) (request : Request) (root : Place) : Run → Prop
  | .Going m k => Running plan request root m k
  | .Done t => TableIs plan request [] t ∧ (t.entries.val.getLast?).map (·.place) = some root

/-- What is needed of what a run evaluates, from a position of the entries. -/
def RunNeeds (plan : Plan) (request : Request) (n : Nat) : Run → Prop
  | .Going m k => NeededOk plan request m.table n (placesIn m k)
  | .Done t => ∀ i, n ≤ i → i + 1 < t.entries.val.length → ReadLater t.entries.val i

/-- How much a machine at a task still has to do. -/
def taskWork (plan : Plan) (m : Machine) (k : Task) : Nat :=
  4 * (plan.bound.val - m.table.entries.val.length) - 2 * m.depth.val -
    (if hasFrames k.state = true then 1 else 0)

/-- How much a run still has to do. -/
def work (plan : Plan) : Run → Nat
  | .Going m k => taskWork plan m k
  | .Done _ => 0

/-- What a run becomes by a step of a machine at a task. -/
structure Steps (plan : Plan) (request : Request) (root : Place) (m : Machine) (k : Task)
    (r : Run) : Prop where
  ok : RunOk plan request root r
  work : work plan r < taskWork plan m k
  entries : m.table.entries.val <+: (tableOf r).entries.val
  frames : m.table.frames.val <+: (tableOf r).frames.val
  needs : ∀ n, NeededOk plan request m.table n (placesIn m k) → RunNeeds plan request n r

@[step]
theorem start_spec (pl : Place) : evaluation.machine.start pl ⦃ k => k.place = pl ∧ k.state = .Start ⦄ := by
  unfold evaluation.machine.start
  simp

variable {root : Place} {m : Machine} {k : Task}

theorem tasks_length : (tasks m k).length = (suspended m.stack).length + 1 := by
  simp [tasks]

theorem descend_spec (hs : Setting plan request owners) (hm : Running plan request root m k)
    {node : Node} (hn : plan.program.terms.val[k.place.term.val]? = some node) {pl : Place}
    {s : State} (hstep : StepOk plan request m.table k.place node k.state (.Need pl s)) :
    evaluation.machine.descend plan.bound m ⟨k.place, s⟩ pl ⦃ r =>
      Steps plan request root m k r ⦄ := by
  obtain ⟨hv, hrank, habs, hst, href, hneeds⟩ := hstep
  have htab := hm.table
  have hts := hm.tasks
  have hd := hm.depth
  have hcok := hts.each k (by simp [tasks])
  have hdesc := hts.descending
  simp only [tasks] at hdesc
  rw [List.pairwise_append] at hdesc
  have hkok : TaskOk plan request m.table ⟨k.place, s⟩ :=
    ⟨hcok.valid, hcok.absent, node, hn, hst⟩
  have hnew : ∀ k' : Task, k'.place = pl → k'.state = .Start → TaskOk plan request m.table k' := by
    intro k' h1 h2
    obtain ⟨f, n, hf, hnn, hsc⟩ := hv
    refine ⟨by rw [h1]; exact ⟨f, n, hf, hnn, hsc⟩, by rw [h1]; exact habs, n,
      by rw [h1]; exact hnn, by rw [h2]; trivial⟩
  have hks : ∀ k' : Task, k'.place = pl → k'.state = .Start →
      TasksOk plan request m.table root (suspended m.stack ++ [⟨k.place, s⟩] ++ [k']) := by
    intro k' h1 h2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | rfl) | rfl
      · exact hts.each x (by simp [tasks, hx])
      · exact hkok
      · exact hnew _ h1 h2
    · rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hdesc.1, by simp, ?_⟩, by simp, ?_⟩
      · intro x hx y hy
        rw [List.mem_singleton] at hy
        subst hy
        exact hdesc.2.2 x hx k (by simp)
      · intro x hx y hy
        rw [List.mem_singleton] at hy
        subst hy
        rw [h1]
        rcases List.mem_append.mp hx with hx | hx
        · exact hrank.trans (hdesc.2.2 x hx k (by simp))
        · rw [List.mem_singleton.mp hx]; exact hrank
    · have hr := hts.root
      simp only [tasks] at hr
      cases hl : suspended m.stack with
      | nil => rw [hl] at hr; simpa using hr
      | cons a l => rw [hl] at hr; simpa using hr
  have hks0 := hks (⟨pl, .Start⟩ : Task) rfl rfl
  have hr2 := room hs htab hks0.each hks0.descending
  have hr3 := TableOk.room hs htab
  have hl2 : (suspended m.stack ++ [(⟨k.place, s⟩ : Task)] ++ [(⟨pl, .Start⟩ : Task)]).length =
      m.depth.val + 2 := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [hl2] at hr2
  have hbmax : plan.bound.val ≤ Usize.max := by scalar_tac
  unfold evaluation.machine.descend
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step
  step as ⟨i3, hi3⟩
  step as ⟨k', hk1, hk2⟩
  have hk0 : hasFrames k'.state = false := by rw [hk2]; rfl
  refine ⟨⟨?_, ?_, hks k' hk1 hk2⟩, ?_, List.prefix_refl _, List.prefix_refl _, fun n hneed => ?_⟩
  · simp only [hi3, suspended, List.length_append, List.length_singleton]; omega
  · have hp : pendingOf (suspended m.stack ++ [⟨k.place, s⟩] ++ [k']) = pendingOf (tasks m k) := by
      rw [pendingOf_append, pendingOf_append, tasks, pendingOf_append]
      cases hb : hasFrames k.state <;> simp [pendingOf, href, hk0, hb]
    have : tasks { m with stack := .Suspended ⟨k.place, s⟩ m.stack, depth := i3 } k' =
        suspended m.stack ++ [⟨k.place, s⟩] ++ [k'] := rfl
    rw [this, hp]
    exact htab
  · have hle : (if hasFrames k.state = true then 1 else 0) ≤ 1 := by split <;> omega
    simp only [work, taskWork, hi3, hk0, Bool.false_eq_true, ite_false]
    omega
  · unfold placesIn tasks at hneed
    rw [List.map_append, List.map_singleton] at hneed
    simp only [RunNeeds, placesIn, tasks, suspended, List.map_append, List.map_singleton, hk1]
    exact hneed.push ⟨node, hn, hneeds⟩

/-- Ending a place, in the table it has made. -/
theorem ascend_spec (hs : Setting plan request owners)
    (hd : m.depth.val = (suspended m.stack).length)
    (hts : TasksOk plan request m.table root (tasks m k))
    (htab : TableIs plan request pending m.table)
    (hpend : ∀ x ∈ pending, x = k.place ∨ x ∈ pendingOf (suspended m.stack))
    {node : Node} (hn : plan.program.terms.val[k.place.term.val]? = some node) {c : Conclusion}
    (hw : Wf (placesOf plan.program m.table.frames.val) c.analysis)
    (hT : OutcomeIs plan.program m.table.frames.val (keyAt plan.program m.table.frames.val k.place)
      c.analysis.outcome node.ty)
    (hr : Ruled plan.program request m.table.frames.val m.table.entries.val k.place
      (reading c.analysis) c.reads.val node.term) :
    evaluation.machine.ascend plan.layout m k.place c ⦃ r =>
      Steps plan request root m k r ⦄ := by
  have hcok := hts.each k (by simp [tasks])
  have hroom := room hs htab hts.each hts.descending
  rw [tasks_length, ← hd] at hroom
  have hbound := TableOk.room hs htab
  have hdesc := hts.descending
  simp only [tasks] at hdesc
  rw [List.pairwise_append] at hdesc
  unfold evaluation.machine.ascend
  have hfin := finish_spec hs htab hcok.valid hcok.absent hn hw hT hr (by omega) hpend
  step with hfin as ⟨t', ht', hes, hfr, hsl⟩
  have hentries : t'.entries.val.length = m.table.entries.val.length + 1 := by rw [hes]; simp
  have hpre : m.table.entries.val <+: t'.entries.val := by rw [hes]; exact List.prefix_append _ _
  have hfpre : m.table.frames.val <+: t'.frames.val := by rw [hfr]
  unfold evaluation.machine.resume
  cases hstack : m.stack with
  | Empty =>
    rw [hstack] at ht' hd
    simp only [spec_ok]
    simp only [suspended, List.length_nil] at hd
    refine ⟨⟨by simpa [pendingOf, suspended] using ht', ?_⟩, ?_, hpre, hfpre, fun n hneed => ?_⟩
    · have hroot := hts.root
      simp only [tasks, hstack, suspended, List.nil_append] at hroot
      simp only [hes, List.getLast?_concat]
      simpa using hroot
    · simp only [work, taskWork, hd]
      split_ifs <;> omega
    · unfold placesIn tasks at hneed
      rw [List.map_append, List.map_singleton, hstack, suspended, List.map_nil] at hneed
      intro i hi hlt
      rcases (hneed.finish htab hn hr hfr hes).1 i hi (by omega) with hl | ⟨q, hq, -⟩
      · exact hl
      · simp at hq
  | Suspended k' rest =>
    rw [hstack] at ht' hdesc hd
    simp only [suspended, List.length_append, List.length_singleton] at hd
    have hmem : ∀ x ∈ suspended rest ++ [k'], x ∈ tasks m k := by
      intro x hx
      rw [tasks, hstack]
      exact List.mem_append_left _ hx
    step as ⟨i, hi⟩
    refine ⟨⟨by simp only; omega, ht', ?_, hfr ▸ hdesc.1, ?_⟩, ?_, hpre, hfpre, fun n hneed => ?_⟩
    · intro x hx
      have hxok := hts.each x (hmem x hx)
      have hne : x.place ≠ k.place := by
        intro he
        have := hdesc.2.2 x hx k (by simp)
        rw [he] at this
        exact Key.Below.irrefl _ this
      obtain ⟨n, hnn, hst⟩ := hxok.state
      refine ⟨by rw [hfr]; exact hxok.valid, hsl _ hxok.valid hne hxok.absent, n, hnn, ?_⟩
      rw [hfr, hes]
      exact hst.entry _
    · have hroot := hts.root
      simp only [tasks, hstack, suspended] at hroot ⊢
      cases hl : suspended rest with
      | nil => rw [hl] at hroot; simpa using hroot
      | cons a l => rw [hl] at hroot; simpa using hroot
    · simp only [work, taskWork, hentries]
      split_ifs <;> omega
    · unfold placesIn tasks at hneed
      rw [List.map_append, List.map_singleton, hstack] at hneed
      exact (hneed.finish htab hn hr hfr hes).2 (by simp [suspended])

/-- A task in a table with more frames. -/
theorem TaskOk.grow {t' : evaluation.table.Table} {k : Task} (h : TaskOk plan request t k)
    (hg : Grown t t') : TaskOk plan request t' k := by
  obtain ⟨more, hmore⟩ := hg.frames
  obtain ⟨n, hn, hst⟩ := h.state
  obtain ⟨f, n', hfr, -, -⟩ := h.valid
  refine ⟨?_, ?_, n, hn, ?_⟩
  · rw [← hmore]; exact h.valid.extend more
  · have := h.absent
    unfold Absent at this ⊢
    rw [← hmore, slotOf_extend more (List.getElem?_eq_some_iff.mp hfr).1]
    exact hg.slots _ _ this
  · rw [← hmore, hg.entries]; exact hst.frames more h.valid

theorem TasksOk.grow {t' : evaluation.table.Table} {root : Place} {ks : List Task}
    (h : TasksOk plan request t root ks) (hg : Grown t t') : TasksOk plan request t' root ks where
  each k hk := (h.each k hk).grow hg
  descending := by
    obtain ⟨more, hmore⟩ := hg.frames
    rw [← hmore]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) h.descending
    rw [keyAt_extend more (h.each a ha).valid, keyAt_extend more (h.each b hb).valid]
    exact hab
  root := h.root

/-- The current place has no frame made for it, unless its state has frames. -/
theorem current_fresh (hts : TasksOk plan request m.table root (tasks m k))
    (hnr : hasFrames k.state = false) : k.place ∉ pendingOf (tasks m k) := by
  intro hmem
  have hdesc := hts.descending
  simp only [tasks] at hdesc
  rw [List.pairwise_append] at hdesc
  rw [tasks, pendingOf_append] at hmem
  rcases List.mem_append.mp hmem with hm' | hm'
  · obtain ⟨x, hx, hkp⟩ := mem_pendingOf hm'
    have := hdesc.2.2 x hx k (by simp)
    rw [hkp] at this
    exact Key.Below.irrefl _ this
  · simp [pendingOf, hnr] at hm'

theorem pending_current (hnr : hasFrames k.state = false) :
    pendingOf (tasks m k) = pendingOf (suspended m.stack) := by
  rw [tasks, pendingOf_append]
  simp [pendingOf, hnr]

theorem no_entry (hok : TableIs plan request pending t) {pl : Place}
    (habs : Absent plan t pl) : ∀ e ∈ t.entries.val, e.place ≠ pl := by
  intro e he hep
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  obtain ⟨u, -, hu⟩ := hok.slot i _ (List.getElem?_eq_getElem hi)
  unfold Absent at habs
  rw [hep, habs] at hu
  simp at hu

/-- Ending the current place, in a table with frames made for it. -/
theorem ascend_grown (hs : Setting plan request owners) (hm : Running plan request root m k)
    (hnr : hasFrames k.state = false) {t1 : evaluation.table.Table}
    (hg : Grown m.table t1)
    (ht1 : TableIs plan request (k.place :: pendingOf (tasks m k)) t1) {node : Node}
    (hn : plan.program.terms.val[k.place.term.val]? = some node) {c : Conclusion}
    (hw : Wf (placesOf plan.program t1.frames.val) c.analysis)
    (hT : OutcomeIs plan.program t1.frames.val (keyAt plan.program t1.frames.val k.place)
      c.analysis.outcome node.ty)
    (hr : Ruled plan.program request t1.frames.val t1.entries.val k.place
      (reading c.analysis) c.reads.val node.term) :
    evaluation.machine.ascend plan.layout { m with table := t1 } k.place c ⦃ r =>
      Steps plan request root m k r ⦄ := by
  have hts1 : TasksOk plan request t1 root (tasks { m with table := t1 } k) := hm.tasks.grow hg
  have hasc := ascend_spec (m := { m with table := t1 }) (k := k) hs hm.depth hts1 ht1
    (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl rfl
      · exact .inr (pending_current hnr ▸ hx)) hn hw hT hr
  refine spec_mono hasc fun r hr => ⟨hr.ok, ?_, ?_, hg.frames.trans hr.frames,
    fun n hneed => hr.needs n (hneed.grow hg)⟩
  · have : taskWork plan { m with table := t1 } k = taskWork plan m k := by
      simp only [taskWork, hg.entries]
    rw [← this]
    exact hr.work
  · have := hr.entries
    simp only [hg.entries] at this
    exact this

/-- Going on with the current place, in a table with frames made for it. -/
theorem go_on (hs : Setting plan request owners) (hm : Running plan request root m k)
    (hnr : hasFrames k.state = false) {t1 : evaluation.table.Table}
    (hg : Grown m.table t1)
    (ht1 : TableIs plan request (k.place :: pendingOf (tasks m k)) t1) {node : Node}
    (hn : plan.program.terms.val[k.place.term.val]? = some node) {s : State}
    (hf : hasFrames s = true)
    (hst : StateOk plan.program request t1.frames.val t1.entries.val k.place node s) :
    Steps plan request root m k (.Going { m with table := t1 } ⟨k.place, s⟩) := by
  have hd := hm.depth
  have hroom := room hs hm.table hm.tasks.each hm.tasks.descending
  have hbound := TableOk.room hs hm.table
  rw [tasks_length, ← hd] at hroom
  have hts1 := hm.tasks.grow hg
  have hcok := hts1.each k (by simp [tasks])
  have hdesc := hts1.descending
  simp only [tasks] at hdesc
  rw [List.pairwise_append] at hdesc
  refine ⟨⟨hd, ?_, ?_, ?_, ?_⟩, ?_, ?_, hg.frames, fun n hneed => ?_⟩
  · refine ht1.pend ?_
    intro y hy
    have hy' : y = k.place ∨ y ∈ pendingOf (suspended m.stack) := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl rfl
      · exact .inr (pending_current hnr ▸ hy)
    simp only [tasks, pendingOf_append, List.mem_append]
    rcases hy' with rfl | hy'
    · exact .inr (by simp [pendingOf, hf])
    · exact .inl hy'
  · intro y hy
    simp only [tasks, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hts1.each y (by simp [tasks, hy])
    · exact ⟨hcok.valid, hcok.absent, node, hn, hst⟩
  · simp only [tasks]
    rw [List.pairwise_append]
    refine ⟨hdesc.1, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    exact hdesc.2.2 a ha k (by simp)
  · have hr := hm.tasks.root
    simp only [tasks] at hr ⊢
    cases hl : suspended m.stack with
    | nil => rw [hl] at hr; simpa using hr
    | cons a l => rw [hl] at hr; simpa using hr
  · simp only [work, taskWork, hg.entries, hnr, hf, Bool.false_eq_true, ite_false, ite_true]
    omega
  · simp only [tableOf, hg.entries]
    exact List.prefix_refl _
  · have hsame : placesIn { m with table := t1 } ⟨k.place, s⟩ = placesIn m k := by
      simp [placesIn, tasks]
    simp only [RunNeeds, hsame]
    exact hneed.grow hg

theorem instantiate_spec (hs : Setting plan request owners)
    (hm : Running plan request root m k) {frame : Frame}
    {node : Node} {scope : Scope}
    (hat : At plan request owners (pendingOf (tasks m k)) m.table k.place frame node scope)
    {application : Application} (ht : node.term = .Apply application)
    (hnr : hasFrames k.state = false) :
    evaluation.machine.instantiate plan request m k.place ⦃ r =>
      Steps plan request root m k r ⦄ := by
  have htab := hm.table
  have hts := hm.tasks
  have hcok := hts.each k (by simp [tasks])
  unfold evaluation.machine.instantiate
  have haa := application_at_spec (plan := plan) hat.nodeAt ht
  step with haa as ⟨a, ha⟩
  subst ha
  have hadd := add_application_spec hs htab hat.nodeAt ht hcok.valid (no_entry htab hcok.absent)
    (current_fresh hts hnr)
  step with hadd as ⟨t1, ht1, hg, i, caller, hi, hcaller, hinst⟩
  -- what the application gives
  obtain ⟨definition, k0, f, g, q1, q2, q3, q4, q5, q6, -⟩ := hinst.exists'
  have hty := hat.typed
  simp only [Typed, ht] at hty
  obtain ⟨⟨hl0, ds, hds, hmem⟩, -⟩ := hty
  obtain ⟨⟨hdsc, -⟩, -⟩ := premises_definition hs.premises q1
  have hgat : scopeAt plan.program g = some (.Definition a.definition) := by
    unfold scopeAt; rw [q6]; exact hdsc
  have hic : evaluation.machine.instance_conclusion t1 ⦃ c =>
      Wf (placesOf plan.program t1.frames.val) c.analysis ∧
      OutcomeIs plan.program t1.frames.val (keyAt plan.program t1.frames.val k.place)
        c.analysis.outcome node.ty ∧
      Ruled plan.program request t1.frames.val t1.entries.val k.place
        (reading c.analysis) c.reads.val node.term ⦄ := by
    unfold evaluation.machine.instance_conclusion
    step as ⟨j, hj⟩
    have hji : j = i := by scalar_tac
    subst hji
    have hu := settled_spec (placesOf plan.program t1.frames.val) (.Item (.Instance j))
    step with hu as ⟨x, hx, hxw, hxo⟩
    refine ⟨hxw, fun v hv => ?_, [], by simpa using Reads.nil _, fun α _ => ?_⟩
    · rw [hxo] at hv
      injection hv with hv
      subst hv
      exact .item hl0 (hds ▸ .instance' q4 hgat hmem)
    · rw [ht]
      obtain ⟨more, hmore⟩ := hg.frames
      refine ⟨caller, j, ?_, by rw [hx]; rfl, rfl, hinst⟩
      rw [← hmore]; exact get_extend more hcaller
  step with hic as ⟨c, hcw, hcT, hcr⟩
  exact ascend_grown hs hm hnr hg ht1 hat.nodeAt hcw hcT hcr

/-! ## The rows of a request value -/

theorem given_parameter_spec {e : Usize} {n : Node} {x : Usize}
    (hn : plan.program.terms.val[e.val]? = some n) (ht : n.term = .Given x) :
    evaluation.machine.given_parameter plan.program e ⦃ r => r = x ⦄ := by
  unfold evaluation.machine.given_parameter
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hn
  step as ⟨n', hn'⟩
  rw [he] at hn'
  subst hn'
  rw [ht]
  simp

theorem rows_definition_spec {φ : Usize} {inst : Frame} {d x d' : Usize} {definition : Definition}
    {parameter : Parameter} (h1 : t.frames.val[φ.val]? = some inst)
    (h2 : scopeAt plan.program inst = some (.Definition d))
    (h3 : plan.program.definitions.val[d.val]? = some definition)
    (h4 : definition.parameters.val[x.val]? = some parameter)
    (h5 : rowDefinition parameter.declared = some d') :
    evaluation.machine.rows_definition plan.program t φ x ⦃ r => r = d' ⦄ := by
  have hp : evaluation.steps.parameter_of (alloc.vec.Vec.deref plan.program.definitions) d x
      ⦃ r => r = parameter ⦄ := by
    unfold evaluation.steps.parameter_of
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h3
    have hl' : d.val < (alloc.vec.Vec.deref plan.program.definitions).val.length := by
      rw [deref_val]; exact hl
    step as ⟨def', hdef⟩
    simp only [deref_val] at hdef
    rw [he] at hdef
    subst hdef
    obtain ⟨hl2, he2⟩ := List.getElem?_eq_some_iff.mp h4
    step as ⟨pm, hpm⟩
    rw [hpm, he2]
  unfold evaluation.machine.rows_definition
  have hd := definition_at_spec (plan := plan) h1 h2
  step with hd as ⟨d1, hd1⟩
  subst hd1
  step with hp as ⟨pm, hpm⟩
  subst hpm
  step with row_definition_spec as ⟨o, ho⟩
  rw [h5] at ho
  subst ho
  simp

theorem request_rows_spec {frame : Frame} {x : Usize} {rows : alloc.vec.Vec Usize}
    (h : provided request frame x = some (.Rows rows)) :
    evaluation.machine.rows_of request frame x ⦃ r => r = rows ⦄ := by
  unfold provided at h
  unfold evaluation.machine.rows_of
  cases hp : frame.part with
  | none => rw [hp] at h; simp at h
  | some n =>
    rw [hp] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    obtain ⟨part, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, h3, rfl⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp h1
    simp only
    step as ⟨p, hpe⟩
    rw [he] at hpe
    subst hpe
    obtain ⟨hl2, he2⟩ := List.getElem?_eq_some_iff.mp h3
    step as ⟨o, ho⟩
    rw [he2] at ho
    subst ho
    simp [evaluation.machine.rows_in]

theorem rowsIn_provided {frame : Frame} {x n : Usize} {rows : alloc.vec.Vec Usize}
    (hn : frame.part = some n) (h : provided request frame x = some (.Rows rows)) :
    rowsIn request n.val x.val = rows.val := by
  unfold provided at h
  rw [hn] at h
  simp only [Option.bind_eq_bind, Option.bind_some] at h
  obtain ⟨part, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨o, h3, rfl⟩ := Option.bind_eq_some_iff.mp h2
  unfold rowsIn
  rw [h1]
  simp only
  rw [h3]

/-- A list of numbers, when there is one for every position. -/
theorem list_of {n : Nat} {P : Nat → Usize → Prop} (h : ∀ j, j < n → ∃ k, P j k) :
    ∃ ks : List Usize, ks.length = n ∧ ∀ (j : Nat) (k : Usize), ks[j]? = some k → P j k := by
  induction n with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ n ih =>
    obtain ⟨ks, h1, h2⟩ := ih fun j hj => h j (by omega)
    obtain ⟨k, hk⟩ := h n (by omega)
    refine ⟨ks ++ [k], by simp [h1], fun j k' hj => ?_⟩
    rcases get_one hj with hj | ⟨rfl, rfl⟩
    · exact h2 j k' hj
    · rw [h1]; exact hk

/-- The value of a parameter that is of rows is a list of a type with rows. -/
theorem rowDefinition_some {T : Ty} {d : Usize} (h : rowDefinition T = some d) :
    T.list ≠ none ∧ (T.base = .Row d ∨ ∃ ds, T.base = .Instance ds ∧ d ∈ ds.val) := by
  unfold rowDefinition at h
  split at h
  · rename_i hl hb
    obtain rfl := Option.some.inj h
    exact ⟨by rw [hl]; simp, .inl hb⟩
  · rename_i ds hl hb
    refine ⟨by rw [hl]; simp, .inr ⟨ds, hb, ?_⟩⟩
    split at h
    · rename_i d' hd'
      obtain rfl := Option.some.inj h
      rw [hd']; simp
    · simp at h
  · simp at h

theorem read_rows_spec (hs : Setting plan request owners)
    (hm : Running plan request root m k) {frame : Frame}
    {node : Node} {scope : Scope}
    (hat : At plan request owners (pendingOf (tasks m k)) m.table k.place frame node scope)
    (hstep : StepOk plan request m.table k.place node k.state .Rows)
    (hnr : hasFrames k.state = false) :
    evaluation.machine.read_rows plan request m k.place ⦃ r =>
      Steps plan request root m k r ⦄ := by
  obtain ⟨x, d, caller, definition, parameter, n, d', rows, ht, e1, e2, e3, e4, e5, e6, e7, e8,
    e9⟩ := hstep
  have htab := hm.table
  have hts := hm.tasks
  have hcok := hts.each k (by simp [tasks])
  rw [hat.frameAt] at e1
  obtain rfl := Option.some.inj e1
  -- the frame is the frame of its instance
  have hscope : scope = .Definition d := by
    have := hat.frameOk.atScope
    rw [e2] at this
    exact (Option.some.inj this).symm
  have hown := hat.frameOk.own d hscope
  -- the definition of the rows
  obtain ⟨-, -, ⟨hpt, -⟩⟩ := premises_definition hs.premises e3
  obtain ⟨-, -, -, hcallee, -⟩ := hpt parameter (List.mem_of_getElem? e4)
  obtain ⟨callee, hc, -⟩ := hcallee d' e6
  obtain ⟨⟨hcs, -⟩, -⟩ := premises_definition hs.premises hc
  -- the type
  have hty := hat.typed
  simp only [Typed, ht] at hty
  obtain ⟨scope', parameter', hsc', hpar', hsub⟩ := hty
  have hpp : parameter' = parameter := by
    rw [hat.scopeIs, hscope] at hsc'
    obtain rfl := Option.some.inj hsc'
    simp only [scopeParameter, e3] at hpar'
    simpa [e4] using hpar'.symm
  subst hpp
  obtain ⟨hlist, hbase⟩ := rowDefinition_some e6
  unfold evaluation.machine.read_rows
  step with given_parameter_spec hat.nodeAt ht as ⟨x', hx'⟩
  subst hx'
  step with rows_definition_spec (plan := plan) hat.frameAt e2 e3 e4 e6 as ⟨d1, hd1⟩
  subst hd1
  obtain ⟨hfl, hfe⟩ := List.getElem?_eq_some_iff.mp hat.frameAt
  step as ⟨f, hf⟩
  rw [hfe] at hf
  subst hf
  step with request_rows_spec e8 as ⟨rows', hrows'⟩
  subst hrows'
  have hra : RowsAt plan request m.table k.place f d1
      (alloc.vec.Vec.deref rows').val := by
    rw [deref_val]
    exact ⟨hat.frameAt, d, definition, x'.val, parameter', n, e2, e3, e4, e5, e6, e7,
      rowsIn_provided e7 e8⟩
  have hadd := add_rows_spec hs htab hra (current_fresh hts hnr) (no_entry htab hcok.absent) hc
  step with hadd as ⟨t1, ht1, hg, hlen, hrows⟩
  rw [deref_val] at hlen hrows
  obtain ⟨more, hmore⟩ := hg.frames
  have hframe1 : t1.frames.val[k.place.frame.val]? = some f := by
    rw [← hmore]; exact get_extend more hat.frameAt
  have hcap := t1.frames.property
  have hrc : evaluation.machine.rows_conclusion (alloc.vec.Vec.len m.table.frames)
      (alloc.vec.Vec.len rows') ⦃ c =>
      Wf (placesOf plan.program t1.frames.val) c.analysis ∧
      OutcomeIs plan.program t1.frames.val (keyAt plan.program t1.frames.val k.place)
        c.analysis.outcome node.ty ∧
      Ruled plan.program request t1.frames.val t1.entries.val k.place
        (reading c.analysis) c.reads.val node.term ⦄ := by
    unfold evaluation.machine.rows_conclusion
    have hre := row_elements_spec (alloc.vec.Vec.len m.table.frames) (alloc.vec.Vec.len rows')
      (by simp only [alloc.vec.Vec.len_val]; scalar_tac)
    step with hre as ⟨v, hvl, hv⟩
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hvl hv
    have hu := settled_spec (placesOf plan.program t1.frames.val) (.List v)
    step with hu as ⟨a, ha, haw, hao⟩
    obtain ⟨is, his, hisv⟩ := list_of hv
    have hare := hrows is his fun j i hi => (hisv j i hi).1
    have hvis : v.val = is.map fun i => .Ready (.Instance i) := by
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_map]
      cases hj : is[j]? with
      | none =>
        rw [List.getElem?_eq_none_iff] at hj
        rw [List.getElem?_eq_none (by omega)]
        rfl
      | some i => rw [(hisv j i hj).2]; rfl
    refine ⟨haw, fun w hw => ?_, [], by simpa using Reads.nil _, fun α _ => ?_⟩
    · rw [hao] at hw
      injection hw with hw
      subst hw
      refine ValueIs.subtype (.list hlist ?_ ?_) hsub
      · rw [hvl]; exact e9
      · intro e he
        rw [hvis, List.mem_map] at he
        obtain ⟨i, hi, rfl⟩ := he
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hi
        have hjl : j < rows'.val.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1
          omega
        obtain ⟨u, rfl⟩ := exists_index rows' hjl
        obtain ⟨definition', k0, f1, g1, q1, q2, q3, q4, q5, q6, -, -, -, q10, -⟩ :=
          (hare.2 u i _ hj (List.getElem?_eq_getElem hjl)).exists'
        rw [hc] at q1
        obtain rfl := Option.some.inj q1
        have hgat : scopeAt plan.program g1 = some (.Definition d1) := by
          unfold scopeAt; rw [q6]; exact hcs
        refine .ready ?_
        rcases hbase with hb | ⟨ds, hb, hmem⟩
        · rw [hb]
          have hki : (keyAt plan.program t1.frames.val k.place).inst =
              k.place.frame.val := by
            rw [keyAt_eq hframe1]
            exact hown
          exact .row q4 hgat q10 hki.symm
        · rw [hb]
          exact .instance' q4 hgat hmem
    · rw [ht]
      refine ⟨f, definition, parameter', hframe1, definitionAt_of hframe1 e2 e3, e4, ?_⟩
      rw [e8]
      refine ⟨rfl, d1, is, e6, hare, ?_⟩
      rw [ha]
      simp only [val, hvis, List.map_map]
      rfl
  step with hrc as ⟨c, hcw, hcT, hcr⟩
  exact ascend_grown hs hm hnr hg ht1 hat.nodeAt hcw hcT hcr

theorem check_value_spec (hs : Setting plan request owners)
    (hm : Running plan request root m k) {frame : Frame}
    {node : Node} {scope : Scope}
    (hat : At plan request owners (pendingOf (tasks m k)) m.table k.place frame node scope)
    {sc : Usize} {v : Value}
    (hstep : StepOk plan request m.table k.place node k.state (.Refine sc v))
    :
    evaluation.machine.check_value plan m k.place sc v ⦃ r =>
      Steps plan request root m k r ⦄ := by
  obtain ⟨hnr, x, d, fr, definition, parameter, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hstep
  subst e7
  have htab := hm.table
  have hts := hm.tasks
  have hcok := hts.each k (by simp [tasks])
  unfold evaluation.machine.check_value
  have hadd := add_predicates_spec hs htab e2 e3 e4 e5 e6 v e9 (no_entry htab hcok.absent)
    (current_fresh hts hnr) (e10 _ htab.agree)
  step with hadd as ⟨t1, ht1, hg, k, hk, hpred⟩
  step as ⟨j, hj⟩
  have hjk : j = k := by scalar_tac
  subst hjk
  have hno := no_operands_spec .Checks t1.entries.val
    (parameter.predicates.val.map fun c => (⟨j, c.condition⟩ : Place))
  step with hno as ⟨w, hw⟩
  obtain ⟨more, hmore⟩ := hg.frames
  refine go_on hs hm hnr hg ht1 hat.nodeAt rfl ?_
  refine ⟨x, e1, ⟨fr, definition, parameter, val v, ?_, ?_, e5, e8, ?_, hpred, hw⟩⟩
  · rw [← hmore]; exact get_extend more e2
  · rw [← hmore]; exact definitionAt_extend more (definitionAt_of e2 e3 e4)
  · intro α hα
    rw [hg.entries] at hα
    exact e10 α hα

/-! ## The elements of a list -/

theorem begin_elements_spec (hs : Setting plan request owners)
    (hm : Running plan request root m k) {frame : Frame}
    {node : Node} {scope : Scope}
    (hat : At plan request owners (pendingOf (tasks m k)) m.table k.place frame node scope)
    {sc : Usize} {es : alloc.vec.Vec Element}
    (hstep : StepOk plan request m.table k.place node k.state (.Elements sc es))
    :
    evaluation.machine.begin_elements plan m k.place sc
      (alloc.vec.Vec.deref es) ⦃ r =>
      Steps plan request root m k r ⦄ := by
  obtain ⟨hnr, caller, each, list, rfl, hea, hlist⟩ := hstep
  have htab := hm.table
  have hts := hm.tasks
  have hcok := hts.each k (by simp [tasks])
  unfold evaluation.machine.begin_elements
  have hadd := add_elements_spec (es := alloc.vec.Vec.deref es) hs htab
    (by rw [deref_val]; exact hea) (current_fresh hts hnr) (no_entry htab hcok.absent)
    (by rw [deref_val]; exact hlist _ htab.agree)
  step with hadd as ⟨t1, ht1, hg, hlen, hels⟩
  rw [deref_val] at hlen hels
  step with elements_from_spec plan.program t1.frames.val t1.entries.val
    (alloc.vec.Vec.len m.table.frames) as ⟨s, hs1, hs2, hs3, hs4, hs5⟩
  obtain ⟨ks, hk1, hk2⟩ := list_of (n := es.val.length)
    (P := fun j k => k.val = m.table.frames.val.length + j)
    fun j hj => exists_index t1.frames (by omega)
  have hframes : hasFrames (.Elements s) = true := by
    have hpos := (List.getElem?_eq_some_iff.mp hat.frameAt).1
    simp only [hasFrames, hs1, decide_eq_true_iff, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
    omega
  refine go_on hs hm hnr hg ht1 hat.nodeAt hframes
    ⟨each, es.val.map element, ks, hea.term, ?_, hels ks hk1 hk2, ?_, ?_⟩
  · intro α hα
    rw [hg.entries] at hα
    exact hlist α hα
  · intro n hn
    rw [List.length_map] at hn
    refine ⟨hk1.trans hn.symm, fun j hj => ?_⟩
    have hjl : j < ks.length := by omega
    refine ⟨ks[j], List.getElem?_eq_getElem hjl, ?_⟩
    rw [hs1, hk2 j _ (List.getElem?_eq_getElem hjl)]
    simp
  · cases each.operator
    case Map => exact hs2
    case Find y => exact ⟨hs4, hs5 _ _ _ _⟩
    all_goals exact hs3 _ _

theorem advance_spec (hs : Setting plan request owners)
    (hm : Running plan request root m k) :
    evaluation.machine.advance plan request m k ⦃ r => Steps plan request root m k r ⦄ := by
  have htab := hm.table
  have hts := hm.tasks
  have hcok := hts.each k (by simp [tasks])
  obtain ⟨frame, node, scope, hat⟩ := at_place hs htab hcok.valid
  obtain ⟨node', hn', hst⟩ := hcok.state
  rw [hat.nodeAt] at hn'
  have hnn := Option.some.inj hn'
  subst hnn
  unfold evaluation.machine.advance
  have hstep := step_spec hat hst
  step with hstep as ⟨next, hnext⟩
  cases next with
  | Need pl s => exact descend_spec hs hm hat.nodeAt hnext
  | Done c =>
    obtain ⟨h1, h2, h3⟩ := hnext
    refine ascend_spec hs hm.depth hts htab ?_ hat.nodeAt h1 h2 h3
    intro x hx
    rw [tasks, pendingOf_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inr hx
    · obtain ⟨k, hk, hkp⟩ := mem_pendingOf hx
      rw [List.mem_singleton.mp hk] at hkp
      exact .inl hkp.symm
  | Instance =>
    obtain ⟨application, ha⟩ := hnext
    exact instantiate_spec hs hm hat ha
      (not_framed hst (by simp [ha]) (by simp [ha]))
  | Rows =>
    have hnext' := hnext
    obtain ⟨x, -, -, -, -, -, -, -, ha, -⟩ := hnext'
    exact read_rows_spec hs hm hat hnext (not_framed hst (by simp [ha]) (by simp [ha]))
  | Refine sc v => exact check_value_spec hs hm hat hnext
  | Elements sc es => exact begin_elements_spec hs hm hat hnext

theorem advance_run_spec (hs : Setting plan request owners) (hm : Running plan request root m k) :
    evaluation.machine.advance_run plan request (.Going m k) ⦃ r => Steps plan request root m k r ⦄ :=
  advance_spec hs hm

/-- Evaluating a place that has no entry gives it the last one. -/
theorem run_spec (hs : Setting plan request owners) (hok : TableIs plan request [] t)
    {pl : Place} (hv : Valid plan.program t.frames.val pl) (hab : Absent plan t pl) :
    evaluation.machine.run plan request t pl ⦃ r => TableIs plan request [] r ∧
      (r.entries.val.getLast?).map (·.place) = some pl ∧
      t.entries.val <+: r.entries.val ∧ t.frames.val <+: r.frames.val ∧
      ∀ i, t.entries.val.length ≤ i → i + 1 < r.entries.val.length →
        ReadLater r.entries.val i ⦄ := by
  unfold evaluation.machine.run
  step as ⟨k, hk1, hk2⟩
  have hloop : evaluation.machine.run_loop plan request
      (.Going ⟨t, .Empty, 0#usize⟩ k) ⦃ r => ∃ t', r = .Done t' ∧ TableIs plan request [] t' ∧
        (t'.entries.val.getLast?).map (·.place) = some pl ∧
        t.entries.val <+: t'.entries.val ∧ t.frames.val <+: t'.frames.val ∧
        ∀ i, t.entries.val.length ≤ i → i + 1 < t'.entries.val.length →
          ReadLater t'.entries.val i ⦄ := by
    unfold evaluation.machine.run_loop
    apply loop.spec_decr_nat (measure := fun (r : Run) => work plan r)
      (inv := fun r => RunOk plan request pl r ∧ t.entries.val <+: (tableOf r).entries.val ∧
        t.frames.val <+: (tableOf r).frames.val ∧ RunNeeds plan request t.entries.val.length r)
    · rintro r ⟨hr, hpre, hfpre, hneed⟩
      unfold evaluation.machine.run_loop.body
      cases r with
      | Going m k =>
        simp only [evaluation.machine.is_going, Std.bind_ok, ite_true]
        have ha := advance_run_spec hs hr
        step with ha as ⟨r', hr'⟩
        exact ⟨hr'.ok, hpre.trans hr'.entries, hfpre.trans hr'.frames, hr'.needs _ hneed, hr'.work⟩
      | Done t' =>
        simp only [evaluation.machine.is_going, Std.bind_ok, Bool.false_eq_true, ite_false, spec_ok]
        exact ⟨t', rfl, hr.1, hr.2, hpre, hfpre, hneed⟩
    · obtain ⟨f, n, hf, hn, hsc⟩ := hv
      refine ⟨⟨by simp [suspended], ?_, ?_, by simp [tasks, suspended], by simp [tasks, suspended, hk1]⟩,
        List.prefix_refl _, List.prefix_refl _, ?_, fun i e hi he => ?_⟩
      · have : pendingOf (tasks ⟨t, .Empty, 0#usize⟩ k) = [] := by
          simp [tasks, suspended, pendingOf, hk2, hasFrames]
        rw [this]; exact hok
      · intro x hx
        simp only [tasks, suspended, List.nil_append, List.mem_singleton] at hx
        subst hx
        refine ⟨by rw [hk1]; exact ⟨f, n, hf, hn, hsc⟩, by rw [hk1]; exact hab, n,
          by rw [hk1]; exact hn, by rw [hk2]; trivial⟩
      · simp [placesIn, tasks, suspended]
      · have := (List.getElem?_eq_some_iff.mp he).1
        simp only at this
        omega
  step with hloop as ⟨r, t', hr, h1, h2, h3, h4, h5⟩
  subst hr
  unfold evaluation.machine.table_of
  rw [spec_ok]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The entries that evaluating a place makes are its own and those read by a later one. -/
theorem evaluate_spec (hs : Setting plan request owners) (hok : TableIs plan request [] t)
    {pl : Place} (hv : Valid plan.program t.frames.val pl) :
    evaluation.machine.evaluate plan request t pl ⦃ r => TableIs plan request [] r.table ∧
      (∃ e, r.table.entries.val[r.entry.val]? = some e ∧ e.place = pl) ∧
      t.entries.val <+: r.table.entries.val ∧ t.frames.val <+: r.table.frames.val ∧
      ∀ i, t.entries.val.length ≤ i → i < r.table.entries.val.length → i = r.entry.val ∨
        ReadLater r.table.entries.val i ⦄ := by
  unfold evaluation.machine.evaluate
  have hfind := find_spec hs hok hv
  step with hfind as ⟨o, ho⟩
  cases o with
  | some u =>
    simp only [spec_ok]
    exact ⟨hok, ho, List.prefix_refl _, List.prefix_refl _, fun i h1 h2 => by omega⟩
  | none =>
    simp only
    have hr := run_spec hs hok hv ho
    step with hr as ⟨t', ht', hl, hpre, hfpre, hneed⟩
    have hne : t'.entries.val ≠ [] := by
      intro h; rw [h] at hl; simp at hl
    have hlen : 0 < t'.entries.val.length := List.length_pos_iff.mpr hne
    step as ⟨i, hi⟩
    have hiv : i.val = t'.entries.val.length - 1 := by scalar_tac
    refine ⟨ht', ?_, hpre, hfpre, fun j h1 h2 => ?_⟩
    · rw [List.getLast?_eq_getElem?] at hl
      rw [hiv]
      obtain ⟨e, he, hep⟩ := Option.map_eq_some_iff.mp hl
      exact ⟨e, he, hep⟩
    · rcases Nat.lt_or_ge (j + 1) t'.entries.val.length with hlt | hge
      · exact .inr (hneed j h1 hlt)
      · exact .inl (by omega)

/-- The answer after some of the results. -/
structure AnsweringOk (plan : Plan) (request : Request)
    (definition : Definition) (n : Nat) (a : Answering) : Prop where
  table : TableIs plan request [] a.table
  length : a.outlets.val.length = n
  outlets : ∀ (i : Nat) (o : Outlet), i < n → definition.outlets.val[i]? = some o →
    ∃ u : Usize, a.outlets.val[i]? = some u ∧
      (a.table.entries.val[u.val]?).map (·.place) = some (⟨2#usize, o.body⟩ : Place)
  /-- Nothing is evaluated that is not needed. -/
  needed : ∀ i < a.table.entries.val.length,
    (∃ u ∈ a.outlets.val, u.val = i) ∨ ReadLater a.table.entries.val i

theorem answer_outlet_spec (hs : Setting plan request owners) {definition : Definition}
    (hd : plan.program.definitions.val[plan.program.root.val]? = some definition)
    (i : Usize) (hi : i.val < definition.outlets.val.length) (a : Answering)
    (ha : AnsweringOk plan request definition i.val a) :
    evaluation.answer_outlet plan request i a ⦃ r =>
      AnsweringOk plan request definition (i.val + 1) r ⦄ := by
  unfold evaluation.answer_outlet
  obtain ⟨hdl, hde⟩ := List.getElem?_eq_some_iff.mp hd
  step as ⟨def', hdef⟩
  rw [hde] at hdef
  subst hdef
  step as ⟨o, ho⟩
  have hmem : o ∈ def'.outlets.val := ho ▸ List.getElem_mem hi
  -- the place of the result
  obtain ⟨⟨-, -, -, -, -, -, hos, -⟩, -, -⟩ := premises_definition hs.premises hd
  obtain ⟨n, hn, hns⟩ := hos o hmem
  obtain ⟨def'', k, f, g, q1, q2, q3, q4, q5, q6, -⟩ := ha.table.made.root.instance'.exists'
  rw [hd] at q1
  have e1 := Option.some.inj q1
  subst e1
  have hv : Valid plan.program a.table.frames.val ⟨2#usize, o.body⟩ :=
    ⟨g, n, q4, hn, q6.trans hns.1.symm⟩
  have he := evaluate_spec hs ha.table hv
  step with he as ⟨r, hr, e, hee, hep, hpre, _, hnew⟩
  have hcap := def'.outlets.property
  have hlen := ha.length
  have : a.outlets.length < Usize.max := by scalar_tac
  step as ⟨v, hv'⟩
  refine ⟨hr, by simp [hv', hlen], fun j o' hj ho' => ?_, fun j hj => ?_⟩
  on_goal 2 =>
    simp only [hv']
    rcases Nat.lt_or_ge j a.table.entries.val.length with hl | hl
    · rcases ha.needed j hl with ⟨u, hu, huj⟩ | hl'
      · exact .inl ⟨u, List.mem_append_left _ hu, huj⟩
      · obtain ⟨more, hmore⟩ := hpre
        rw [← hmore]
        exact .inr (hl'.extend more)
    · rcases hnew j hl hj with rfl | hl'
      · exact .inl ⟨r.entry, by simp, rfl⟩
      · exact .inr hl'
  simp only [hv']
  rcases Nat.lt_or_ge j i.val with hl | hl
  · obtain ⟨u, hu, hu'⟩ := ha.outlets j o' hl ho'
    refine ⟨u, get_extend _ hu, ?_⟩
    obtain ⟨e', hee', hep'⟩ := Option.map_eq_some_iff.mp hu'
    obtain ⟨more, hmore⟩ := hpre
    rw [← hmore, get_extend more hee']
    simpa using hep'
  · have hji : j = i.val := by omega
    subst hji
    refine ⟨r.entry, by rw [List.getElem?_append_right (by omega), hlen]; simp, ?_⟩
    rw [List.getElem?_eq_getElem hi, ← ho] at ho'
    rw [hee, ← Option.some.inj ho']
    simpa using hep

theorem eval_table (hs : Setting plan request owners) :
    evaluation.eval ⟨plan, request⟩ ⦃ answer => ∃ a definition,
      plan.program.definitions.val[plan.program.root.val]? = some definition ∧
      AnsweringOk plan request definition definition.outlets.val.length a ∧
      answer = ⟨a.table.frames, a.table.entries, a.outlets⟩ ⦄ := by
  unfold evaluation.eval
  have hrt := root_table_spec hs
  step with hrt as ⟨t0, ht0, he0⟩
  obtain ⟨-, -, -, hroot, -⟩ := (premises_root hs.premises).1
  obtain ⟨definition, hd⟩ : ∃ definition,
      plan.program.definitions.val[plan.program.root.val]? = some definition :=
    ⟨_, List.getElem?_eq_getElem hroot⟩
  have hao : evaluation.answer_outlets plan request t0 ⦃ r =>
      AnsweringOk plan request definition definition.outlets.val.length r ⦄ := by
    unfold evaluation.answer_outlets evaluation.answer_outlets_loop
    apply loop.spec_decr_nat
      (measure := fun (q : Answering × Usize) => definition.outlets.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ definition.outlets.val.length ∧
        AnsweringOk plan request definition q.2.val q.1)
    · rintro ⟨a, i⟩ ⟨hi, ha⟩
      unfold evaluation.answer_outlets_loop.body
      simp only at hi ha ⊢
      obtain ⟨hdl, hde⟩ := List.getElem?_eq_some_iff.mp hd
      step as ⟨def', hdef⟩
      rw [hde] at hdef
      subst hdef
      split_ifs with hc
      · have hi' : i.val < def'.outlets.val.length := by scalar_tac
        have h := answer_outlet_spec hs hd i hi' a ha
        step with h as ⟨a', ha'⟩
        step as ⟨i', hi''⟩
        rw [hi'']
        exact ⟨by scalar_tac, ha', by scalar_tac⟩
      · have : i.val = def'.outlets.val.length := by scalar_tac
        simpa [this] using ha
    · exact ⟨by simp, ht0, by simp, by simp, by simp [he0]⟩
  step with hao as ⟨a, ha⟩
  exact ⟨a, definition, hd, ha, rfl⟩

/-- A table without pending places is an answer, with any results that are theirs. -/
theorem TableOk.isAnswer (hok : TableIs plan request [] t) {outlets : alloc.vec.Vec Usize}
    (ho : ∀ d, plan.program.definitions.val[plan.program.root.val]? = some d →
      outlets.val.length = d.outlets.val.length ∧
      ∀ (i : Nat) (o : Outlet), d.outlets.val[i]? = some o → ∃ u : Usize,
        outlets.val[i]? = some u ∧
        (t.entries.val[u.val]?).map (·.place) = some (⟨2#usize, o.body⟩ : Place)) :
    IsAnswer plan.program request ⟨t.frames, t.entries, outlets⟩ := by
  refine ⟨hok.made.root, ?_, ?_, ?_, ho⟩
  · rw [List.nodup_iff_injective_get]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [List.length_map] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map] at hij
    simpa using TableOk.unique hok (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hij
  · exact fun i h r hr => hok.before i _ (List.getElem?_eq_getElem h) r hr
  · intro e he
    obtain ⟨node, hn, places, hrd, hα⟩ := hok.ruled e he
    obtain ⟨f, n, hf, hn', hsc⟩ := hok.valid e he
    rw [hn] at hn'
    have := Option.some.inj hn'
    subst this
    exact ⟨node, f, hn, hf, hsc, places, hrd, hα _ hok.agree⟩

theorem eval_spec (hs : Setting plan request owners) :
    evaluation.eval ⟨plan, request⟩ ⦃ answer => IsAnswer plan.program request answer ∧
      answer.entries.val.length ≤ plan.bound.val ⦄ := by
  refine spec_mono (eval_table hs) ?_
  rintro answer ⟨a, definition, hd, ha, rfl⟩
  have hok := ha.table
  refine ⟨hok.isAnswer fun d' hd' => ?_, ?_⟩
  · rw [hd] at hd'
    have := Option.some.inj hd'
    subst this
    refine ⟨ha.length, fun i o ho => ?_⟩
    exact ha.outlets i o (List.getElem?_eq_some_iff.mp ho).1 ho
  · have h1 := room (ks := []) hs hok (by simp) (by simp)
    have h2 := TableOk.room hs hok
    simp only [List.length_nil] at h1
    change a.table.entries.val.length ≤ _
    omega

end Lemma.Proofs
