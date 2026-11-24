import LemmaVerified.Answers

/-! What the frames for predicates and for elements are made of, in an answer of `eval`: the value
of an entry before every entry in the frame (`CORE.md` 7.1). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables evaluation Rules

/-! ## The invariant -/

/-- The entry at the index is before every entry in the frame. -/
def Precedes (entries : List Entry) (n k : Nat) : Prop :=
  ∀ (m : Nat) (e : Entry), entries[m]? = some e → e.place.frame.val = k → n < m

/-- The entry at the index is of the place, with the value, and before every entry in the frame. -/
structure Feeds (entries : List Entry) (k n : Nat) (pl : Place) (v : Val) : Prop where
  entry : ∃ e, entries[n]? = some e ∧ e.place = pl ∧ out e.analysis.outcome = .value v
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
    (∀ α, (Rules.raw p request α frame parameter pl x).reads = [(s, true)]) ∧
    Feeds entries k.val n s v ∧ IsPredicate frames k pl parameter.scope v

/-- What a frame is made of. -/
structure FrameBorn (p : Program) (request : Request) (frames : List Frame) (entries : List Entry)
    (k : Usize) (frame : Frame) : Prop where
  element : ∀ pl j, frame.origin = .Element pl j → ElementBorn p frames entries k pl j
  predicate : ∀ pl, frame.origin = .Predicate pl → PredicateBorn p request frames entries k pl

/-- What every frame is made of. -/
def Born (p : Program) (request : Request) (frames : List Frame) (entries : List Entry) : Prop :=
  ∀ (k : Usize) frame, frames[k.val]? = some frame → FrameBorn p request frames entries k frame

section

variable {p : Program} {request : Request} {frames : List Frame} {entries : List Entry}

theorem Feeds.grow {k n : Nat} {pl : Place} {v : Val} (more : List Entry)
    (h : Feeds entries k n pl v) : Feeds (entries ++ more) k n pl v := by
  obtain ⟨e, he, hp, hv⟩ := h.entry
  refine ⟨⟨e, get_extend more he, hp, hv⟩, fun m e' he' hk => ?_⟩
  rcases Nat.lt_or_ge m entries.length with hl | hl
  · rw [List.getElem?_append_left hl] at he'
    exact h.before m e' he' hk
  · have := (List.getElem?_eq_some_iff.mp he).1
    omega

theorem FrameBorn.grow {k : Usize} {frame : Frame} (moreFrames : List Frame) (more : List Entry)
    (h : FrameBorn p request frames entries k frame) :
    FrameBorn p request (frames ++ moreFrames) (entries ++ more) k frame where
  element pl j ho := by
    obtain ⟨node, each, n, es, x, h1, h2, h3, h4, h5⟩ := h.element pl j ho
    exact ⟨node, each, n, es, x, h1, h2, h3.grow more, h4, element_extend moreFrames h5⟩
  predicate pl ho := by
    obtain ⟨f, d, D, x, P, s, n, v, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.predicate pl ho
    exact ⟨f, d, D, x, P, s, n, v, get_extend moreFrames h1, h2, h3, h4, h5, h6, h7.grow more,
      predicate_extend moreFrames h8⟩

/-- More frames and more entries. -/
theorem Born.grow (h : Born p request frames entries) {frames' : List Frame}
    {entries' : List Entry} (hf : frames <+: frames') (he : entries <+: entries')
    (hnew : ∀ (k : Usize) frame, frames'[k.val]? = some frame → frames.length ≤ k.val →
      FrameBorn p request frames' entries' k frame) : Born p request frames' entries' := by
  intro k frame hk
  rcases Nat.lt_or_ge k.val frames.length with hl | hl
  · obtain ⟨moreFrames, rfl⟩ := hf
    obtain ⟨more, rfl⟩ := he
    rw [List.getElem?_append_left hl] at hk
    exact (h k frame hk).grow moreFrames more
  · exact hnew k frame hk hl

theorem FrameBorn.other {k : Usize} {frame : Frame} (he : ∀ pl j, frame.origin ≠ .Element pl j)
    (hp : ∀ pl, frame.origin ≠ .Predicate pl) : FrameBorn p request frames entries k frame :=
  ⟨fun pl j h => absurd h (he pl j), fun pl h => absurd h (hp pl)⟩

/-- No entry is in a frame that is not there. -/
theorem precedes_new {n : Nat} {k : Nat} (hv : ∀ e ∈ entries, e.place.frame.val < frames.length)
    (hk : frames.length ≤ k) : Precedes entries n k := by
  intro m e he hek
  have := hv e (List.mem_of_getElem? he)
  omega

end

/-! ## The functions that make frames and entries -/

theorem bind_result {α β : Type} {x : Result α} {f : α → Result β} {r : β}
    (h : Bind.bind x f = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k =>
    have := congrArg Result.match h
    simp at this
  | div =>
    have := congrArg Result.match h
    simp at this

theorem spec_both {α : Type} {x : Result α} {P Q : α → Prop} (hP : x ⦃ r => P r ⦄)
    (hQ : ∀ r, x = ok r → Q r) : x ⦃ r => P r ∧ Q r ⦄ := by
  obtain ⟨r, hr, hp⟩ := spec_imp_exists hP
  rw [hr, spec_ok]
  exact ⟨hp, hQ r hr⟩

theorem descend_table {bound : Usize} {m r : Machine} {task : Task} {pl : Place}
    (h : evaluation.descend bound m task pl = ok r) : r.table = m.table := by
  unfold evaluation.descend at h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  simp only [ok.injEq] at h
  rw [← h]

theorem ascend_frames {layout : Layout} {m r : Machine} {pl : Place} {c : Conclusion}
    (h : evaluation.ascend layout m pl c = ok r) : r.table.frames = m.table.frames := by
  unfold evaluation.ascend at h
  obtain ⟨t, ht, h⟩ := bind_result h
  have htf : t.frames = m.table.frames := by
    unfold evaluation.finish at ht
    obtain ⟨_, -, ht⟩ := bind_result ht
    obtain ⟨_, -, ht⟩ := bind_result ht
    obtain ⟨_, -, ht⟩ := bind_result ht
    simp only [ok.injEq] at ht
    rw [← ht]
  split at h
  · simp only [ok.injEq] at h
    rw [← h]
    exact htf
  · obtain ⟨_, -, h⟩ := bind_result h
    obtain ⟨_, -, h⟩ := bind_result h
    obtain ⟨_, -, h⟩ := bind_result h
    change ok _ = ok r at h
    simp only [ok.injEq] at h
    rw [← h]
    exact htf

theorem add_frame_frames {plan : Plan} {t r : tables.Table} {frame : Frame}
    (h : frames.add_frame plan t frame = ok r) : ∃ f : Frame, r.frames.val = t.frames.val ++ [f] ∧
      f.origin = frame.origin := by
  unfold frames.add_frame at h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨v, hv, h⟩ := bind_result h
  simp only [ok.injEq] at h
  rw [← h]
  unfold alloc.vec.Vec.push at hv
  simp only at hv
  split at hv
  · simp only [ok.injEq] at hv
    rw [← hv]
    exact ⟨{ frame with base := alloc.vec.Vec.len t.slots }, by simp, rfl⟩
  · have := congrArg Result.match hv
    simp at this

theorem add_instance_frames {plan : Plan} {t r : tables.Table} {d : Usize} {making : frames.Making}
    {implicits : alloc.vec.Vec Binding} {part : Option Usize}
    (h : frames.add_instance plan t d making implicits part = ok r) : ∃ f g : Frame,
      r.frames.val = t.frames.val ++ [f, g] ∧ f.origin = making.origin ∧
      g.origin = making.origin := by
  unfold frames.add_instance at h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨t1, h1, h⟩ := bind_result h
  obtain ⟨f, hf, hfo⟩ := add_frame_frames h1
  obtain ⟨g, hg, hgo⟩ := add_frame_frames h
  exact ⟨f, g, by rw [hg, hf, List.append_assoc]; rfl, hfo, hgo⟩

theorem add_predicates_frames {plan : Plan} {t r : tables.Table} {pl : Place} {scope : Usize}
    {v : Value} (h : frames.add_predicates plan t pl scope v = ok r) :
    r.frames.val.length = t.frames.val.length + 1 := by
  unfold frames.add_predicates at h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨f, hf, -⟩ := add_frame_frames h
  rw [hf]
  simp

theorem add_application_frames {plan : Plan} {request : Request} {t r : tables.Table} {pl : Place}
    {application : Application}
    (h : frames.add_application plan request t pl application = ok r) : ∃ f g : Frame,
      r.frames.val = t.frames.val ++ [f, g] ∧ f.origin = .Application pl ∧
      g.origin = .Application pl := by
  unfold frames.add_application at h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  obtain ⟨_, -, h⟩ := bind_result h
  exact add_instance_frames h

/-! ## The machine -/

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {m r : Machine}
  {root : Place}

/-- A place with a value has an entry. -/
theorem analysisAt_value {entries : List Entry} {pl : Place} {v : Val}
    (h : (analysisAt entries pl).outcome = .value v) : ∃ e ∈ entries, e.place = pl ∧
      out e.analysis.outcome = .value v := by
  unfold analysisAt at h
  split at h
  · rename_i e he
    exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, h⟩
  · simp [fixed] at h

/-- What a parameter is before its predicates is the analysis of one place. -/
theorem raw_place (p : Program) (request : Request) (frame : Frame) (parameter : Parameter)
    (place : Place) (x : Usize) : ∃ s, ∀ α,
      (Rules.raw p request α frame parameter place x).reading = α s ∧
      (Rules.raw p request α frame parameter place x).reads = [(s, true)] := by
  unfold Rules.raw
  cases argumentPlace p frame place.frame x with
  | some a => exact ⟨a, fun α => ⟨rfl, rfl⟩⟩
  | none =>
    cases provided request frame x with
    | some g => exact ⟨_, fun α => ⟨rfl, rfl⟩⟩
    | none =>
      cases parameter.default with
      | some t => exact ⟨_, fun α => ⟨rfl, rfl⟩⟩
      | none => exact ⟨_, fun α => ⟨rfl, rfl⟩⟩

theorem TableOk.frame_lt {pending : List Place} {t : tables.Table}
    (h : TableIs plan request pending t) : ∀ e ∈ t.entries.val,
      e.place.frame.val < t.frames.val.length := by
  intro e he
  obtain ⟨f, node, hf, -⟩ := h.valid e he
  exact (List.getElem?_eq_some_iff.mp hf).1

/-- One step of the machine. -/
theorem advance_born (hs : Setting plan request owners) (hm : MachineOk plan request root m)
    (hrun : m.running = true)
    (hb : Born plan.program request m.table.frames.val m.table.entries.val)
    (hr : evaluation.advance plan request m = ok r) :
    Born plan.program request r.table.frames.val r.table.entries.val := by
  have hadv := advance_spec hs hm hrun
  rw [hr, spec_ok] at hadv
  obtain ⟨-, -, hpe, hpf, -⟩ := hadv
  obtain ⟨htab, hts⟩ := hm.running hrun
  have hcok := hts.each m.current (by simp [tasks])
  obtain ⟨frame, node, scope, hat⟩ := at_place hs htab hcok.valid
  obtain ⟨node', hn', hst⟩ := hcok.state
  rw [hat.nodeAt] at hn'
  obtain rfl := Option.some.inj hn'
  have hlt := htab.frame_lt
  unfold evaluation.advance at hr
  obtain ⟨idle, -, hr⟩ := bind_result hr
  obtain ⟨next, hnext, hr⟩ := bind_result hr
  have hstep := step_spec hat hst
  rw [hnext, spec_ok] at hstep
  have same : r.table.frames = m.table.frames →
      Born plan.program request r.table.frames.val r.table.entries.val := by
    intro h
    refine hb.grow hpf hpe fun k f hk hl => ?_
    rw [h] at hk
    have := (List.getElem?_eq_some_iff.mp hk).1
    omega
  cases next with
  | Need pl s => exact same (by rw [descend_table hr])
  | Done c =>
    simp only at hr
    have hrt := ascend_frames hr
    exact same hrt
  | Instance =>
    simp only [evaluation.instantiate] at hr
    obtain ⟨a, -, hr⟩ := bind_result hr
    obtain ⟨t, ht, hr⟩ := bind_result hr
    obtain ⟨c, -, hr⟩ := bind_result hr
    obtain ⟨f, g, hfg, hf, hg⟩ := add_application_frames ht
    have hrt := ascend_frames hr
    refine hb.grow hpf hpe fun k fr hk hl => ?_
    rw [hrt] at hk
    simp only [hfg] at hk
    rw [List.getElem?_append_right hl] at hk
    have hfr := List.mem_of_getElem? hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfr
    rcases hfr with rfl | rfl
    · exact .other (by rw [hf]; simp) (by rw [hf]; simp)
    · exact .other (by rw [hg]; simp) (by rw [hg]; simp)
  | Rows =>
    simp only [evaluation.read_rows] at hr
    obtain ⟨x', hx', hr⟩ := bind_result hr
    obtain ⟨d1, hd1, hr⟩ := bind_result hr
    obtain ⟨f, hf, hr⟩ := bind_result hr
    obtain ⟨rows', hrows', hr⟩ := bind_result hr
    obtain ⟨t, ht, hr⟩ := bind_result hr
    obtain ⟨c, -, hr⟩ := bind_result hr
    have hrt := ascend_frames hr
    obtain ⟨x, d, caller, definition, parameter, n, d', rows, hterm, e1, e2, e3, e4, e5, e6, e7, e8,
      -⟩ := hstep
    have hc' : caller = frame := Option.some.inj (e1.symm.trans hat.frameAt)
    subst hc'
    have h1 := given_parameter_spec (plan := plan) hat.nodeAt hterm
    rw [hx', spec_ok] at h1
    subst h1
    have h2 := rows_definition_spec (plan := plan) (t := m.table) e1 e2 e3 e4 e6
    rw [hd1, spec_ok] at h2
    subst h2
    have h3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice answers.Frame)
        m.table.frames m.current.place.frame ⦃ f => f = caller ⦄ := by
      obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp e1
      step as ⟨g, hg⟩
      rw [hg, he]
    rw [hf, spec_ok] at h3
    subst h3
    have h4 := request_rows_spec e8
    rw [hrows', spec_ok] at h4
    subst h4
    obtain ⟨callee, hcallee⟩ : ∃ callee, plan.program.definitions.val[d1.val]? = some callee := by
      obtain ⟨-, -, ⟨hpt, -⟩⟩ := premises_definition hs.premises e3
      obtain ⟨-, -, -, hcallee, -⟩ := hpt parameter (List.mem_of_getElem? e4)
      obtain ⟨callee, hc, -⟩ := hcallee d1 e6
      exact ⟨callee, hc⟩
    have hra : RowsAt plan request m.table m.current.place f d1
        (alloc.vec.Vec.deref rows').val := by
      rw [deref_val]
      exact ⟨hat.frameAt, d, definition, x'.val, parameter, n, e2, e3, e4, e5, e6, e7,
        rowsIn_provided e7 e8⟩
    have hnr := not_framed hst (by simp [hterm]) (by simp [hterm])
    have hadd := add_rows_spec hs htab hra (current_fresh hts hnr) (no_entry htab hcok.absent)
      hcallee
    rw [ht, spec_ok] at hadd
    obtain ⟨-, hg, hlen, hrows⟩ := hadd
    rw [deref_val] at hlen hrows
    have hcap := t.frames.property
    obtain ⟨is, his, hisv⟩ := list_of (n := rows'.val.length)
      (P := fun j i => i.val = m.table.frames.val.length + 2 * j + 1)
      fun j hj => exists_index t.frames (by omega)
    have hare := hrows is his hisv
    refine hb.grow hpf hpe fun k fr hk hl => ?_
    rw [hrt] at hk
    simp only at hk
    have hkl := (List.getElem?_eq_some_iff.mp hk).1
    -- the two frames of a row
    obtain ⟨j, hj⟩ : ∃ j : Usize, j.val = (k.val - m.table.frames.val.length) / 2 :=
      ⟨Usize.ofNatCore ((k.val - m.table.frames.val.length) / 2) (by scalar_tac), by simp⟩
    have hjl : j.val < rows'.val.length := by omega
    have hij : is[j.val]? = some is[j.val] := List.getElem?_eq_getElem (by omega)
    have hiv := hisv _ _ hij
    have hin := hare.2 j _ _ hij (List.getElem?_eq_getElem hjl)
    have ho := (instance_frames hs.premises hin hk (by omega)).2.1
    exact .other (by rw [ho]; simp) (by rw [ho]; simp)
  | Refine sc v =>
    obtain ⟨hnr, x, d, fr, definition, parameter, e1, e2, e3, e4, e5, e6, rfl, -, hv, hraw⟩ := hstep
    simp only [evaluation.check_value] at hr
    obtain ⟨t, ht, hr⟩ := bind_result hr
    obtain ⟨_, -, hr⟩ := bind_result hr
    obtain ⟨_, -, hr⟩ := bind_result hr
    simp only [ok.injEq] at hr
    have hadd := add_predicates_spec hs htab e2 e3 e4 e5 e6 v hv (no_entry htab hcok.absent)
      (current_fresh hts hnr)
    rw [ht, spec_ok] at hadd
    obtain ⟨-, hg, k, hk, hpred⟩ := hadd
    subst hr
    have hlen := add_predicates_frames ht
    obtain ⟨s, hs'⟩ := raw_place plan.program request fr parameter m.current.place x
    have hv' := hraw _ htab.agree
    rw [(hs' _).1] at hv'
    obtain ⟨e, he, hep, hev⟩ := analysisAt_value hv'
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp he
    refine hb.grow hpf hpe fun i f hi hl => ?_
    obtain rfl : i = k := by
      apply UScalar.eq_of_val_eq
      have := (List.getElem?_eq_some_iff.mp hi).1
      simp only at this
      omega
    have hpred' := hpred
    obtain ⟨f', caller', hf', hc', -, -, ho, -⟩ := hpred'
    obtain rfl := Option.some.inj (hf'.symm.trans hi)
    refine ⟨fun pl j ho' => (by rw [ho] at ho'; cases ho'), fun pl ho' => ?_⟩
    rw [ho] at ho'
    cases ho'
    obtain ⟨more, hmore⟩ := hg.frames
    refine ⟨fr, d, definition, x, parameter, s, n, val v, ?_, e3, e4, e5, e6, fun α => (hs' α).2,
      ⟨⟨e, ?_, hep, hev⟩, ?_⟩, hpred⟩
    · simp only [← hmore]; exact get_extend more e2
    · simp only [hg.entries]; exact hn
    · simp only [hg.entries]; exact precedes_new hlt hl
  | Elements sc es =>
    obtain ⟨hnr, caller, each, list, rfl, -, hea, hlist⟩ := hstep
    simp only [evaluation.begin_elements] at hr
    obtain ⟨t, ht, hr⟩ := bind_result hr
    obtain ⟨_, -, hr⟩ := bind_result hr
    simp only [ok.injEq] at hr
    have hadd := add_elements_spec (es := alloc.vec.Vec.deref es) hs htab
      (by rw [deref_val]; exact hea) (current_fresh hts hnr) (no_entry htab hcok.absent)
    rw [ht, spec_ok] at hadd
    obtain ⟨-, hg, hlen, hels⟩ := hadd
    rw [deref_val] at hlen hels
    subst hr
    obtain ⟨ks, hk1, hk2⟩ := list_of (n := es.val.length)
      (P := fun j k => k.val = m.table.frames.val.length + j)
      fun j hj => exists_index t.frames (by omega)
    have hare := hels ks hk1 hk2
    obtain ⟨e, he, hep, hev⟩ := analysisAt_value (hlist _ htab.agree)
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp he
    refine hb.grow hpf hpe fun k f hk hl => ?_
    obtain ⟨j, hj⟩ : ∃ j : Usize, k.val = m.table.frames.val.length + j.val := by
      have := k.hBounds
      exact ⟨Usize.ofNatCore (k.val - m.table.frames.val.length) (by scalar_tac), by simp; omega⟩
    have hjl : j.val < es.val.length := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      simp only at this
      omega
    have hkj : ks[j.val]? = some k := by
      have hkl : j.val < ks.length := by omega
      have h1 := List.getElem?_eq_getElem hkl
      rw [h1]
      congr 1
      apply UScalar.eq_of_val_eq
      rw [hk2 _ _ h1, hj]
    have hxj : (es.val.map element)[j.val]? = some (element es.val[j.val]) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hjl]; rfl
    have hel := hare.2 j k _ hkj hxj
    obtain ⟨f', caller', hf', -, -, -, ho, -⟩ := hel
    obtain rfl := Option.some.inj (hf'.symm.trans hk)
    refine ⟨fun pl i ho' => ?_, fun pl ho' => (by rw [ho] at ho'; cases ho')⟩
    rw [ho] at ho'
    cases ho'
    refine ⟨_, each, n, _, _, hat.nodeAt, hea.term, ⟨⟨e, ?_, hep, hev⟩, ?_⟩, hxj, hare.2 j k _ hkj hxj⟩
    · simp only [hg.entries]; exact hn
    · simp only [hg.entries]; exact precedes_new hlt hl

/-! ## Evaluation -/

variable {t : tables.Table}

theorem run_born (hs : Setting plan request owners) (hok : TableIs plan request [] t) {pl : Place}
    (hv : Valid plan.program t.frames.val pl) (hab : Absent plan t pl)
    (hb : Born plan.program request t.frames.val t.entries.val) :
    evaluation.run plan request t pl ⦃ r =>
      Born plan.program request r.frames.val r.entries.val ⦄ := by
  unfold evaluation.run
  step as ⟨k, hk1, hk2⟩
  unfold evaluation.run_loop
  apply loop.spec_decr_nat (measure := fun (m : Machine) => work plan m)
    (inv := fun m => MachineOk plan request pl m ∧
      Born plan.program request m.table.frames.val m.table.entries.val)
  · rintro m ⟨hm, hbm⟩
    unfold evaluation.run_loop.body
    split_ifs with hrun
    · have ha := spec_both (advance_spec hs hm hrun) fun r => advance_born hs hm hrun hbm
      step with ha as ⟨m', hm', hw, _, _, _, hbm'⟩
      exact ⟨hm', hbm', hw⟩
    · simp only [spec_ok]
      exact hbm
  · obtain ⟨f, n, hf, hn, hsc⟩ := hv
    refine ⟨⟨by simp, fun _ => ⟨?_, ?_, by simp [tasks], by simp [tasks, hk1]⟩, by simp⟩, hb⟩
    · have : pendingOf (tasks ⟨t, alloc.vec.Vec.new Task, 0#usize, k, true⟩) = [] := by
        simp [tasks, pendingOf, hk2, hasFrames]
      rw [this]; exact hok
    · intro x hx
      simp only [tasks, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · simp at hx
      · refine ⟨by rw [hk1]; exact ⟨f, n, hf, hn, hsc⟩, by rw [hk1]; exact hab, n,
          by rw [hk1]; exact hn, by rw [hk2]; trivial⟩

theorem evaluate_born (hs : Setting plan request owners) (hok : TableIs plan request [] t)
    {pl : Place} (hv : Valid plan.program t.frames.val pl)
    (hb : Born plan.program request t.frames.val t.entries.val) {r : evaluation.Evaluated}
    (hr : evaluation.evaluate plan request t pl = ok r) :
    Born plan.program request r.table.frames.val r.table.entries.val := by
  unfold evaluation.evaluate at hr
  have hfind := find_spec hs hok hv
  obtain ⟨o, ho, hr⟩ := bind_result hr
  rw [ho, spec_ok] at hfind
  cases o with
  | some u =>
    simp only [ok.injEq] at hr
    rw [← hr]
    exact hb
  | none =>
    simp only at hr
    obtain ⟨t', ht', hr⟩ := bind_result hr
    obtain ⟨_, -, hr⟩ := bind_result hr
    simp only [ok.injEq] at hr
    have hrun := run_born hs hok hv hfind hb
    rw [ht', spec_ok] at hrun
    rw [← hr]
    exact hrun

theorem eval_born (hs : Setting plan request owners) {answer : Answer}
    (ha : evaluation.eval plan request = ok answer) :
    Born plan.program request answer.frames.val answer.entries.val := by
  unfold evaluation.eval at ha
  obtain ⟨t0, ht0, ha⟩ := bind_result ha
  obtain ⟨a, haa, ha⟩ := bind_result ha
  simp only [ok.injEq] at ha
  have hrt := root_table_spec hs
  rw [ht0, spec_ok] at hrt
  obtain ⟨hok, he0⟩ := hrt
  obtain ⟨-, -, -, hroot, -⟩ := (premises_root hs.premises).1
  obtain ⟨definition, hd⟩ : ∃ definition,
      plan.program.definitions.val[plan.program.root.val]? = some definition :=
    ⟨_, List.getElem?_eq_getElem hroot⟩
  have hb0 : Born plan.program request t0.frames.val t0.entries.val := by
    intro k f hk
    have origin : ∀ pl, originPlace f.origin ≠ some pl := by
      intro pl ho
      rcases hok.origins k.val f pl hk ho with ⟨e, he, -⟩ | hp
      · rw [he0] at he; simp at he
      · simp at hp
    exact .other (fun pl j ho => origin pl (by rw [ho]; rfl)) fun pl ho =>
      origin pl (by rw [ho]; rfl)
  have hao : evaluation.answer_outlets plan request t0 ⦃ r =>
      Born plan.program request r.table.frames.val r.table.entries.val ⦄ := by
    unfold evaluation.answer_outlets evaluation.answer_outlets_loop
    apply loop.spec_decr_nat
      (measure := fun (q : Answering × Usize) => definition.outlets.val.length - q.2.val)
      (inv := fun q => q.2.val ≤ definition.outlets.val.length ∧
        AnsweringOk plan request definition q.2.val q.1 ∧
        Born plan.program request q.1.table.frames.val q.1.table.entries.val)
    · rintro ⟨a, i⟩ ⟨hi, ha, hb⟩
      unfold evaluation.answer_outlets_loop.body
      simp only at hi ha hb ⊢
      obtain ⟨hdl, hde⟩ := List.getElem?_eq_some_iff.mp hd
      step as ⟨def', hdef⟩
      rw [hde] at hdef
      subst hdef
      split_ifs with hc
      · have hi' : i.val < def'.outlets.val.length := by scalar_tac
        have h := spec_both (answer_outlet_spec hs hd i hi' a ha) (Q := fun r =>
          Born plan.program request r.table.frames.val r.table.entries.val) (by
            intro r hr
            unfold evaluation.answer_outlet at hr
            obtain ⟨d, hdd, hr⟩ := bind_result hr
            obtain ⟨o, ho, hr⟩ := bind_result hr
            obtain ⟨ev, hev, hr⟩ := bind_result hr
            obtain ⟨v, -, hr⟩ := bind_result hr
            simp only [ok.injEq] at hr
            rw [← hr]
            refine evaluate_born hs ha.table ?_ hb hev
            have h1 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Definition)
                plan.program.definitions plan.program.root ⦃ x => x = def' ⦄ := by
              step as ⟨g, hg⟩
              rw [hg, hde]
            rw [hdd, spec_ok] at h1
            subst h1
            have h2 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Outlet)
                d.outlets i ⦃ x => x = d.outlets.val[i.val] ⦄ := by
              step as ⟨g, hg⟩
              exact hg
            rw [ho, spec_ok] at h2
            have hmem : o ∈ d.outlets.val := h2 ▸ List.getElem_mem hi'
            obtain ⟨⟨-, -, -, -, -, -, hos, -⟩, -, -⟩ := premises_definition hs.premises hd
            obtain ⟨n, hn, hns⟩ := hos o hmem
            obtain ⟨d', k, f, g, q1, q2, q3, q4, q5, q6, -⟩ := ha.table.made.root.instance'.exists'
            rw [hd] at q1
            obtain rfl := Option.some.inj q1
            exact ⟨g, n, q4, hn, q6.trans hns.1.symm⟩)
        step with h as ⟨a', ha', hb'⟩
        step as ⟨i', hi''⟩
        rw [hi'']
        exact ⟨by scalar_tac, ha', hb', by scalar_tac⟩
      · simpa using hb
    · exact ⟨by simp, ⟨hok, by simp, by simp, by simp [he0]⟩, hb0⟩
  rw [haa, spec_ok] at hao
  rw [← ha]
  exact hao

/-- What the frames of an answer of `eval` are made of. -/
theorem EvalAnswer.born {p : Program} {limits : Limits} {answer : Answer}
    (h : EvalAnswer p limits request answer) :
    Born p request answer.frames.val answer.entries.val := by
  obtain ⟨plan, h1, h2, h3⟩ := h.by_eval
  obtain ⟨rfl, -, owners, hs⟩ := accepted_setting h1 h2
  exact eval_born hs h3

end Lemma.Proofs
