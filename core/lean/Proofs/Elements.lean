import Proofs.Scales

/-! The rules of lists (`core/src/evaluation/steps.rs`): literals, ends and list operators. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table evaluation.walks evaluation.choices evaluation evaluation.steps evaluation.rules evaluation.parameters evaluation.elements evaluation.quantities evaluation.machine Specification

variable {plan : Plan} {request : Request} {owners : List evaluation.intake.Owner} {pending : List Place}
  {t : evaluation.table.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

/-! ## List literals -/

/-- A part of a term is an element of a list at the place of the term. -/
theorem At.partElement (h : At plan request owners pending t place frame node scope) {a : Usize}
    (ha : a ∈ parts node.term) {n : Node} (hn : plan.program.terms.val[a.val]? = some n)
    (hT : ItemFits n.ty node.ty) :
    ElementIs plan.program t.frames.val (keyAt plan.program t.frames.val place)
      (.Place ⟨place.frame, a⟩) node.ty.base := by
  obtain ⟨hv, hb, hi⟩ := h.part ha
  obtain ⟨_, -, hparts, -⟩ := h.inScope
  obtain ⟨n', hn', -, hg⟩ := hparts a ha
  refine .place ⟨hv, hb, ⟨n, hn, hT.1, .fits hT.2.2⟩, fun m x hm => ?_, fun _ _ => hi⟩
  rw [hn'] at hm
  exact Option.some.inj hm ▸ hg x

/-- 7.10: a list literal. -/
theorem list_literal_spec (h : At plan request owners pending t place frame node scope)
    {es : alloc.vec.Vec Usize} (ht : node.term = .List es) :
    (do
      let v ← evaluation.lists.literal place.frame (alloc.vec.Vec.deref es)
      let a ← evaluation.analyses.settled (.List v)
      evaluation.steps.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨hl, hlen, helems⟩ := hty
  have hlit := literal_elements_spec place.frame (alloc.vec.Vec.deref es)
  step with hlit as ⟨v, hv⟩
  rw [deref_val] at hv
  have hu := settled_spec (placesOf plan.program t.frames.val) (.List v)
  step with hu as ⟨a, ha, haw, hao⟩
  unfold evaluation.steps.alone
  simp only [spec_ok]
  refine ⟨haw, fun w hw => ?_, [], by simpa using Reads.nil _, fun α _ => ?_⟩
  · rw [hao] at hw
    injection hw with hw
    subst hw
    refine .list hl (by rw [hv, List.length_map]; exact hlen) fun x hx => ?_
    rw [hv, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨n, hn, hfit⟩ := helems e he
    exact h.partElement (by rw [ht]; exact he) hn hfit
  · rw [ht, ha]
    refine ⟨?_, by simp⟩
    simp only [val, hv, List.map_map]
    rfl

/-! ## What a rule reads after its list -/

theorem list_read_room : (alloc.vec.Vec.new Read).length < Usize.max := by simp; scalar_tac

/-- The read of an entry. -/
theorem Reads.one {u : Usize} {x : Entry} (hx : t.entries.val[u.val]? = some x) :
    Reads t.entries.val [⟨u, true⟩] [(x.place, true)] := by
  simpa using (Reads.nil t.entries.val).push hx true

/-- 10.2: what depends on a list. -/
theorem conclude_list_spec (h : At plan request owners pending t place frame node scope)
    {u : Usize} {x : Entry} (hx : t.entries.val[u.val]? = some x) {rest : Analysis}
    (hw : Wf (placesOf plan.program t.frames.val) rest)
    (hT : OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place)
      rest.outcome node.ty) {rs : Slice Read} (hroom : rs.val.length < Usize.max)
    {places : List (Place × Bool)} (hr : Reads t.entries.val rs.val places)
    (hrule : ∀ α, Agree t.entries.val α → Rule plan.program request t.frames.val α place
      (Specification.dependent (reading x.analysis) (reading rest)) ((x.place, true) :: places)
      node.term) :
    evaluation.steps.conclude_list t u rest rs ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.steps.conclude_list
  have hix := index_entry hx
  step with hix as ⟨x', hx'⟩
  subst hx'
  have hdep := dependent_spec _ h.ok.card x'.analysis rest
    (h.ok.wf _ (List.mem_of_getElem? hx)) hw
  step with hdep as ⟨a, haw, hao, har⟩
  have := list_read_room
  step as ⟨v, hv⟩
  have happ := append_reads_spec v rs (by simp [hv]; scalar_tac)
  step with happ as ⟨v', hv'⟩
  refine ⟨haw, by rw [hao]; exact hT, (x'.place, true) :: places, ?_, fun α hα => ?_⟩
  · simp only [hv', hv]
    simpa using (Reads.one hx).append hr
  · rw [har]
    exact hrule α hα

/-- The rule of a place ends in the veto of its list. -/
theorem list_veto_spec (h : At plan request owners pending t place frame node scope) {u : Usize}
    {x : Entry} (hx : t.entries.val[u.val]? = some x)
    (hv : ∀ v, x.analysis.outcome ≠ .Value v)
    (hrule : ∀ α, Agree t.entries.val α → Rule plan.program request t.frames.val α place
      (reading x.analysis) [(x.place, true)] node.term) :
    (do
      let a ← evaluation.values.Analysis.Insts.CoreCloneClone.clone x.analysis
      let v ← evaluation.table.with_read (alloc.vec.Vec.new Read) u true
      ok (Step.Done { analysis := a, reads := v })) ⦃ r =>
        StepOk plan request t place node state r ⦄ := by
  step as ⟨a, ha⟩
  subst ha
  have := list_read_room
  step as ⟨v, hv'⟩
  exact ⟨h.ok.wf _ (List.mem_of_getElem? hx), fun w hw => absurd hw (hv w), [(x.place, true)],
    by simpa [hv'] using Reads.one hx, hrule⟩

/-! ## The list of a rule -/

/-- The entry of the list that is a part of the term of a place, with its type. -/
structure ListAt (plan : Plan) (t : evaluation.table.Table) (place : Place) (node : Node) (l u : Usize)
    (x : Entry) (list : Node) : Prop where
  part : l ∈ parts node.term
  listAt : plan.program.terms.val[l.val]? = some list
  lists : list.ty.list ≠ none
  entry : t.entries.val[u.val]? = some x
  place : x.place = ⟨place.frame, l⟩

variable {l u : Usize} {x : Entry} {list : Node}

theorem ListAt.agree (hl : ListAt plan t place node l u x list) {α : Analyses}
    (hα : Agree t.entries.val α) : α ⟨place.frame, l⟩ = reading x.analysis := by
  rw [← hl.place]
  exact hα x (List.mem_of_getElem? hl.entry)

theorem ListAt.no_item (hl : ListAt plan t place node l u x list)
    (hok : TableIs plan request pending t) (i : Item) :
    x.analysis.outcome ≠ .Value (.Item i) := by
  intro hv
  have := hok.typed x (List.mem_of_getElem? hl.entry) list (by rw [hl.place]; exact hl.listAt) _ hv
  cases this with
  | item hn _ => exact hl.lists hn

/-- The elements of the list are elements of its type, at its key. -/
theorem ListAt.elements (hl : ListAt plan t place node l u x list)
    (h : At plan request owners pending t place frame node scope) {es : alloc.vec.Vec Element}
    (hv : x.analysis.outcome = .Value (.List es)) :
    es.val.length ≤ lengthOf list.ty ∧
      ∀ e ∈ es.val, ElementIs plan.program t.frames.val (keyOf plan.program l frame) e list.ty.base := by
  have := h.ok.typed x (List.mem_of_getElem? hl.entry) list (by rw [hl.place]; exact hl.listAt) _ hv
  rw [hl.place, keyAt_eq (pl := ⟨place.frame, l⟩) h.frameAt] at this
  cases this with
  | list _ h1 h2 => exact ⟨h1, h2⟩

theorem ListAt.below (hl : ListAt plan t place node l u x list)
    (h : At plan request owners pending t place frame node scope) :
    (keyOf plan.program l frame).Below (keyAt plan.program t.frames.val place) ∧
      (keyOf plan.program l frame).inst = (keyAt plan.program t.frames.val place).inst := by
  have := (h.part hl.part).2
  rwa [keyAt_eq (pl := ⟨place.frame, l⟩) h.frameAt] at this

/-! ## The ends of a list -/

theorem not_row_or {T : Base} : (∀ d, T ≠ .Row d) ∨ ∃ d, T = .Row d := by
  by_cases hd : ∃ d, T = .Row d
  · exact .inr hd
  · exact .inl fun d hdT => hd ⟨d, hdT⟩

theorem force_spec (h : At plan request owners pending t place frame node scope)
    (hl : ListAt plan t place node l u x list) {e : Element}
    (he : ElementIs plan.program t.frames.val (keyOf plan.program l frame) e list.ty.base)
    (hfit : ElementFits list.ty node.ty) (hst : hasFrames state = false)
    (hrule : ∀ α, Agree t.entries.val α → Rule plan.program request t.frames.val α place
      (Specification.dependent (reading x.analysis) (Specification.force α (Specification.element e)).1)
      ((x.place, true) :: (Specification.force α (Specification.element e)).2) node.term)
    (hneeds : ∀ pl, e = .Place pl → Needs plan request t place node.term pl) :
    evaluation.elements.force plan.layout t u e ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.elements.force
  obtain ⟨hbelow, hinst⟩ := hl.below h
  cases he with
  | @ready i _ hi =>
    simp only
    step as ⟨i', hi'⟩
    subst hi'
    have hu := settled_spec (placesOf plan.program t.frames.val) (.Item i')
    step with hu as ⟨a, ha, haw, hao⟩
    unfold evaluation.walks.no_operands
    simp only [Std.bind_ok]
    refine conclude_list_spec h hl.entry haw ?_ (by simp; scalar_tac)
      (places := []) (by simpa using Reads.nil _) fun α hα => ?_
    · intro v hv
      rw [hao] at hv
      injection hv with hv
      subst hv
      exact .item hfit.2.1 (hi.lift hfit.2.2 (.inr hinst))
    · rw [ha]
      exact hrule α hα
  | @place pl _ hp =>
    simp only
    unfold evaluation.steps.project_field
    have hfind := find_spec h.setting h.ok hp.valid
    step with hfind as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok]
      exact ⟨hp.valid, hp.below.trans hbelow, ho, trivial, hst.symm, hneeds pl rfl⟩
    | some w =>
      obtain ⟨y, hy, hyp⟩ := ho
      have hmem := List.mem_of_getElem? hl.entry
      have hymem := List.mem_of_getElem? hy
      simp only
      have hix1 := index_entry hl.entry
      step with hix1 as ⟨x', hx'⟩
      subst hx'
      have hix2 := index_entry hy
      step with hix2 as ⟨y', hy'⟩
      subst hy'
      have hdep := dependent_spec _ h.ok.card x'.analysis y'.analysis (h.ok.wf _ hmem)
        (h.ok.wf _ hymem)
      step with hdep as ⟨r, hrw, hro, hrr⟩
      have := list_read_room
      step as ⟨v1, hv1⟩
      have : v1.length < Usize.max := by simp [hv1]; scalar_tac
      step as ⟨v2, hv2⟩
      refine ⟨hrw, ?_, [(x'.place, true), (pl, true)], ?_, fun α hα => ?_⟩
      · rw [hro]
        obtain ⟨n, hn, hnl, hnb⟩ := hp.typed
        refine entry_within h.ok hymem (hyp ▸ ⟨n, hn, ?_, baseWithin_trans hnb (.fits hfit.2.2)⟩)
          (hyp ▸ hp.below.trans hbelow) ?_
        · rw [hnl, hfit.2.1]
          trivial
        · rcases not_row_or (T := node.ty.base) with hr | ⟨d, hd⟩
          · exact .inl hr
          · right
            have hb := hfit.2.2
            rw [hd] at hb
            generalize hg : list.ty.base = b at hb
            cases hb
            rw [hyp, hp.row d hg, hinst]
      · have h2 := (Reads.one hl.entry).push hy true
        rw [hyp] at h2
        simpa [hv2, hv1] using h2
      · have hαy : α pl = reading y'.analysis := by rw [← hyp]; exact hα y' hymem
        rw [hrr, ← hαy]
        exact hrule α hα

/-- 7.10, 10.3: `first` and `last`. -/
theorem end_spec (h : At plan request owners pending t place frame node scope) {last : Bool}
    {list : Usize} (ht : node.term = .End last list) (hst : hasFrames state = false) :
    evaluation.elements.end plan.layout t last ⟨place.frame, list⟩ ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.elements.end
  have hpart : list ∈ parts node.term := by rw [ht]; simp [parts]
  obtain ⟨hv, hb, -⟩ := h.part hpart
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨n, hn, hfit⟩ := hty
  have hfind := find_spec h.setting h.ok hv
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨hv, hb, ho, trivial, hst.symm, fun more α a reads _ _ hrule => ?_⟩
    rw [ht] at hrule
    simp only [Rule, EndRule] at hrule
    split at hrule
    · obtain ⟨-, rfl⟩ := hrule
      exact ⟨true, List.mem_cons_self⟩
    · obtain ⟨-, rfl⟩ := hrule
      exact ⟨true, List.mem_cons_self⟩
  | some u =>
    obtain ⟨x, hx, hxp⟩ := ho
    have hl : ListAt plan t place node list u x n := ⟨hpart, hn, hfit.1, hx, hxp⟩
    simp only
    have hix := index_entry hx
    step with hix as ⟨x', hx'⟩
    subst hx'
    cases ho : x'.analysis.outcome with
    | Veto r =>
      simp only
      refine list_veto_spec h hx (by simp [ho]) fun α hα => ?_
      rw [ht, hxp]
      simp only [Rule, EndRule, hl.agree hα]
      simp [reading, out, ho]
    | Value v =>
      cases v with
      | Item i => exact absurd ho (hl.no_item h.ok i)
      | List es =>
        simp only
        obtain ⟨-, hes⟩ := hl.elements h ho
        have hval : (reading x'.analysis).outcome = .value (.list (es.val.map element)) := by
          simp [reading, out, ho, val]
        unfold evaluation.elements.force_end
        step as ⟨b, hbe⟩
        have hbe' : b = true ↔ es.val = [] := by
          rw [hbe]; simp
        split_ifs with hc
        · have hnil := hbe'.mp hc
          have hf := fixed_spec (placesOf plan.program t.frames.val)
            (.Computation .ListEmpty) (fun ks hk => by simp at hk)
          step with hf as ⟨a, ha, haw, hao⟩
          unfold evaluation.walks.no_operands
          simp only [Std.bind_ok]
          refine conclude_list_spec h hx haw (by rw [hao]; exact OutcomeIs.veto)
            (by simp; scalar_tac) (places := []) (by simpa using Reads.nil _) fun α hα => ?_
          rw [ht, hxp, ha]
          simp only [Rule, EndRule, hl.agree hα, hval, hnil]
          cases last <;> simp [why]
        · have hne : es.val ≠ [] := fun h0 => hc (hbe'.mpr h0)
          have hpos := List.length_pos_iff.mpr hne
          have hidx : evaluation.elements.end_index last (Slice.len (alloc.vec.Vec.deref es)) ⦃ i =>
              i.val = if last = true then es.val.length - 1 else 0 ⦄ := by
            unfold evaluation.elements.end_index
            have hlen : (Slice.len (alloc.vec.Vec.deref es)).val = es.val.length := by simp
            split_ifs
            · step as ⟨i, hi⟩
              scalar_tac
            · simp
          step with hidx as ⟨i, hi⟩
          have hlt : i.val < es.val.length := by rw [hi]; split_ifs <;> omega
          have hlt' : i.val < (alloc.vec.Vec.deref es).length := by simpa using hlt
          step as ⟨e, he⟩
          have he' : es.val[i.val]? = some e := by
            rw [List.getElem?_eq_getElem hlt, he]
            simp
          have hend : (if last = true then (es.val.map element).getLast?
              else (es.val.map element).head?) = some (element e) := by
            cases last with
            | true =>
              simp only [ite_true] at hi ⊢
              rw [List.getLast?_eq_getElem?, List.length_map, ← hi, List.getElem?_map, he']
              rfl
            | false =>
              simp only [Bool.false_eq_true, ite_false] at hi ⊢
              rw [List.head?_eq_getElem?, ← hi, List.getElem?_map, he']
              rfl
          refine force_spec h hl (hes e (List.mem_of_getElem? he')) hfit hst (fun α hα => ?_)
            fun pl hpl more α a reads _ hα hrule => ?_
          · rw [ht, hxp]
            simp only [Rule, EndRule, hl.agree hα, hval]
            rw [hend]
            exact ⟨rfl, rfl⟩
          · rw [ht] at hrule
            simp only [Rule, EndRule, hl.agree hα, hval] at hrule
            rw [hend, hpl] at hrule
            obtain ⟨-, rfl⟩ := hrule
            exact ⟨true, by simp [Specification.force, element]⟩

/-! ## The frames of a list operator -/

/-- The length of a list is within the size of the program. -/
theorem ListAt.length (hl : ListAt plan t place node l u x list)
    (h : At plan request owners pending t place frame node scope) {es : alloc.vec.Vec Element}
    (hv : x.analysis.outcome = .Value (.List es)) : es.val.length ≤ 1048576 :=
  (hl.elements h hv).1.trans
    (h.setting.size.widths _ (List.mem_of_getElem? hl.listAt)).2.1

/-- The frame of an element. -/
theorem elements_frame {frames : List Frame} {ks : List Usize} {s : Usize}
    {es : alloc.vec.Vec Element} (hks : AreElements frames ks place s (es.val.map element))
    (hf : frames[place.frame.val]? = some frame) {k : Usize} (hk : k ∈ ks) :
    ∃ f, frames[k.val]? = some f ∧ f.scope = s ∧ f.instance = frame.instance ∧
      ∃ j, f.origin = .Element place j := by
  obtain ⟨hlen, hall⟩ := hks
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
  rw [List.length_map] at hlen
  obtain ⟨i, rfl⟩ := exists_index es (hlen ▸ hj)
  have hje : i.val < (es.val.map element).length := by rw [List.length_map]; omega
  obtain ⟨f, caller, h1, h2, h3, h4, h5, -⟩ := hall i _ _ (List.getElem?_eq_getElem hj)
    (List.getElem?_eq_getElem hje)
  rw [hf] at h2
  cases h2
  exact ⟨f, h1, h3, h4, i, h5⟩

/-- A term of the scope of the elements is a valid place of their frames, below the operator. -/
theorem At.inElement (h : At plan request owners pending t place frame node scope)
    {ks : List Usize} {s : Usize} {es : alloc.vec.Vec Element}
    (hks : AreElements t.frames.val ks place s (es.val.map element)) {a : Usize}
    (ha : HasScope plan.program a s) (hb : IsBelow (rankingOf plan.program) a
      (levelOf (levelAt plan.program place.term))) {k : Usize}
    (hk : k ∈ ks) : Valid plan.program t.frames.val ⟨k, a⟩ ∧
      (keyAt plan.program t.frames.val ⟨k, a⟩).Below (keyAt plan.program t.frames.val place) ∧
      (keyAt plan.program t.frames.val ⟨k, a⟩).inst =
        (keyAt plan.program t.frames.val place).inst := by
  obtain ⟨f, h1, h2, h3, j, h4⟩ := elements_frame hks h.frameAt hk
  obtain ⟨n, hn, hns, -⟩ := ha
  obtain ⟨_, hfk⟩ := h.ok.made.each _ _ h1
  obtain ⟨caller, hc, hd⟩ := hfk.deep.element place j h4
  rw [h.frameAt] at hc
  cases hc
  exact ⟨⟨f, n, h1, hn, h2.trans hns.symm⟩, h.below h1 h3 (by rw [hd]) hb⟩

/-- What is known where a list operator goes on: its list has a value, and its frames are made. -/
structure EachAt (plan : Plan) (request : Request) (owners : List evaluation.intake.Owner)
    (pending : List Place) (t : evaluation.table.Table) (place : Place) (frame : Frame) (node : Node)
    (scope : Scope) (each : Each) (u : Usize) (x : Entry) (list : Node)
    (es : alloc.vec.Vec Element) (ks : List Usize) (s : Elements) : Prop where
  at_ : At plan request owners pending t place frame node scope
  term : node.term = .Each each
  list : ListAt plan t place node each.list u x list
  value : x.analysis.outcome = .Value (.List es)
  made : ElementsIn plan.program t.frames.val t.entries.val place node each
    (es.val.map element) ks s

variable {each : Each} {es : alloc.vec.Vec Element} {ks : List Usize} {s : Elements}

theorem At.eachOk (h : At plan request owners pending t place frame node scope)
    (ht : node.term = .Each each) :
    EachScoped plan.program place.term node.scope scope each ∧
    EachRanked plan.program (rankingOf plan.program) node (levelAt plan.program place.term) each ∧
    EachTyped plan.program node each := by
  obtain ⟨scope', h1, -, h2⟩ := h.inScope
  have hr := h.ranked.2
  have hty := h.typed
  simp only [Typed, ht] at h2 hr hty
  rw [h.scopeIs] at h1
  cases h1
  exact ⟨h2, hr, hty⟩

theorem EachAt.operator
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s) :
    OperatorTyped plan.program each.operator list.ty each.body node.ty := by
  obtain ⟨-, -, list', h1, -, -, -, h2⟩ := h.at_.eachOk h.term
  rw [h.list.listAt] at h1
  cases h1
  exact h2

theorem EachAt.length
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s) :
    ks.length = es.val.length := by
  rw [h.made.made.1, List.length_map]

theorem EachAt.small
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s) :
    es.val.length ≤ 1048576 := h.list.length h.at_ h.value

theorem EachAt.frames
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s) :
    AreFrames s.first (Slice.len (alloc.vec.Vec.deref es)) ks :=
  h.made.consecutive _ (by simp)

/-- A body is a valid place of its frame, below the operator. -/
theorem EachAt.body
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    {k : Usize} (hk : k ∈ ks) : Valid plan.program t.frames.val ⟨k, each.body⟩ ∧
      (keyAt plan.program t.frames.val ⟨k, each.body⟩).Below
        (keyAt plan.program t.frames.val place) ∧
      (keyAt plan.program t.frames.val ⟨k, each.body⟩).inst =
        (keyAt plan.program t.frames.val place).inst := by
  obtain ⟨hsc, hrk, -⟩ := h.at_.eachOk h.term
  exact h.at_.inElement h.made.made hsc.2.2.1 hrk.1 hk

/-- What is concluded after the list, by the rule of the operator. -/
theorem EachAt.conclude
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    {rest : Analysis} (hw : Wf (placesOf plan.program t.frames.val) rest)
    (hT : OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place)
      rest.outcome node.ty) {rs : Slice Read} (hroom : rs.val.length < Usize.max)
    {places : List (Place × Bool)} (hr : Reads t.entries.val rs.val places)
    (hrule : ∀ α, Agree t.entries.val α →
      eachOf α place.frame each.operator (es.val.map element) ks each.body =
        (reading rest, places)) :
    evaluation.steps.conclude_list t u rest rs ⦃ r => StepOk plan request t place node state r ⦄ := by
  refine conclude_list_spec h.at_ h.list.entry hw hT hroom hr fun α hα => ?_
  have hval : (reading x.analysis).outcome = .value (.list (es.val.map element)) := by
    simp [reading, out, h.value, val]
  rw [h.term, h.list.place]
  simp only [Rule, EachRule, h.list.agree hα, hval]
  exact ⟨ks, h.made.made, by rw [hrule α hα], by rw [hrule α hα]⟩

/-- The frames for the elements of a list are made once. -/
theorem elements_once {p : Program} {frames : List Frame} (h : FrameTree p request frames)
    {ks ks' : List Usize} {s : Usize} (hk : AreElements frames ks place s (es.val.map element))
    (hk' : AreElements frames ks' place s (es.val.map element)) : ks = ks' := by
  have hl := hk.1
  have hl' := hk'.1
  rw [List.length_map] at hl hl'
  refine List.ext_getElem (hl.trans hl'.symm) fun j h1 h2 => ?_
  obtain ⟨i, rfl⟩ := exists_index es (hl ▸ h1)
  have hje : i.val < (es.val.map element).length := by rw [List.length_map]; omega
  obtain ⟨f, -, hf, -, hs, -, ho, -⟩ := hk.2 i _ _ (List.getElem?_eq_getElem h1)
    (List.getElem?_eq_getElem hje)
  obtain ⟨f', -, hf', -, hs', -, ho', -⟩ := hk'.2 i _ _ (List.getElem?_eq_getElem h2)
    (List.getElem?_eq_getElem hje)
  exact UScalar.eq_of_val_eq (h.once _ _ f f' hf hf' (hs.trans hs'.symm) (ho.trans ho'.symm))

/-- What the rule of the operator reads is read. -/
theorem EachAt.needs
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    {pl : Place} (hn : ∀ α, Agree t.entries.val α → ∃ b, (pl, b) ∈
      (eachOf α place.frame each.operator (es.val.map element) ks each.body).2) :
    Needs plan request t place node.term pl := by
  intro more α a reads htree hα hrule
  have hval : (reading x.analysis).outcome = .value (.list (es.val.map element)) := by
    simp [reading, out, h.value, val]
  rw [h.term] at hrule
  simp only [Rule, EachRule, h.list.agree hα, hval] at hrule
  obtain ⟨ks', hks, -, rfl⟩ := hrule
  obtain rfl := elements_once htree (elements_extend more h.made.made) hks
  obtain ⟨b, hb⟩ := hn α hα
  exact ⟨b, List.mem_cons_of_mem _ hb⟩

/-! ## `map` -/

theorem map_spec
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    (hop : each.operator = .Map) :
    (do
      let v ← evaluation.lists.mapped s.first (Slice.len (alloc.vec.Vec.deref es)) each.body
      let a ← evaluation.analyses.settled (.List v)
      evaluation.steps.conclude_list t u a (alloc.vec.Vec.deref s.walk.reads)) ⦃ r =>
        StepOk plan request t place node state r ⦄ := by
  have hty := h.operator
  have hst := h.made.state
  simp only [hop, OperatorTyped] at hty hst
  obtain ⟨n, hn, hfit, hlen⟩ := hty
  have hfr := h.frames
  have hcount : (Slice.len (alloc.vec.Vec.deref es)).val = es.val.length := by simp
  have hkl := h.length
  have hroom : s.first.val + (Slice.len (alloc.vec.Vec.deref es)).val ≤ Usize.max := by
    rcases Nat.eq_zero_or_pos es.val.length with h0 | hpos
    · rw [hcount, h0]; scalar_tac
    · have hlast := hfr.at (j := es.val.length - 1) (by omega)
      obtain ⟨f, hf, -⟩ := elements_frame h.made.made h.at_.frameAt
        (List.getElem_mem (l := ks) (n := es.val.length - 1) (by omega))
      have hfl := (List.getElem?_eq_some_iff.mp hf).1
      have hmax : t.frames.val.length ≤ Usize.max := t.frames.property
      omega
  have hm := mapped_spec s.first (Slice.len (alloc.vec.Vec.deref es)) each.body hroom
  step with hm as ⟨v, hvl, hv⟩
  have hvs : v.val = ks.map fun k => Element.Place ⟨k, each.body⟩ := by
    apply List.ext_getElem?
    intro j
    rcases Nat.lt_or_ge j es.val.length with hj | hj
    · obtain ⟨k, hk, he⟩ := hv j (by omega)
      have hat := hfr.at (j := j) (by omega)
      rw [he, List.getElem?_map, List.getElem?_eq_getElem (by omega : j < ks.length)]
      have : ks[j] = k := by scalar_tac
      rw [this]
      rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_map]; omega)]
  have hu := settled_spec (placesOf plan.program t.frames.val) (.List v)
  step with hu as ⟨a, ha, haw, hao⟩
  refine h.conclude haw ?_ (by simp [hst]; scalar_tac) (places := [])
    (by simpa [hst] using Reads.nil _) fun α _ => ?_
  · intro w hw
    rw [hao] at hw
    injection hw with hw
    subst hw
    refine .list hfit.2.1 ?_ fun e he => ?_
    · exact (hvl.trans hcount).le.trans ((h.list.elements h.at_ h.value).1.trans hlen)
    · rw [hvs, List.mem_map] at he
      obtain ⟨k, hk, rfl⟩ := he
      obtain ⟨h1, h2, h3⟩ := h.body hk
      obtain ⟨n', hn', -, hg⟩ := (h.at_.eachOk h.term).1.2.2.1
      refine .place ⟨h1, h2, ⟨n, hn, hfit.1, .fits hfit.2.2⟩, fun m x hm => ?_, fun _ _ => h3⟩
      rw [hn'] at hm
      exact Option.some.inj hm ▸ hg x
  · rw [hop, ha]
    simp only [eachOf, val, hvs, List.map_map]
    rfl

/-! ## `find` -/

theorem chooseReads_length (α : Analyses) (d : Option Place) (ps : List (Place × Place))
    (w : Bool) : (chooseReads α ps d w).length ≤ 2 * ps.length + 1 := by
  induction ps generalizing w with
  | nil => cases d <;> simp [chooseReads, endingReads]
  | cons p ps ih =>
    obtain ⟨c, b⟩ := p
    unfold chooseReads
    simp only [List.length_cons]
    split_ifs
    · simp only [List.length_cons, List.length_nil]
      omega
    · have := ih w
      omega
    · simp
    · simp only [List.length_cons]
      refine Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (ih _))) ?_
      omega

theorem Reads.length {es : List Entry} {rs : List Read} {ps : List (Place × Bool)}
    (h : Reads es rs ps) : rs.length = ps.length := by
  have := congrArg List.length h
  simpa [readPlaces] using this

theorem find_element_spec
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    {y : Usize} (hop : each.operator = .Find y) (hst : hasFrames (.Elements s) = hasFrames state) :
    evaluation.elements.find_element plan.layout t y each.body u (alloc.vec.Vec.deref es) s ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.elements.find_element
  have hty := h.operator
  have hs := h.made.state
  obtain ⟨hsc, hrk, -⟩ := h.at_.eachOk h.term
  have hys := hsc.2.2.2.2
  have hyr := hrk.2.2.2
  simp only [hop, OperatorTyped] at hty hs hys hyr
  obtain ⟨hopen, hchoice⟩ := hs
  have hel : ∀ k ∈ ks, BodyIs plan.program t.frames.val
      (keyAt plan.program t.frames.val place) node.ty ⟨k, y⟩ := fun k hk => by
    obtain ⟨h1, h2, h3⟩ := h.at_.inElement h.made.made hys.1 hyr hk
    exact ⟨h1, h2, h3, hty.1⟩
  have hkl := h.length
  have hsmall := h.small
  have hat : AtBranches plan request owners pending (keyAt plan.program t.frames.val place)
      node.ty t (ks.map fun k => (⟨k, each.body⟩, ⟨k, y⟩)) none s.choosing := by
    refine ⟨h.at_.setting, h.at_.ok, hchoice, hopen, by rw [List.length_map]; omega, ?_, ?_,
      by simp⟩
    · intro b hb
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
      exact (h.body hk).1
    · intro b hb
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
      exact hel k hk
  have hrb := read_branches_spec (AreBranches.frames each.body y h.frames) hat
  step with hrb as ⟨sc, hscan⟩
  obtain ⟨hc, hn⟩ := hscan
  cases hneed : sc.need with
  | some pl =>
    rw [hneed] at hn
    obtain ⟨h1, h2, h3, h4⟩ := hn
    simp only [spec_ok]
    have hpl : Valid plan.program t.frames.val pl ∧
        (keyAt plan.program t.frames.val pl).Below (keyAt plan.program t.frames.val place) := by
      rcases h3 with h3 | ⟨b, hb, hb'⟩
      · simp at h3
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
        rcases hb' with rfl | rfl
        · exact ⟨(h.body hk).1, (h.body hk).2.1⟩
        · exact ⟨(hel k hk).valid, (hel k hk).below⟩
    refine ⟨hpl.1, hpl.2, h2, ⟨each, _, ks, h.term, ⟨h.made.list, h.made.made,
      h.made.consecutive, ?_⟩⟩, hst, h.needs fun α hα => by rw [hop]; exact h4 α hα⟩
    simp only [hop]
    exact ⟨h1, hc⟩
  | none =>
    rw [hneed] at hn
    simp only at hn ⊢
    cases hend : sc.choosing.«end» with
    | none => exact absurd hend hn
    | some a =>
      simp only
      have hf := fold_branches_spec h.at_.ok (alloc.vec.Vec.deref sc.choosing.unsettled)
        a (hc.wf a hend) (hc.typed a hend) (by rw [deref_val]; exact hc.scope)
        (by rw [deref_val]; exact hc.bodies)
      step with hf as ⟨r, hr, hrT, hre⟩
      obtain ⟨places, hrd, hpl⟩ := hc.reads
      have hlen : sc.choosing.reads.val.length < Usize.max := by
        have h1 := hpl _ h.at_.ok.agree
        rw [hend, List.append_nil] at h1
        have h2 := chooseReads_length (analysisAt t.entries.val) none
          (ks.map fun k => ((⟨k, each.body⟩ : Place), (⟨k, y⟩ : Place))) true
        rw [h1, List.length_map, ← hrd.length] at h2
        scalar_tac
      refine h.conclude hr hrT (by rw [deref_val]; exact hlen) (places := places)
        (by rw [deref_val]; exact hrd) fun α hα => ?_
      have hv := hc.value α hα
      have hp := hpl α hα
      rw [hend] at hv hp
      rw [List.append_nil] at hp
      rw [hop]
      simp only [eachOf]
      rw [hre, deref_val, hp, ← hv]

/-! ## The operators that walk -/

/-- The values of the bodies, when each entry of a body has such a value. -/
theorem body_values {K : Value → Prop} {body : Usize}
    (hK : ∀ e ∈ t.entries.val, e.place.term = body → ∀ v, e.analysis.outcome = .Value v → K v)
    {ks : List Usize} {vs : List Value}
    (h : List.Forall₂ (fun (pl : Place) v => ∃ e ∈ t.entries.val, e.place = pl ∧
      e.analysis.outcome = .Value v) (ks.map (⟨·, body⟩)) vs) : ∀ v ∈ vs, K v := by
  rw [List.forall₂_map_left_iff] at h
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  rw [List.forall₂_iff_get] at h
  obtain ⟨e, he, hp, ho⟩ := h.2 i (h.1 ▸ hi) hi
  exact hK e he (by rw [hp]) _ ho

/-- The values of the bodies have the kind of the body. -/
theorem body_kind (hok : TableIs plan request pending t) {body : Usize} {k : Specification.Kind}
    (hk : HasKind plan.program body k) : ∀ e ∈ t.entries.val, e.place.term = body →
      ∀ v, e.analysis.outcome = .Value v → ValueOfKind v k := by
  intro e he hp v hv
  exact entry_kind hok he (by rw [hp]; exact hk) v hv

/-- The values of the bodies are measures, when the body is. -/
theorem body_measure (hok : TableIs plan request pending t) {body : Usize}
    {P : MeasureType → Prop} (hm : HasMeasure plan.program body P) :
    ∀ e ∈ t.entries.val, e.place.term = body → ∀ v, e.analysis.outcome = .Value v →
      ∃ m : Measure, v = .Item (.Measure m) ∧ Exact m.magnitude := by
  intro e he hp v hv
  obtain ⟨n, m, hn, hT, -⟩ := hm
  obtain ⟨x, hx, -, hx2, -⟩ := (hok.typed e he n (by rw [hp]; exact hn) v hv).measure_of hT
  exact ⟨x, hx, hx2⟩

/-- What a list operator is of the values of the bodies, when all are values: an outcome of the
type of the operator. -/
def StrictlyIs (plan : Plan) (t : evaluation.table.Table) (place : Place) (node : Node)
    (es : alloc.vec.Vec Element) (strictly : Strictly) (K : Value → Prop) (f : List Val → Out) :
    Prop :=
  ∀ vs : Slice Value, vs.val.length = es.val.length → (∀ v ∈ vs.val, K v) →
    evaluation.steps.strict_value strictly vs ⦃ o => WfOutcome (placesOf plan.program t.frames.val) o ∧
      OutcomeIs plan.program t.frames.val (keyAt plan.program t.frames.val place) o node.ty ∧
      out o = f (vs.val.map val) ⦄

/-- The walk over the bodies has ended. -/
theorem strict_elements_spec
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    {w : Walk} (hw : WalkAt .Strict t.entries.val (ks.map (⟨·, each.body⟩)) w)
    (hend : w.reads.val.length = (ks.map (⟨·, each.body⟩ : Usize → Place)).length ∨
      w.stopped = true)
    {strictly : Strictly} {K : Value → Prop} {f : List Val → Out}
    (hK : ∀ e ∈ t.entries.val, e.place.term = each.body →
      ∀ v, e.analysis.outcome = .Value v → K v)
    (hstrict : StrictlyIs plan t place node es strictly K f)
    {rest : Analyses → Reading × List (Place × Bool)}
    (heq : ∀ α, rest α = (strict ((ks.map (⟨·, each.body⟩ : Usize → Place)).map α) f,
        primitiveReads α (ks.map (⟨·, each.body⟩)))) :
    (do
      let st ← evaluation.analyses.strict_all (alloc.vec.Vec.deref t.entries)
        (alloc.vec.Vec.deref w.reads)
      evaluation.steps.strict_analysis st strictly) ⦃ a =>
        Wf (placesOf plan.program t.frames.val) a ∧ OutcomeIs plan.program t.frames.val
          (keyAt plan.program t.frames.val place) a.outcome node.ty ∧
        ∃ places, Reads t.entries.val w.reads.val places ∧
          ∀ α, Agree t.entries.val α → rest α = (reading a, places) ⦄ := by
  have hok := h.at_.ok
  have hin := hw.inRange
  have hall := strict_all_spec _ hok.card (alloc.vec.Vec.deref t.entries)
    (alloc.vec.Vec.deref w.reads) (by simpa using hin) (by simpa using hok.wf)
  step with hall as ⟨st, hst⟩
  rw [deref_val, deref_val] at hst
  have hrs := analysesOf_reading hin
  have hread := hw.readUntil
  obtain ⟨places, hplaces, hended⟩ := hw.ended hend
  have hsa := strict_analysis_spec strictly hst (f := f)
    (Q := fun o => OutcomeIs plan.program t.frames.val
      (keyAt plan.program t.frames.val place) o node.ty) (fun _ => OutcomeIs.veto)
    (fun hv => by
      have hfa := hst.entries hw hend hv
      have hvs := hstrict (alloc.vec.Vec.deref st.values) (by
        rw [deref_val, ← hfa.length_eq, List.length_map, h.length]) (by
        rw [deref_val]; exact body_values hK hfa)
      simpa using hvs) (by rw [hrs]; exact hread)
  refine spec_mono hsa fun a ha => ?_
  obtain ⟨haw, haT, har⟩ := ha
  refine ⟨haw, haT, places, hplaces, fun α hα => ?_⟩
  obtain ⟨h1, h2⟩ := hended α hα
  rw [heq α, har, primitiveReads]
  simp only [StopsAt, EndsAt] at h1 h2 hread
  rw [h2, strict, strict, hrs, h1, hread]

theorem filter_strictly
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    (hsub : Subtype list.ty node.ty) (K : Value → Prop) :
    StrictlyIs plan t place node es (.Filter (alloc.vec.Vec.deref es)) K
      fun vs => .value (.list (keepElements (es.val.map Specification.element) vs)) := by
  intro vs hl _
  unfold evaluation.steps.strict_value
  simp only
  have hkept := kept_spec (alloc.vec.Vec.deref es) vs (by rw [deref_val, hl])
  step with hkept as ⟨v, hsl, hv⟩
  rw [deref_val] at hsl hv
  obtain ⟨hlen, hels⟩ := h.list.elements h.at_ h.value
  obtain ⟨hb, hi⟩ := h.list.below h.at_
  refine ⟨fun ks hks => by simp at hks, fun w hw => ?_, by simp [out, val, hv]⟩
  injection hw with hw
  subst hw
  exact ValueIs.lift (.list h.list.lists (hsl.length_le.trans hlen) fun e he =>
    hels e (hsl.subset he)) (fun _ hx => hx.trans hb) hsub (.inr hi)

theorem sort_keys {k : Specification.Kind} (hk : Ordered k) {vs : List Value}
    (h : ∀ v ∈ vs, ValueOfKind v k) : SortKeys vs := by
  simp only [Ordered, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine .inl fun v hv => ?_
    obtain ⟨i, rfl, hi⟩ := h v hv
    cases hi with
    | number hr => exact ⟨_, rfl, hr⟩
  · refine .inr (.inl fun v hv => ?_)
    obtain ⟨i, rfl, hi⟩ := h v hv
    cases hi with
    | ratio hr => exact ⟨_, rfl, hr⟩
  · refine .inr (.inr (.inr (.inl fun v hv => ?_)))
    obtain ⟨i, rfl, hi⟩ := h v hv
    cases hi with
    | date hd => exact ⟨_, rfl, hd⟩
  · refine .inr (.inr (.inr (.inr fun v hv => ?_)))
    obtain ⟨i, rfl, hi⟩ := h v hv
    cases hi with
    | time => exact ⟨_, rfl⟩

theorem sort_strictly
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    (hsub : Subtype list.ty node.ty) (descending : Bool) {K : Value → Prop}
    (hK : ∀ vs : List Value, (∀ v ∈ vs, K v) → SortKeys vs) :
    StrictlyIs plan t place node es (.Sort descending (alloc.vec.Vec.deref es)) K
      (sortOut descending (es.val.map Specification.element)) := by
  intro vs hl hvs
  unfold evaluation.steps.strict_value
  simp only
  have hsorted := sorted_spec descending (alloc.vec.Vec.deref es) vs (by rw [deref_val, hl])
    (hK _ hvs)
  step with hsorted as ⟨o, ho, hresult⟩
  rw [deref_val] at ho hresult
  obtain ⟨hlen, hels⟩ := h.list.elements h.at_ h.value
  obtain ⟨hb, hi⟩ := h.list.below h.at_
  rcases hresult with rfl | ⟨v, rfl, hm, hvl⟩
  · exact ⟨wf_computation _ _, OutcomeIs.veto, ho⟩
  refine ⟨wf_value _ _, fun w hw => ?_, ho⟩
  injection hw with hw
  subst hw
  exact ValueIs.lift (.list h.list.lists (hvl ▸ hlen) fun e he => hels e (hm e he))
    (fun _ hx => hx.trans hb) hsub (.inr hi)

theorem sum_strictly {total : Total} {owner : Option Usize}
    (hT : ∀ o, SumGives total owner o → OutcomeIs plan.program t.frames.val
      (keyAt plan.program t.frames.val place) o node.ty) :
    StrictlyIs plan t place node es (.Sum total owner) (SumTakes total) (sumOut total owner) := by
  intro vs _ hvs
  unfold evaluation.steps.strict_value
  simp only
  refine spec_mono (sum_of_spec (placesOf plan.program t.frames.val) total owner vs hvs)
    fun o ho => ?_
  exact ⟨ho.1, hT o ho.2.1, ho.2.2⟩

theorem product_strictly {kind : Amount} (hT : kindOfType node.ty = some (amountKind kind)) :
    StrictlyIs plan t place node es (.Product kind) (ValueOfKind · (amountKind kind))
      fun vs => if vs = [] then .veto (.computation .ListEmpty)
        else foldOut .Multiply (Specification.amount kind 1) vs := by
  intro vs _ hvs
  unfold evaluation.steps.strict_value
  simp only
  refine spec_mono (product_outcome_spec (placesOf plan.program t.frames.val) kind vs hvs)
    fun o ho => ?_
  exact ⟨ho.1, of_kind ho.2.1 hT, ho.2.2⟩

/-- What bodies of the type of indices of one row give. -/
def IsEntry (p : Program) (frames : List Frame) (x : IndexType) (v : Value) : Prop :=
  ∃ y : evaluation.values.Index, v = .Item (.Index y) ∧ IndexIs p frames y x

theorem body_entry {p : Program} {request : Request} {body : Usize} {P : IndexType → Prop}
    {t : evaluation.table.Table} {pending : List Place} {plan : Plan} (hp : plan.program = p)
    (hok : TableIs plan request pending t) (h : HasEntry p body P) :
    ∃ n x, p.terms.val[body.val]? = some n ∧ IsIndex n.ty x ∧ x.length.val ≤ 1 ∧ P x ∧
      ∀ e ∈ t.entries.val, e.place.term = body → ∀ v, e.analysis.outcome = .Value v →
        IsEntry p t.frames.val x v := by
  subst hp
  obtain ⟨n, x, hn, hx, h1, hP⟩ := h
  refine ⟨n, x, hn, hx, h1, hP, fun e he hb v hv => ?_⟩
  obtain ⟨i, rfl, hi⟩ := (hok.typed e he n (by rw [hb]; exact hn) v hv).item_of hx.1
  rw [hx.2] at hi
  cases hi with
  | @index y _ hy => exact ⟨y, rfl, hy⟩
  | _ h => simp [baseKind] at h

theorem unique_strictly {x : IndexType} (hlast : RangeLast x.key.val) (h1 : x.length.val ≤ 1)
    (hT : kindOfType node.ty = some .Boolean) :
    StrictlyIs plan t place node es .Unique (IsEntry plan.program t.frames.val x) uniqueOut := by
  intro vs _ hvs
  unfold evaluation.steps.strict_value
  simp only
  refine spec_mono (unique_spec hlast vs fun v hv => ?_) fun o ho => ?_
  · obtain ⟨y, rfl, hy⟩ := hvs v hv
    exact ⟨y, rfl, hy.length.trans h1, hy.keys⟩
  · refine ⟨?_, ?_, ho.1⟩
    · rcases ho.2 with rfl | ⟨b, rfl⟩
      · exact wf_computation _ _
      · exact wf_value _ _
    · refine of_kind (k := .Boolean) (fun v hv => ?_) hT
      rcases ho.2 with rfl | ⟨b, rfl⟩
      · simp at hv
      · cases hv
        exact ⟨_, rfl, .boolean⟩

theorem index_strictly {x y : IndexType} (hlast : RangeLast y.key.val) (h1 : x.length.val ≤ 1)
    (hxy : KeyFits x y) (hT : IsIndex node.ty y) (hlen : es.val.length ≤ y.length.val) :
    StrictlyIs plan t place node es .Index (IsEntry plan.program t.frames.val x) indexOut := by
  intro vs hl hvs
  unfold evaluation.steps.strict_value
  simp only
  have hs := index_spec (p := plan.program) (frames := t.frames.val) (T := y) hlast vs
    (by omega) fun v hv => by
      obtain ⟨z, rfl, hz⟩ := hvs v hv
      refine ⟨z, rfl, hz.length.trans h1, fun e he => ⟨?_, hxy.2 ▸ hz.keys e he⟩⟩
      obtain ⟨frame, d, g1, g2, g3⟩ := hz.rows e he
      exact ⟨frame, d, g1, g2, hxy.1 d g3⟩
  refine spec_mono hs fun o ho => ⟨?_, fun v hv => ?_, ho.1⟩
  · rcases ho.2 with rfl | rfl | ⟨z, rfl, -⟩
    · exact wf_computation _ _
    · exact wf_computation _ _
    · exact wf_value _ _
  · rcases ho.2 with rfl | rfl | ⟨z, rfl, hz⟩
    · simp at hv
    · simp at hv
    · cases hv
      exact .item hT.1 (by rw [hT.2]; exact .index hz)

/-- The mode of the walk of a list operator. -/
def modeOf : ListOperator → Mode
  | .Junction β => .Junction β
  | _ => .Strict

theorem mode_of_spec (op : ListOperator) : evaluation.elements.mode_of op ⦃ m => m = modeOf op ⦄ := by
  unfold evaluation.elements.mode_of
  cases op <;> simp [modeOf]

/-- A list operator that walks over its bodies. -/
def Walks : ListOperator → Prop
  | .Map => False
  | .Find _ => False
  | _ => True

theorem EachAt.walk
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    (hop : Walks each.operator) :
    WalkAt (modeOf each.operator) t.entries.val (ks.map (⟨·, each.body⟩)) s.walk := by
  have hs := h.made.state
  cases hc : each.operator <;> simp only [hc, Walks, modeOf] at hs hop ⊢
  all_goals exact hs

/-! ## The owner of a sum -/

/-- The term of the owner of a sum. -/
def totalOwner : ListOperator → Option Usize
  | .Sum (.Owned _ e) => some e
  | _ => none

theorem total_owner_spec (op : ListOperator) :
    evaluation.elements.total_owner op ⦃ o => o = totalOwner op ⦄ := by
  unfold evaluation.elements.total_owner
  cases op with
  | Sum total => cases total <;> simp [totalOwner]
  | _ => simp [totalOwner]

/-- What a list operator is over its elements, when its owner is read. -/
noncomputable def restOf (α : Analyses) (frame : Usize) (owner : Option Usize)
    (op : ListOperator) (es : List Thunk) (ks : List Usize) (body : Usize) :
    Reading × List (Place × Bool) :=
  match op with
  | .Sum total => (strict ((ks.map (⟨·, body⟩ : Usize → Place)).map α) (sumOut total owner),
      primitiveReads α (ks.map (⟨·, body⟩)))
  | _ => eachOf α frame op es ks body

theorem eachOf_alone {α : Analyses} {φ : Usize} {op : ListOperator} {ts : List Thunk}
    {ks : List Usize} {body : Usize} (h : totalOwner op = none) :
    eachOf α φ op ts ks body = restOf α φ none op ts ks body := by
  cases op with
  | Sum total => cases total <;> simp [totalOwner] at h <;> rfl
  | _ => rfl

theorem eachOf_owned {α : Analyses} {φ e : Usize} {op : ListOperator} {ts : List Thunk}
    {ks : List Usize} {body : Usize} (h : totalOwner op = some e) :
    eachOf α φ op ts ks body = match instanceOf (α ⟨φ, e⟩) with
      | none => (α ⟨φ, e⟩, [(⟨φ, e⟩, true)])
      | some w => headed α ⟨φ, e⟩ (restOf α φ (some w) op ts ks body) := by
  cases op with
  | Sum total =>
    cases total with
    | Owned family e' =>
      simp only [totalOwner, Option.some.injEq] at h
      subst h
      rfl
    | _ => simp [totalOwner] at h
  | _ => simp [totalOwner] at h

/-- The owner of a sum, whose entry is read. -/
structure OwnerAt (plan : Plan) (t : evaluation.table.Table) (place : Place) (node : Node) (each : Each)
    (o : evaluation.elements.Owner) : Prop where
  entry : match o.head with
    | none => o.owner = none ∧ totalOwner each.operator = none
    | some u => ∃ x e w, t.entries.val[u.val]? = some x ∧ x.place = ⟨place.frame, e⟩ ∧
        totalOwner each.operator = some e ∧ o.owner = some w ∧
        instanceOf (reading x.analysis) = some w
  typed : ∀ m e, totalOwner each.operator = some e → IsMeasure node.ty m →
    OwnerIs plan.program t.frames.val m o.owner

/-- What is concluded of a walk over the bodies that has ended. -/
theorem conclude_elements_spec
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    (hop : Walks each.operator) {w : Walk} {o : evaluation.elements.Owner}
    (ho : OwnerAt plan t place node each o)
    (hw : WalkAt (modeOf each.operator) t.entries.val (ks.map (⟨·, each.body⟩)) w)
    (hend : w.reads.val.length = (ks.map (⟨·, each.body⟩ : Usize → Place)).length ∨
      w.stopped = true) :
    evaluation.elements.conclude_elements t each.operator o (alloc.vec.Vec.deref es)
      (alloc.vec.Vec.deref w.reads) ⦃ a =>
        Wf (placesOf plan.program t.frames.val) a ∧ OutcomeIs plan.program t.frames.val
          (keyAt plan.program t.frames.val place) a.outcome node.ty ∧
        ∃ places, Reads t.entries.val w.reads.val places ∧ ∀ α, Agree t.entries.val α →
          restOf α place.frame o.owner each.operator (es.val.map Specification.element) ks each.body =
            (reading a, places) ⦄ := by
  unfold evaluation.elements.conclude_elements
  have hty := h.operator
  have hok := h.at_.ok
  cases hc : each.operator with
  | Map => simp [hc, Walks] at hop
  | Find y => simp [hc, Walks] at hop
  | Filter =>
    simp only [hc, modeOf, OperatorTyped] at hw hty ⊢
    exact strict_elements_spec h hw hend (body_kind hok hty.2) (filter_strictly h hty.1 _)
      (by simp [restOf, eachOf])
  | «Sort» descending =>
    simp only [hc, modeOf, OperatorTyped] at hw hty ⊢
    obtain ⟨hsub, ⟨k, hk, hbody⟩ | hbody⟩ := hty
    · exact strict_elements_spec h hw hend (body_kind hok hbody)
        (sort_strictly h hsub descending fun _ => sort_keys hk) (by simp [restOf, eachOf])
    · exact strict_elements_spec h hw hend (body_measure hok hbody)
        (sort_strictly h hsub descending fun _ hm => .inr (.inr (.inl hm))) (by simp [restOf, eachOf])
  | Sum total =>
    have hmeasure : (∃ P, HasMeasure plan.program each.body P) → ∀ e ∈ t.entries.val,
        e.place.term = each.body → ∀ v, e.analysis.outcome = .Value v →
          ValueOfKind (baseValue v) .Number := by
      rintro ⟨P, hb⟩ e he hp v hv
      obtain ⟨m, rfl, hm⟩ := body_measure hok hb e he hp v hv
      exact ⟨_, rfl, .number hm⟩
    have htyped := ho.typed
    cases total with
    | Amount kind =>
      simp only [hc, modeOf, OperatorTyped] at hw hty ⊢
      exact strict_elements_spec h hw hend (K := SumTakes (.Amount kind)) (body_kind hok hty.2)
        (sum_strictly fun _ hg => of_kind hg hty.1) (by simp [restOf])
    | Loose family =>
      simp only [hc, modeOf, OperatorTyped] at hw hty ⊢
      obtain ⟨m, hT, hf, hor⟩ := hty
      have hbody : ∃ P, HasMeasure plan.program each.body P := by
        rcases hor with ⟨-, hb⟩ | ⟨-, hb⟩ <;> exact ⟨_, hb⟩
      have hnone : o.owner = none := by
        have he := ho.entry
        cases hh : o.head with
        | none => rw [hh] at he; exact he.1
        | some u =>
          rw [hh, hc] at he
          obtain ⟨_, _, _, -, -, h0, -⟩ := he
          simp [totalOwner] at h0
      exact strict_elements_spec h hw hend (K := SumTakes (.Loose family))
        (hmeasure hbody) (sum_strictly fun _ hg => hg.outcomeIs hT hf.symm (by
          rw [hnone]
          rcases hor with ⟨hs, -⟩ | ⟨hs, -⟩
          · exact .unowned (.inr hs)
          · exact .unowned (.inl hs))) (by simp [restOf])
    | Owned family e =>
      simp only [hc, modeOf, OperatorTyped] at hw hty ⊢
      obtain ⟨m, hT, hf, -, hbody⟩ := hty
      exact strict_elements_spec h hw hend (K := SumTakes (.Owned family e))
        (hmeasure ⟨_, hbody⟩) (sum_strictly fun _ hg => hg.outcomeIs hT hf.symm
          (htyped m e (by rw [hc]; rfl) hT)) (by simp [restOf])
  | Product kind =>
    simp only [hc, modeOf, OperatorTyped] at hw hty ⊢
    exact strict_elements_spec h hw hend (body_kind hok hty.2) (product_strictly hty.1)
      (by simp [restOf, eachOf])
  | Unique =>
    simp only [hc, modeOf, OperatorTyped] at hw hty ⊢
    obtain ⟨n, x, hn, hx, h1, -, hbody⟩ := body_entry rfl hok hty.2
    exact strict_elements_spec h hw hend hbody
      (unique_strictly (rangeLast_of h.at_.setting.premises hn hx) h1 hty.1)
      (by simp [restOf, eachOf])
  | Index =>
    simp only [hc, modeOf, OperatorTyped] at hw hty ⊢
    obtain ⟨y, hy, hlen, hentry⟩ := hty
    obtain ⟨n, x, hn, hx, h1, hxy, hbody⟩ := body_entry rfl hok hentry
    obtain ⟨hels, -⟩ := h.list.elements h.at_ h.value
    exact strict_elements_spec h hw hend hbody
      (index_strictly (rangeLast_of h.at_.setting.premises h.at_.nodeAt hy) h1 hxy hy
        (hels.trans hlen)) (by simp [restOf, eachOf])
  | Junction β =>
    simp only [hc, modeOf, OperatorTyped] at hw hty ⊢
    have hin := hw.inRange
    have hread := hw.readUntil
    obtain ⟨places, hplaces, hended⟩ := hw.ended hend
    have hja := junction_analysis_spec _ hok.card β
      (alloc.vec.Vec.deref t.entries) (alloc.vec.Vec.deref w.reads) (by simpa using hin)
      (by simpa using hok.wf) (by rw [deref_val, deref_val]; exact hread)
    refine spec_mono hja fun a ha => ?_
    obtain ⟨haw, hab, har⟩ := ha
    rw [deref_val, deref_val] at har
    refine ⟨haw, of_kind (k := .Boolean) (fun v hv => ?_) hty.1, places, hplaces, fun α hα => ?_⟩
    · obtain ⟨b, rfl⟩ := hab v hv
      exact ⟨_, rfl, .boolean⟩
    · obtain ⟨h1, h2⟩ := hended α hα
      rw [har]
      simp only [StopsAt, EndsAt] at h1 h2 hread
      simp only [restOf, eachOf, junctionReads, junctionOf]
      rw [h2, junction, junction, h1, hread]

/-- A walk over the bodies reads what the rule of the operator does. -/
theorem EachAt.walk_needs
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    (hop : Walks each.operator) {o : evaluation.elements.Owner} (ho : OwnerAt plan t place node each o)
    {pl : Place} (hn : WalkNeeds (modeOf each.operator) t.entries.val
      (ks.map (⟨·, each.body⟩)) pl) : Needs plan request t place node.term pl := by
  refine h.needs fun α hα => ?_
  have hrest : ∀ owner, (restOf α place.frame owner each.operator (es.val.map element) ks
      each.body).2 = walkReads α (StopsAt (modeOf each.operator)) (EndsAt (modeOf each.operator))
        (ks.map (⟨·, each.body⟩)) := by
    intro owner
    cases hc : each.operator <;> simp only [hc, Walks] at hop <;> rfl
  obtain ⟨b, hb⟩ := hn α hα
  have hentry := ho.entry
  cases hh : o.head with
  | none =>
    rw [hh] at hentry
    exact ⟨b, by rw [eachOf_alone hentry.2, hrest]; exact hb⟩
  | some i =>
    rw [hh] at hentry
    obtain ⟨y, e, w, hy, hyp, hte, -, hyi⟩ := hentry
    have hαy : α ⟨place.frame, e⟩ = reading y.analysis := by
      rw [← hyp]; exact hα y (List.mem_of_getElem? hy)
    refine ⟨b, ?_⟩
    rw [eachOf_owned hte, hαy, hyi]
    simp only [headed]
    rw [hrest]
    exact List.mem_cons_of_mem _ hb

theorem walk_elements_spec
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    (hop : Walks each.operator) {o : evaluation.elements.Owner} (ho : OwnerAt plan t place node each o)
    (hst : hasFrames (.Elements s) = hasFrames state) :
    evaluation.elements.walk_elements plan.layout t each o u (alloc.vec.Vec.deref es) s ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.elements.walk_elements
  have hm := mode_of_spec each.operator
  step with hm as ⟨m, hme⟩
  subst hme
  have hro := walk_operands_spec h.at_.setting h.at_.ok (AreOperands.frames each.body h.frames)
    (fun pl hpl => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hpl
      exact (h.body hk).1) (h.walk hop)
  step with hro as ⟨r, hwk⟩
  obtain ⟨hr, hn⟩ := hwk
  cases hneed : r.need with
  | some pl =>
    rw [hneed] at hn
    obtain ⟨hmem, habs, hnd⟩ := hn
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
    simp only [spec_ok]
    obtain ⟨h1, h2, -⟩ := h.body hk
    refine ⟨h1, h2, habs, ⟨each, _, ks, h.term, ⟨h.made.list, h.made.made,
      h.made.consecutive, ?_⟩⟩, hst, h.walk_needs hop ho hnd⟩
    cases hc : each.operator <;> simp only [hc, Walks, modeOf] at hr hop ⊢
    all_goals exact hr
  | none =>
    rw [hneed] at hn
    simp only at hn ⊢
    have hce := conclude_elements_spec h hop ho hr hn
    step with hce as ⟨a, haw, haT, places, hplaces, hrule⟩
    have hsmall := h.small
    have hlen : r.walk.reads.val.length ≤ 1048576 := by
      have h1 := hr.le
      rw [List.length_map, h.length] at h1
      omega
    have hmax : 2097152 < Usize.max := by scalar_tac
    have hentry := ho.entry
    have hnew := list_read_room
    unfold evaluation.elements.owned_rest evaluation.elements.owned_reads
    cases hh : o.head with
    | none =>
      rw [hh] at hentry
      simp only [Std.bind_ok]
      have happ := append_reads_spec (alloc.vec.Vec.new Read)
        (alloc.vec.Vec.deref r.walk.reads) (by rw [deref_val]; simp)
      step with happ as ⟨v, hv⟩
      have hv' : v.val = r.walk.reads.val := by simpa using hv
      refine h.conclude haw haT (by rw [deref_val, hv']; omega) (places := places)
        (by rw [deref_val, hv']; exact hplaces) fun α hα => ?_
      rw [eachOf_alone hentry.2, ← hentry.1, hrule α hα]
    | some i =>
      rw [hh] at hentry
      obtain ⟨y, e, w, hy, hyp, hte, how, hyi⟩ := hentry
      simp only
      have hix := index_entry hy
      step with hix as ⟨y', hy'⟩
      subst hy'
      have hymem := List.mem_of_getElem? hy
      have hdep := dependent_spec _ h.at_.ok.card y'.analysis a (h.at_.ok.wf _ hymem) haw
      step with hdep as ⟨b, hbw, hbo, hbr⟩
      step as ⟨v, hv⟩
      have hv1 : v.val = [⟨i, true⟩] := by simpa using hv
      have happ := append_reads_spec v (alloc.vec.Vec.deref r.walk.reads)
        (by rw [deref_val, hv1, List.length_singleton]; omega)
      step with happ as ⟨v', hv'⟩
      rw [deref_val, hv1] at hv'
      refine h.conclude hbw (by rw [hbo]; exact haT)
        (by rw [deref_val, hv', List.length_append, List.length_singleton]; omega)
        (places := (⟨place.frame, e⟩, true) :: places) ?_ fun α hα => ?_
      · rw [deref_val, hv', ← hyp]
        simpa using (Reads.one hy).append hplaces
      · have hαy : α ⟨place.frame, e⟩ = reading y'.analysis := by rw [← hyp]; exact hα y' hymem
        rw [eachOf_owned hte, hαy, hyi]
        simp only
        rw [← how, hrule α hα, headed, hαy, hbr]

/-- 6.1, 6.2: the owner of a sum is a term of the scope, below the sum. -/
theorem EachAt.owner
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    {e : Usize} (he : totalOwner each.operator = some e) :
    (Valid plan.program t.frames.val ⟨place.frame, e⟩ ∧
      (keyAt plan.program t.frames.val ⟨place.frame, e⟩).Below
        (keyAt plan.program t.frames.val place)) ∧
    ∃ n m path, plan.program.terms.val[e.val]? = some n ∧ IsMeasure node.ty m ∧
      m.owned = .By path ∧ OwnerSpells plan.program e path := by
  obtain ⟨hsc, hrk, -⟩ := h.at_.eachOk h.term
  have hs := hsc.2.2.2.2
  have hr := hrk.2.2.2
  have hty := h.operator
  cases hc : each.operator with
  | Sum total =>
    cases total with
    | Owned family e' =>
      rw [hc] at he
      simp only [totalOwner, Option.some.injEq] at he
      subst he
      simp only [hc, OperatorTyped, OriginOf] at hs hr hty
      obtain ⟨m, hT, -, ⟨path, hp, hspells⟩, -⟩ := hty
      obtain ⟨n, hn, hns⟩ := hs.2
      exact ⟨⟨⟨frame, n, h.at_.frameAt, hn, h.at_.same.trans hns.1.symm⟩,
        (h.at_.below h.at_.frameAt rfl (le_refl _) hr).1⟩, n, m, path, hn, hT, hp, hspells⟩
    | _ => simp [hc, totalOwner] at he
  | _ => simp [hc, totalOwner] at he

/-- 7.10: a sum whose owner is read before its elements. -/
theorem owned_elements_spec
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    (hop : Walks each.operator) {e : Usize} (he : totalOwner each.operator = some e)
    (hst : hasFrames (.Elements s) = hasFrames state) :
    evaluation.elements.owned_elements plan.layout t each ⟨place.frame, e⟩ u (alloc.vec.Vec.deref es) s
      ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.elements.owned_elements
  have hone : 1 < Usize.max := by scalar_tac
  obtain ⟨⟨hv, hb⟩, n, m, path, hn, hT, hown, hspells⟩ := h.owner he
  have hfind := find_spec h.at_.setting h.at_.ok hv
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨hv, hb, ho, ⟨each, _, ks, h.term, h.made⟩, hst, h.needs fun α _ => ⟨true, ?_⟩⟩
    rw [eachOf_owned he]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_self
  | some i =>
    obtain ⟨y, hy, hyp⟩ := ho
    simp only
    have hix := index_entry hy
    step with hix as ⟨y', hy'⟩
    subst hy'
    have hymem := List.mem_of_getElem? hy
    have hio := instance_of_spec y'.analysis
    step with hio as ⟨o1, ho1⟩
    obtain ⟨hno, hsome⟩ := owner_head hn
      (h.at_.ok.typed y' hymem n (by rw [hyp]; exact hn)) hspells
    cases o1 with
    | none =>
      simp only
      have hnew := list_read_room
      step as ⟨v, hv'⟩
      have hv1 : v.val = [⟨i, true⟩] := by simpa using hv'
      refine h.conclude (h.at_.ok.wf _ hymem) (fun w hw => absurd hw (hno ho1.symm w))
        (by rw [deref_val, hv1, List.length_singleton]; exact hone)
        (places := [(⟨place.frame, e⟩, true)]) ?_ fun α hα => ?_
      · rw [deref_val, hv1, ← hyp]
        exact Reads.one hy
      · have hαy : α ⟨place.frame, e⟩ = reading y'.analysis := by rw [← hyp]; exact hα y' hymem
        rw [eachOf_owned he, hαy, ← ho1]
    | some w =>
      simp only
      obtain ⟨-, d, -, -, hd, -, howner⟩ := hsome w ho1.symm
      refine walk_elements_spec h hop ⟨⟨y', e, w, hy, hyp, he, rfl, ho1.symm⟩, ?_⟩ hst
      intro m' e' _ hT'
      have : m' = m := by
        have h1 := hT'.2.symm.trans hT.2
        simpa using h1
      rw [this]
      exact howner m hown (path_declarer h.at_.formed (base_measureOf hT.2) hown hd)

theorem walk_of_elements_spec
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    (hop : Walks each.operator) (hst : hasFrames (.Elements s) = hasFrames state) :
    evaluation.elements.walk_of_elements plan.layout t each place.frame u (alloc.vec.Vec.deref es) s
      ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.elements.walk_of_elements evaluation.steps.place_in
  have hto := total_owner_spec each.operator
  step with hto as ⟨o, ho⟩
  subst ho
  cases hc : totalOwner each.operator with
  | none =>
    simp only [Std.bind_ok]
    exact walk_elements_spec h hop ⟨⟨rfl, hc⟩, fun m e he => by simp [hc] at he⟩ hst
  | some e =>
    simp only [Std.bind_ok]
    exact owned_elements_spec h hop hc hst

/-! ## List operators -/

theorem each_element_spec
    (h : EachAt plan request owners pending t place frame node scope each u x list es ks s)
    (hst : hasFrames (.Elements s) = hasFrames state) :
    evaluation.elements.each_element plan.layout t each place.frame u (alloc.vec.Vec.deref es) s ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.elements.each_element
  have hw := walk_of_elements_spec h (state := state)
  cases hc : each.operator with
  | Map => exact map_spec h hc
  | Find y => exact find_element_spec h hc hst
  | _ => exact hw (by rw [hc]; trivial) hst

/-- Nothing is read yet of the frames of a list operator. -/
theorem elements_from_spec (p : Program) (frames : List Frame) (entries : List Entry)
    (first : Usize) :
    evaluation.elements.elements_from first ⦃ s => s.first = first ∧ s.walk.reads.val = [] ∧
      (∀ mode ps, WalkAt mode entries ps s.walk) ∧ s.choosing.«end» = none ∧
      ∀ key T ps d, ChoiceAt p frames key T entries ps d s.choosing ⦄ := by
  unfold evaluation.elements.elements_from
  obtain ⟨w, hw, hwe⟩ := spec_imp_exists
    (show evaluation.walks.no_operands ⦃ w => w.reads.val = [] ⦄ by unfold evaluation.walks.no_operands; simp)
  obtain ⟨c, hc, hce⟩ := spec_imp_exists
    (show evaluation.choices.no_branches ⦃ c => c.«end» = none ⦄ by unfold evaluation.choices.no_branches; simp)
  have hwk := fun mode ps => no_operands_spec mode entries ps
  have hch := fun key T ps d => no_branches_spec p frames key T entries ps d
  rw [hw] at hwk
  rw [hc] at hch
  rw [hw, hc]
  simp only [Std.bind_ok, spec_ok] at hwk hch ⊢
  exact ⟨trivial, hwe, hwk, hce, fun key T ps d => (hch key T ps d).1⟩

/-- The state of a list operator whose list has a value is of its frames, or its start. -/
theorem state_each {each : Each} (ht : node.term = .Each each)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    state = .Start ∨ ∃ s ts ks, state = .Elements s ∧
      ElementsIn plan.program t.frames.val t.entries.val place node each ts ks s := by
  cases state with
  | Start => exact .inl rfl
  | Walk w => obtain ⟨_, _, hw, -⟩ := hst; simp [ht, walkOf] at hw
  | Choice c => obtain ⟨d, bs, hw, -⟩ := hst; simp [ht] at hw
  | Refining r => obtain ⟨_, hw, -⟩ := hst; simp [ht] at hw
  | Headed w => obtain ⟨_, hw, -⟩ := hst; simp [ht, HeadedAt] at hw
  | Elements s =>
    obtain ⟨each', ts, ks, he, hin⟩ := hst
    rw [ht] at he
    cases he
    exact .inr ⟨s, ts, ks, rfl, hin⟩

theorem each_of_spec (h : At plan request owners pending t place frame node scope)
    (ht : node.term = .Each each) (hl : ListAt plan t place node each.list u x list)
    (hv : x.analysis.outcome = .Value (.List es))
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.elements.each_of plan.layout t each place.frame u (alloc.vec.Vec.deref es) state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.elements.each_of
  have hlist : ∀ α, Agree t.entries.val α →
      (α ⟨place.frame, each.list⟩).outcome = .value (.list (es.val.map Specification.element)) := by
    intro α hα
    simp [hl.agree hα, reading, out, hv, val]
  rcases state_each ht hst with rfl | ⟨s, ts, ks, rfl, hin⟩
  · simp only
    have hcopied := copied_spec (alloc.vec.Vec.deref es)
    step with hcopied as ⟨v, hve⟩
    rw [deref_val] at hve
    obtain ⟨hlen, hels⟩ := hl.elements h hv
    refine ⟨rfl, frame, each, list, rfl, ⟨h.frameAt, h.nodeAt, ht, h.same, hl.listAt, ?_, ?_⟩, ?_⟩
    · rw [hve]; exact hlen
    · rw [hve]; exact hels
    · rw [hve]; exact hlist
  · simp only
    have hts : ts = es.val.map Specification.element := by
      have h1 := hin.list _ h.ok.agree
      rw [hlist _ h.ok.agree] at h1
      simp only [Out.value.injEq, Val.list.injEq] at h1
      exact h1.symm
    subst hts
    exact each_element_spec ⟨h, ht, hl, hv, hin⟩ rfl

/-- 7.10, 10.3: a list operator. -/
theorem each_list_spec (h : At plan request owners pending t place frame node scope)
    (ht : node.term = .Each each)
    (hst : StateOk plan.program request t.frames.val t.entries.val place node state) :
    evaluation.elements.each_list plan.layout t each ⟨place.frame, each.list⟩ state ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.elements.each_list
  have hpart : each.list ∈ parts node.term := by rw [ht]; simp [parts]
  obtain ⟨hv, hb, -⟩ := h.part hpart
  obtain ⟨-, -, n, hn, hne, -⟩ := h.eachOk ht
  have hfind := find_spec h.setting h.ok hv
  step with hfind as ⟨o, ho⟩
  cases o with
  | none =>
    simp only [spec_ok]
    refine ⟨hv, hb, ho, hst, rfl, fun more α a reads _ _ hrule => ?_⟩
    rw [ht] at hrule
    simp only [Rule, EachRule] at hrule
    split at hrule
    · obtain ⟨_, -, -, rfl⟩ := hrule
      exact ⟨true, List.mem_cons_self⟩
    · obtain ⟨-, rfl⟩ := hrule
      exact ⟨true, List.mem_cons_self⟩
  | some u =>
    obtain ⟨x, hx, hxp⟩ := ho
    have hl : ListAt plan t place node each.list u x n := ⟨hpart, hn, hne, hx, hxp⟩
    simp only
    have hix := index_entry hx
    step with hix as ⟨x', hx'⟩
    subst hx'
    cases ho : x'.analysis.outcome with
    | Veto r =>
      simp only
      refine list_veto_spec h hx (by simp [ho]) fun α hα => ?_
      rw [ht, hxp]
      simp only [Rule, EachRule, hl.agree hα]
      simp [reading, out, ho]
    | Value v =>
      cases v with
      | Item i => exact absurd ho (hl.no_item h.ok i)
      | List es => exact each_of_spec h ht hl ho hst

end Lemma.Proofs
