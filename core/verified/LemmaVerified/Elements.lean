import LemmaVerified.Steps

/-! The rules of lists (`core/src/evaluation.rs`): literals, ends and list operators. -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables walks choices evaluation Rules

variable {plan : Plan} {request : Request} {owners : List intake.Owner} {pending : List Place}
  {t : tables.Table} {place : Place} {frame : Frame} {node : Node} {scope : Scope} {state : State}

/-! ## List literals -/

/-- A part of a term is an element of a list at the place of the term. -/
theorem At.element (h : At plan request owners pending t place frame node scope) {a : Usize}
    (ha : a ∈ parts node.term) {n : Node} (hn : plan.program.terms.val[a.val]? = some n)
    (hT : ItemFits n.ty node.ty) :
    ElementIs plan.program t.frames.val (keyAt plan.program t.frames.val place)
      (.Place ⟨place.frame, a⟩) node.ty.base := by
  obtain ⟨hv, hb, hi⟩ := h.part ha
  exact .place ⟨hv, hb, ⟨n, hn, hT.1, hT.2.2⟩, fun _ _ => hi⟩

/-- 7.10: a list literal. -/
theorem list_literal_spec (h : At plan request owners pending t place frame node scope)
    {es : alloc.vec.Vec Usize} (ht : node.term = .List es) :
    (do
      let v ← lists.literal place.frame (alloc.vec.Vec.deref es)
      let a ← analyses.settled (.List v)
      evaluation.alone a) ⦃ r => StepOk plan request t place node state r ⦄ := by
  have hty := h.typed
  simp only [Typed, ht] at hty
  obtain ⟨hl, hlen, helems⟩ := hty
  have hlit := literal_elements_spec place.frame (alloc.vec.Vec.deref es)
  step with hlit as ⟨v, hv⟩
  rw [deref_val] at hv
  have hu := settled_spec (placesOf plan.program t.frames.val) (.List v)
  step with hu as ⟨a, ha, haw, hao⟩
  unfold evaluation.alone
  simp only [spec_ok]
  refine ⟨haw, fun w hw => ?_, [], by simpa using Reads.nil _, fun α _ => ?_⟩
  · rw [hao] at hw
    injection hw with hw
    subst hw
    refine .list hl (by rw [hv, List.length_map]; exact hlen) fun x hx => ?_
    rw [hv, List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨n, hn, hfit⟩ := helems e he
    exact h.element (by rw [ht]; exact he) hn hfit
  · rw [ht, ha]
    refine ⟨?_, by simp⟩
    simp only [val, hv, List.map_map]
    rfl

/-! ## What a rule reads after its list -/

theorem append_list_reads_spec (rs : alloc.vec.Vec Read) (more : Slice Read)
    (h : rs.val.length + more.val.length ≤ Usize.max) :
    evaluation.append_reads rs more ⦃ r => r.val = rs.val ++ more.val ⦄ := by
  unfold evaluation.append_reads evaluation.append_reads_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Read × Usize) => more.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ more.val.length ∧ q.1.val = rs.val ++ more.val.take q.2.val)
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold evaluation.append_reads_loop.body
    simp only at hi hv ⊢
    split_ifs with hc
    · have hi' : i.val < more.val.length := by scalar_tac
      have hlen : v.val.length = rs.val.length + i.val := by
        rw [hv, List.length_append, List.length_take]; omega
      unfold evaluation.append_read
      step as ⟨c, hce⟩
      have : v.length < Usize.max := by scalar_tac
      step as ⟨v', hv'⟩
      step as ⟨i', hi''⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hv', hv, hi'', List.take_succ_eq_append_getElem hi', hce, List.append_assoc]
    · have : i.val = more.val.length := by scalar_tac
      simpa [this] using hv
  · simp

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
      (Rules.dependent (reading x.analysis) (reading rest)) ((x.place, true) :: places)
      node.term) :
    evaluation.conclude_list t u rest rs ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.conclude_list
  have hix := index_entry hx
  step with hix as ⟨x', hx'⟩
  subst hx'
  have hdep := dependent_spec _ h.ok.card x'.analysis rest
    (h.ok.wf _ (List.mem_of_getElem? hx)) hw
  step with hdep as ⟨a, haw, hao, har⟩
  have := list_read_room
  step as ⟨v, hv⟩
  have happ := append_list_reads_spec v rs (by simp [hv]; scalar_tac)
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
      let a ← answers.Analysis.Insts.CoreCloneClone.clone x.analysis
      let v ← tables.with_read (alloc.vec.Vec.new Read) u true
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
structure ListAt (plan : Plan) (t : tables.Table) (place : Place) (node : Node) (l u : Usize)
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
      ∀ e ∈ es.val, ElementIs plan.program t.frames.val (keyOf list frame) e list.ty.base := by
  have := h.ok.typed x (List.mem_of_getElem? hl.entry) list (by rw [hl.place]; exact hl.listAt) _ hv
  rw [hl.place, keyAt_eq (pl := ⟨place.frame, l⟩) h.frameAt hl.listAt] at this
  cases this with
  | list _ h1 h2 => exact ⟨h1, h2⟩

theorem ListAt.below (hl : ListAt plan t place node l u x list)
    (h : At plan request owners pending t place frame node scope) :
    (keyOf list frame).Below (keyAt plan.program t.frames.val place) ∧
      (keyOf list frame).inst = (keyAt plan.program t.frames.val place).inst := by
  have := (h.part hl.part).2
  rwa [keyAt_eq (pl := ⟨place.frame, l⟩) h.frameAt hl.listAt] at this

/-! ## The ends of a list -/

theorem not_row_or {T : Base} : (∀ d, T ≠ .Row d) ∨ ∃ d, T = .Row d := by
  by_cases hd : ∃ d, T = .Row d
  · exact .inr hd
  · exact .inl fun d hdT => hd ⟨d, hdT⟩

theorem force_spec (h : At plan request owners pending t place frame node scope)
    (hl : ListAt plan t place node l u x list) {e : Element}
    (he : ElementIs plan.program t.frames.val (keyOf list frame) e list.ty.base)
    (hfit : ElementFits list.ty node.ty) (hst : hasFrames state = false)
    (hrule : ∀ α, Agree t.entries.val α → Rule plan.program request t.frames.val α place
      (Rules.dependent (reading x.analysis) (Rules.force α (Rules.element e)).1)
      ((x.place, true) :: (Rules.force α (Rules.element e)).2) node.term) :
    evaluation.force plan.layout t u e ⦃ r => StepOk plan request t place node state r ⦄ := by
  unfold evaluation.force
  obtain ⟨hbelow, hinst⟩ := hl.below h
  cases he with
  | @ready i _ hi =>
    simp only
    step as ⟨i', hi'⟩
    subst hi'
    have hu := settled_spec (placesOf plan.program t.frames.val) (.Item i')
    step with hu as ⟨a, ha, haw, hao⟩
    unfold walks.no_operands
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
    unfold evaluation.project_field
    have hfind := find_spec h.setting h.ok hp.valid
    step with hfind as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok]
      exact ⟨hp.valid, hp.below.trans hbelow, ho, trivial, hst.symm⟩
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
        refine entry_typed h.ok hymem (hyp ▸ ⟨n, hn, ?_, baseFits_trans hnb hfit.2.2⟩)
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
    evaluation.end plan.layout t last ⟨place.frame, list⟩ ⦃ r =>
      StepOk plan request t place node state r ⦄ := by
  unfold evaluation.end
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
    exact ⟨hv, hb, ho, trivial, hst.symm⟩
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
        unfold evaluation.force_end
        step as ⟨b, hbe⟩
        have hbe' : b = true ↔ es.val = [] := by
          rw [hbe]; simp
        split_ifs with hc
        · have hnil := hbe'.mp hc
          have hf := fixed_spec (placesOf plan.program t.frames.val)
            (.Computation .ListEmpty) (fun ks hk => by simp at hk)
          step with hf as ⟨a, ha, haw, hao⟩
          unfold walks.no_operands
          simp only [Std.bind_ok]
          refine conclude_list_spec h hx haw (by rw [hao]; exact OutcomeIs.veto)
            (by simp; scalar_tac) (places := []) (by simpa using Reads.nil _) fun α hα => ?_
          rw [ht, hxp, ha]
          simp only [Rule, EndRule, hl.agree hα, hval, hnil]
          cases last <;> simp [why]
        · have hne : es.val ≠ [] := fun h0 => hc (hbe'.mpr h0)
          have hpos := List.length_pos_iff.mpr hne
          have hidx : evaluation.end_index last (Slice.len (alloc.vec.Vec.deref es)) ⦃ i =>
              i.val = if last = true then es.val.length - 1 else 0 ⦄ := by
            unfold evaluation.end_index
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
          refine force_spec h hl (hes e (List.mem_of_getElem? he')) hfit hst fun α hα => ?_
          rw [ht, hxp]
          simp only [Rule, EndRule, hl.agree hα, hval]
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
          rw [hend]
          exact ⟨rfl, rfl⟩

end Lemma.Proofs
