import Proofs.Table

/-! How frames are made (`core/src/evaluation/frames.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout evaluation.table Specification

/-! ## Specification and more frames -/

theorem definitionAt_extend {p : Program} {frames : List Frame} {φ : Usize} {d : Definition}
    (more : List Frame) (h : definitionAt p frames φ = some d) :
    definitionAt p (frames ++ more) φ = some d := by
  unfold definitionAt at h ⊢
  cases hf : frames[φ.val]? with
  | none => rw [hf] at h; simp at h
  | some f => rw [get_extend more hf]; rw [hf] at h; exact h

theorem instance_extend {p : Program} {frames : List Frame} {i d : Usize} {o : Origin}
    {outer : List Binding} {part : Option Usize} (more : List Frame)
    (h : IsInstance p frames i d o outer part) : IsInstance p (frames ++ more) i d o outer part := by
  obtain ⟨definition, k, f, g, h1, h2, h3, h4, rest⟩ := h.exists'
  exact ⟨definition, k, f, g, h1, h2, get_extend more h3, get_extend more h4, rest⟩

theorem root_extend {p : Program} {frames : List Frame} (more : List Frame)
    (h : IsRoot p frames) : IsRoot p (frames ++ more) := by
  obtain ⟨f, hf, rest⟩ := h.root
  exact ⟨⟨f, get_extend more hf, rest⟩, instance_extend more h.instance'⟩

theorem predicate_extend {frames : List Frame} {k : Usize} {place : Place} {scope : Usize}
    {v : Val} (more : List Frame) (h : IsPredicate frames k place scope v) :
    IsPredicate (frames ++ more) k place scope v := by
  obtain ⟨f, g, h1, h2, rest⟩ := h
  exact ⟨f, g, get_extend more h1, get_extend more h2, rest⟩

theorem rows_extend {p : Program} {frames : List Frame} {is : List Usize} {d : Usize}
    {place : Place} {outer : List Binding} {rows : List Usize} (more : List Frame)
    (h : AreRows p frames is d place outer rows) :
    AreRows p (frames ++ more) is d place outer rows :=
  ⟨h.1, fun j i n hi hn => instance_extend more (h.2 j i n hi hn)⟩

theorem element_extend {frames : List Frame} {k : Usize} {place : Place} {j scope : Usize}
    {e : Thunk} (more : List Frame) (h : IsElement frames k place j scope e) :
    IsElement (frames ++ more) k place j scope e := by
  obtain ⟨f, g, h1, h2, rest⟩ := h
  exact ⟨f, g, get_extend more h1, get_extend more h2, rest⟩

theorem elements_extend {frames : List Frame} {ks : List Usize} {place : Place} {scope : Usize}
    {es : List Thunk} (more : List Frame) (h : AreElements frames ks place scope es) :
    AreElements (frames ++ more) ks place scope es :=
  ⟨h.1, fun j k e hk he => element_extend more (h.2 j k e hk he)⟩

theorem ownedBy_extend {p : Program} {frames : List Frame} {w d : Usize} (more : List Frame)
    (h : OwnedBy p frames w d) : OwnedBy p (frames ++ more) w d := by
  obtain ⟨f, s, h1, h2⟩ := h
  exact ⟨f, s, get_extend more h1, h2⟩

theorem givenMeasure_extend {p : Program} {frames : List Frame} {α : Analyses} {place : Place}
    {offset : I64} {family : Usize} {owner : Option Usize} {g : Given} {a : Reading}
    {reads : List (Place × Bool)} (more : List Frame)
    (h : GivenMeasure p frames α place offset family owner g a reads) :
    GivenMeasure p (frames ++ more) α place offset family owner g a reads := by
  unfold GivenMeasure at h ⊢
  cases owner with
  | none => exact h
  | some e =>
    simp only at h ⊢
    cases hi : instanceOf (α ⟨place.frame, e⟩) with
    | none => rw [hi] at h; exact h
    | some w =>
      rw [hi] at h
      obtain ⟨d, h1, h2⟩ := h
      exact ⟨d, ownedBy_extend more h1, h2⟩

theorem Rule_extend {p : Program} {request : Request} {frames : List Frame} {α : Analyses}
    {place : Place} {a : Reading} {reads : List (Place × Bool)} {t : Term} (more : List Frame)
    (h : Rule p request frames α place a reads t) :
    Rule p request (frames ++ more) α place a reads t := by
  cases t with
  | Parameter x =>
    obtain ⟨f, definition, parameter, h1, h2, h3, h4⟩ := h
    refine ⟨f, definition, parameter, get_extend more h1, definitionAt_extend more h2, h3, ?_⟩
    rcases h4 with h4 | ⟨v, k, h5, h6, h7, h8⟩
    · exact .inl h4
    · exact .inr ⟨v, k, h5, h6, predicate_extend more h7, h8⟩
  | Read l =>
    obtain ⟨f, definition, g, h1, h2, h3⟩ := h
    exact ⟨f, definition, g, get_extend more h1, definitionAt_extend more h2, h3⟩
  | Given x =>
    obtain ⟨f, definition, parameter, h1, h2, h3, h4⟩ := h
    refine ⟨f, definition, parameter, get_extend more h1, definitionAt_extend more h2, h3, ?_⟩
    have key : ∀ g, (∀ rows, g ≠ .Rows rows) →
        (match measureOf parameter.declared with
          | some m => GivenMeasure p frames α place (offsetOf request.instant) m.family
              parameter.owner g a reads
          | none => a = constant (givenOut ⟨0#usize, none, fun _ => 0,
              offsetOf request.instant⟩ g) ∧ reads = []) →
        match measureOf parameter.declared with
          | some m => GivenMeasure p (frames ++ more) α place (offsetOf request.instant) m.family
              parameter.owner g a reads
          | none => a = constant (givenOut ⟨0#usize, none, fun _ => 0,
              offsetOf request.instant⟩ g) ∧ reads = [] := by
      intro g _ hg
      cases hm : measureOf parameter.declared with
      | none => rw [hm] at hg; exact hg
      | some m => rw [hm] at hg; exact givenMeasure_extend more hg
    cases hg : Specification.provided request f x with
    | none => rw [hg] at h4; exact h4
    | some g =>
      rw [hg] at h4
      cases g with
      | Item i => exact key _ (by simp) h4
      | List is => exact key _ (by simp) h4
      | Rows rows =>
        obtain ⟨h5, d, is, h6, h7, h8⟩ := h4
        exact ⟨h5, d, is, h6, rows_extend more h7, h8⟩
  | Binder k =>
    obtain ⟨f, b, h1, h2⟩ := h
    exact ⟨f, b, get_extend more h1, h2⟩
  | Implicit g =>
    obtain ⟨f, b, h1, h2⟩ := h
    exact ⟨f, b, get_extend more h1, h2⟩
  | Project e label ds =>
    simp only [Rule, ProjectRule] at h ⊢
    cases hi : instanceOf (α ⟨place.frame, e⟩) with
    | none => rw [hi] at h; exact h
    | some i =>
      rw [hi] at h
      obtain ⟨definition, f, h1, h2⟩ := h
      exact ⟨definition, f, definitionAt_extend more h1, h2⟩
  | Apply application =>
    obtain ⟨f, i, h1, h2, h3, h4⟩ := h
    exact ⟨f, i, get_extend more h1, h2, h3, instance_extend more h4⟩
  | Boolean _ => exact h
  | Number _ => exact h
  | Ratio _ => exact h
  | Primitive _ _ => exact h
  | Junction _ _ => exact h
  | Choose _ _ => exact h
  | Veto _ _ => exact h
  | Probe _ => exact h
  | List _ => exact h
  | End _ _ => exact h
  | Own =>
    obtain ⟨f, h1, h2⟩ := h
    exact ⟨f, get_extend more h1, h2⟩
  | Quantity q =>
    simp only [Rule, QuantityRule] at h ⊢
    cases ho : q.owner with
    | none => rw [ho] at h; exact h
    | some e =>
      rw [ho] at h
      simp only at h ⊢
      cases hi : instanceOf (α ⟨place.frame, e⟩) with
      | none => rw [hi] at h; exact h
      | some w =>
        rw [hi] at h
        obtain ⟨d, h1, h2⟩ := h
        exact ⟨d, ownedBy_extend more h1, h2⟩
  | Magnitude m =>
    simp only [Rule, MagnitudeRule] at h ⊢
    split at h
    · obtain ⟨d, h1, h2⟩ := h
      exact ⟨d, ownedBy_extend more h1, h2⟩
    · exact h
    · exact h
  | Sized _ _ _ => exact h
  | Text _ => exact h
  | Date _ => exact h
  | Time _ => exact h
  | Instant => exact h
  | Each each =>
    simp only [Rule, EachRule] at h ⊢
    split at h
    · rename_i es ho
      obtain ⟨ks, h1, h2⟩ := h
      exact ⟨ks, elements_extend more h1, h2⟩
    · exact h

/-! ## Frames and more frames -/

variable {p : Program} {layout : Layout} {request : Request} {pending : List Place}
  {frames : List Frame}

theorem _root_.Lemma.Specification.BindingsOk.extend {outer : List Binding} (h : BindingsOk p frames outer)
    (more : List Frame) : BindingsOk p (frames ++ more) outer where
  count := h.count
  bound g pl hg := by
    obtain ⟨i, h1, h2, h3⟩ := h.bound g pl hg
    exact ⟨i, h1, h2.extend more, h3⟩

theorem _root_.Lemma.Specification.VariablesOk.extend {depth inst : Nat} {vs : List Variable}
    {ls : List planning.ranking.Level} {bs : List Bound}
    (h : VariablesOk p frames depth inst vs ls bs) (more : List Frame) :
    VariablesOk p (frames ++ more) depth inst vs ls bs where
  count := h.count
  covered := h.covered
  bound k b v l hb hv hl := (h.bound k b v l hb hv hl).extend more

theorem _root_.Lemma.Specification.DepthOk.extend {i : Nat} {frame : Frame} {scope : Scope} (more : List Frame)
    (h : DepthOk frames i frame scope) : DepthOk (frames ++ more) i frame scope where
  provider := h.provider
  application := h.application
  row d pl j hd ho := by
    obtain ⟨caller, h1, h2⟩ := h.row d pl j hd ho
    exact ⟨caller, get_extend more h1, h2⟩
  predicate pl ho := by
    obtain ⟨caller, h1, h2⟩ := h.predicate pl ho
    exact ⟨caller, get_extend more h1, h2⟩
  element pl j ho := by
    obtain ⟨caller, h1, h2⟩ := h.element pl j ho
    exact ⟨caller, get_extend more h1, h2⟩
  bindings := h.bindings
  within := h.within
  first := h.first
  root := h.root

theorem _root_.Lemma.Specification.FrameOk.extend {i : Nat} {frame : Frame} {scope : Scope} (more : List Frame)
    (h : FrameOk p frames i frame scope) : FrameOk p (frames ++ more) i frame scope where
  atScope := h.atScope
  instance' d hd := by
    obtain ⟨inst, definition, h1, rest⟩ := h.instance' d hd
    exact ⟨inst, definition, get_extend more h1, rest⟩
  own := h.own
  bindings := h.bindings.extend more
  bounds := h.bounds.extend more
  deep := h.deep.extend more

theorem _root_.Lemma.Specification.IsMade.extend {i : Nat} {d : Usize} {origin : Origin} {part : Option Usize}
    (more : List Frame) (h : IsMade p request frames i d origin part) :
    IsMade p request (frames ++ more) i d origin part := by
  cases origin with
  | Root => exact h
  | Application place =>
    obtain ⟨node, app, caller, h1, h2, h3, h4, rest⟩ := h
    exact ⟨node, app, caller, h1, h2, h3, get_extend more h4, rest⟩
  | Row place j =>
    obtain ⟨caller, d', df, x, pm, n, m, h1, rest⟩ := h
    exact ⟨caller, d', df, x, pm, n, m, get_extend more h1, rest⟩
  | Predicate _ => exact h
  | Element _ _ => exact h

theorem _root_.Lemma.Specification.Made.extend {i : Nat} {frame : Frame} (more : List Frame)
    (h : Made p request frames i frame) : Made p request (frames ++ more) i frame := by
  unfold Made at h ⊢
  cases hs : scopeAt p frame with
  | none => rw [hs] at h; exact h
  | some scope =>
    rw [hs] at h
    cases scope with
    | Root => exact h
    | Definition d => exact IsMade.extend more h
    | Provider d =>
      obtain ⟨h1, j, f, h2, h3⟩ := h
      exact ⟨h1.extend more, j, f, get_extend more h2, h3⟩
    | Predicate d x =>
      obtain ⟨pl, c, df, pm, h1, h2, rest⟩ := h
      exact ⟨pl, c, df, pm, h1, get_extend more h2, rest⟩
    | Body e d =>
      obtain ⟨pl, j, c, node, each, list, h1, h2, h3, rest⟩ := h
      exact ⟨pl, j, c, node, each, list, h1, h2, get_extend more h3, rest⟩

theorem get_append {α : Type} {l more : List α} {x : α} {i : Nat} (h : (l ++ more)[i]? = some x) :
    l[i]? = some x ∨ ∃ j, i = l.length + j ∧ more[j]? = some x := by
  rcases Nat.lt_or_ge i l.length with hl | hl
  · rw [List.getElem?_append_left hl] at h; exact .inl h
  · rw [List.getElem?_append_right hl] at h
    exact .inr ⟨i - l.length, by omega, h⟩

/-- More frames, which are made as frames are, and not as any other is. -/
theorem _root_.Lemma.Specification.FrameTree.add (h : FrameTree p request frames) {more : List Frame}
    (hmade : ∀ (j : Nat) f, more[j]? = some f →
      Made p request (frames ++ more) (frames.length + j) f)
    (hnew : ∀ f ∈ more, ∀ g ∈ frames, g.scope = f.scope → g.origin ≠ f.origin)
    (honce : ∀ (i j : Nat) f g, more[i]? = some f → more[j]? = some g → f.scope = g.scope →
      f.origin = g.origin → i = j)
    (hown : ∀ f ∈ more, ∀ d, scopeAt p f = some (.Definition d) → ∃ definition,
      p.definitions.val[d.val]? = some definition ∧ f.scope = definition.scope) :
    FrameTree p request (frames ++ more) where
  made i f hi := by
    rcases get_append hi with hi | ⟨j, rfl, hj⟩
    · exact (h.made i f hi).extend more
    · exact hmade j f hj
  once i j f g hi hj hs ho := by
    rcases get_append hi with hi | ⟨i', rfl, hi'⟩ <;>
      rcases get_append hj with hj | ⟨j', rfl, hj'⟩
    · exact h.once i j f g hi hj hs ho
    · exact absurd ho (hnew g (List.mem_of_getElem? hj') f (List.mem_of_getElem? hi) hs)
    · exact absurd ho.symm (hnew f (List.mem_of_getElem? hi') g (List.mem_of_getElem? hj) hs.symm)
    · rw [honce i' j' f g hi' hj' hs ho]
  own i f d hi hd := by
    rcases get_append hi with hi | ⟨j, rfl, hj⟩
    · exact h.own i f d hi hd
    · exact hown f (List.mem_of_getElem? hj) d hd

/-- More frames, each of which is as frames are. -/
theorem _root_.Lemma.Specification.Formed.extend {k : Usize} (more : List Frame) (h : Formed p frames k) :
    Formed p (frames ++ more) k := by
  cases h with
  | root => exact .root
  | providers h hi => exact .providers (instance_extend more h) hi
  | instance' h => exact .instance' (instance_extend more h)
  | predicate h => exact .predicate (predicate_extend more h)
  | element h => exact .element (element_extend more h)

theorem FramesOk.add (h : FramesOk p request frames) {more : List Frame}
    (heach : ∀ (j : Nat) f, more[j]? = some f →
      ∃ scope, FrameOk p (frames ++ more) (frames.length + j) f scope)
    (htree : FrameTree p request (frames ++ more))
    (hformed : ∀ k : Usize, frames.length ≤ k.val → k.val < (frames ++ more).length →
      Formed p (frames ++ more) k) : FramesOk p request (frames ++ more) where
  root := root_extend more h.root
  each i f hi := by
    rcases get_append hi with hi | ⟨j, rfl, hj⟩
    · obtain ⟨scope, hs⟩ := h.each i f hi
      exact ⟨scope, hs.extend more⟩
    · exact heach j f hj
  tree := htree
  formed k hk := by
    rcases Nat.lt_or_ge k.val frames.length with hl | hl
    · exact (h.formed k hl).extend more
    · exact hformed k hl hk

theorem Bounded.mono {U U' : Universe} {l : List Place} (hu : U ⊆ U') (h : Bounded U l) :
    Bounded U' l := ⟨h.ascending, fun k hk => hu (h.mem k hk)⟩

theorem Wf.mono {U U' : Universe} {a : Analysis} (hu : U ⊆ U') (h : Wf U a) : Wf U' a :=
  ⟨h.openKeys.mono hu, h.asked.mono hu,
    fun ks hk => ⟨(h.outcome ks hk).1.mono hu, (h.outcome ks hk).2⟩⟩

section

variable {entries : List Entry}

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

/-- A table with more frames, and slots without entries for them. -/
theorem TableOk.grow {bases bases' : List Usize} {entries : List Entry}
    {slots : List (Option Usize)}
    (h : TableOk p layout request pending frames bases entries slots) (more : List Frame)
    (hf : FramesOk p request (frames ++ more))
    (hb : BasesOk p (frames ++ more) bases') {count : Nat}
    (hc : count = (more.map fun frame => sizeOf p frame.scope.val).sum)
    (hi : ∀ frame ∈ more, ∀ place, originPlace frame.origin = some place → place ∈ pending)
    (hn : ∀ (k : Usize) frame, (frames ++ more)[k.val]? = some frame → frames.length ≤ k.val →
      FrameBorn p request (frames ++ more) entries k frame) :
    TableOk p layout request pending (frames ++ more) bases' entries
      (slots ++ List.replicate count none) where
  made := hf
  bases := hb
  length := by rw [List.length_append, List.length_replicate, h.length, List.map_append,
    List.sum_append, hc]
  valid e he := (h.valid e he).extend more
  slot i e hi' := by
    obtain ⟨u, hu, hs⟩ := h.slot i e hi'
    obtain ⟨f, node, hfr, -⟩ := h.valid e (List.mem_of_getElem? hi')
    refine ⟨u, hu, ?_⟩
    rw [slotOf_extend more (List.getElem?_eq_some_iff.mp hfr).1]
    exact get_extend _ hs
  entry n u hu := by
    rcases Nat.lt_or_ge n slots.length with hl | hl
    · rw [List.getElem?_append_left hl] at hu
      obtain ⟨e, he, hn⟩ := h.entry n u hu
      obtain ⟨f, node, hfr, -⟩ := h.valid e (List.mem_of_getElem? he)
      refine ⟨e, he, ?_⟩
      rw [slotOf_extend more (List.getElem?_eq_some_iff.mp hfr).1]
      exact hn
    · rw [List.getElem?_append_right hl] at hu
      have := List.mem_of_getElem? hu
      rw [List.mem_replicate] at this
      simp at this
  wf e he := (h.wf e he).mono (placesOf_mono p frames more)
  typed e he node hn := by
    rw [keyAt_extend more (h.valid e he)]
    exact (h.typed e he node hn).extend more
  before := h.before
  ruled e he := by
    obtain ⟨node, hn, places, hr, hα⟩ := h.ruled e he
    exact ⟨node, hn, places, hr, fun α ha => Rule_extend more (hα α ha)⟩
  origins i frame place hfr ho := by
    rcases get_append hfr with hfr | ⟨j, rfl, hj⟩
    · exact h.origins i frame place hfr ho
    · exact .inr (hi frame (List.mem_of_getElem? hj) place ho)
  born := h.born.grow (List.prefix_append _ _) (List.prefix_refl _) hn

theorem TableOk.frame_lt {bases : List Usize} {entries : List Entry} {slots : List (Option Usize)}
    (h : TableOk p layout request pending frames bases entries slots) :
    ∀ e ∈ entries, e.place.frame.val < frames.length := by
  intro e he
  obtain ⟨f, node, hf, -⟩ := h.valid e he
  exact (List.getElem?_eq_some_iff.mp hf).1

theorem TableOk.pend {bases : List Usize} {entries : List Entry} {slots : List (Option Usize)}
    {pending' : List Place} (h : TableOk p layout request pending frames bases entries slots)
    (hp : ∀ place ∈ pending, place ∈ pending') :
    TableOk p layout request pending' frames bases entries slots where
  made := h.made
  bases := h.bases
  length := h.length
  valid := h.valid
  slot := h.slot
  entry := h.entry
  wf := h.wf
  typed := h.typed
  before := h.before
  ruled := h.ruled
  origins i frame place hf ho := (h.origins i frame place hf ho).imp_right (hp place)
  born := h.born

/-! ## What the premises say -/

theorem firstOf_all {a b c : Prop} (h : firstOf a b c = none) : a ∧ b ∧ c := by
  unfold firstOf at h
  refine ⟨?_, ?_, ?_⟩
  · by_contra ha; simp [ha] at h
  · by_contra hb; by_cases ha : a <;> simp [ha, hb] at h
  · by_contra hc; by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb, hc] at h

theorem levelAt_eq {p : Program} {e : Usize} {l : planning.ranking.Level}
    (h : (rankingOf p).terms.val[e.val]? = some l) : levelAt p e = l := by
  simp [levelAt, h]

theorem rankedAt {p : Program} {e : Usize} {node : Node} (h : Ranked p (rankingOf p) e node) :
    RankedAt p (rankingOf p) node (levelAt p e) := by
  obtain ⟨l, hl, hr⟩ := h
  rwa [levelAt_eq hl]

theorem premises_term (h : Premises p) {e : Usize} {node : Node}
    (he : p.terms.val[e.val]? = some node) : Scoped p e node ∧
      RankedAt p (rankingOf p) node (levelAt p e) ∧
      WellFormedType p node.scope node.ty ∧ Typed p node := by
  have := h (.Term e)
  simp only [failing, he] at this
  obtain ⟨h1, h2, h3⟩ := firstOf_all this
  exact ⟨h1, rankedAt h2, h3⟩

theorem premises_definition (h : Premises p) {d : Usize}
    {definition : Definition} (hd : p.definitions.val[d.val]? = some definition) :
    DefinitionScoped p d definition ∧ DefinitionRanked p (rankingOf p) definition ∧
      DefinitionTyped p definition := by
  have := h (.Definition d)
  simp only [failing, hd] at this
  exact firstOf_all this

theorem premises_implicit (h : Premises p) {g : Usize} {i : Implicit}
    (hg : p.implicits.val[g.val]? = some i) :
      HasScope p i.root 0#usize ∧ BoundBelow p (rankingOf p) i.root g ∧ Free i.declared ∧
      WellFormedType p 0#usize i.declared ∧ HasType p i.root i.declared := by
  have := h (.Implicit g)
  simp only [failing, hg] at this
  exact firstOf_all this

theorem premises_root (h : Premises p) : RootScoped p ∧ RootTyped p := by
  have := h .Program
  simp only [failing] at this
  exact ⟨(firstOf_all this).1, (firstOf_all this).2.2⟩

/-! ## The frames of an instance -/

theorem providerOf_mem {providers : List Provider} {g : Nat} {t : Usize}
    (h : providerOf providers g = some t) : ∃ b ∈ providers, b.implicit.val = g ∧ b.term = t := by
  unfold providerOf at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨b, hb, rfl⟩ := h
  have := List.find?_some hb
  exact ⟨b, List.mem_of_find?_eq_some hb, by simpa using this, rfl⟩

/-- Providers of a scope, inside bindings, for a frame of that scope. -/
theorem _root_.Lemma.Specification.BindingsOk.bind {outer : List Binding} (h : BindingsOk p frames outer)
    {providers : List Provider} {k : Usize} {frame : Frame} {scope : Usize}
    (hf : frames[k.val]? = some frame) (hsc : frame.scope = scope)
    (hs : ProvidersScoped p scope providers) (hr : ProvidersRanked p (rankingOf p) providers)
    (ht : ProvidersTyped p providers) : BindingsOk p frames (Specification.bind providers k outer) where
  count := by unfold Specification.bind; rw [List.length_mapIdx]; exact h.count
  bound g pl hg := by
    unfold Specification.bind at hg
    rw [List.getElem?_mapIdx] at hg
    cases ho : outer[g]? with
    | none => rw [ho] at hg; simp at hg
    | some b =>
      rw [ho] at hg
      simp only [Option.map_some, Option.some.injEq] at hg
      cases hp : providerOf providers g with
      | none =>
        rw [hp] at hg
        simp only at hg
        exact h.bound g pl (by rw [ho, hg])
      | some t =>
        rw [hp] at hg
        simp only [Binding.Place.injEq] at hg
        obtain ⟨b', hb', hbg, hbt⟩ := providerOf_mem hp
        have hrank := hr b' hb'
        obtain ⟨i, hi, htype⟩ := ht b' hb'
        obtain ⟨⟨node, hn, hns⟩, i', hi', hfix⟩ := hs.1 b' hb'
        rw [hi] at hi'
        obtain rfl := Option.some.inj hi'
        subst hg
        rw [hbg] at hi
        rw [hbt] at hrank htype hn
        exact ⟨i, hi, ⟨frame, node, hf, hn, by rw [hsc, hns.1]⟩, htype, hfix, b'.implicit, hbg,
          hrank⟩

theorem rootBindings_ok (p : Program) (frames : List Frame) :
    BindingsOk p frames (rootBindings p) where
  count := by unfold rootBindings; rw [List.length_map]
  bound g pl hg := by
    unfold rootBindings at hg
    rw [List.getElem?_map] at hg
    cases h : p.implicits.val[g]? with
    | none => rw [h] at hg; simp at hg
    | some i => rw [h] at hg; simp at hg

/-- What an instance is made of. -/
structure Making (p : Program) (request : Request) (frames : List Frame) (d : Usize)
    (definition : Definition) (origin : Origin) (outer : List Binding) (part : Option Usize)
    (depth : Nat) : Prop where
  definitionIs : p.definitions.val[d.val]? = some definition
  outer : BindingsOk p frames outer
  made : IsMade p request frames frames.length d origin part
  fresh : ∀ frame ∈ frames, frame.scope = definition.provider_scope ∨
    frame.scope = definition.scope → frame.origin ≠ origin
  depthLe : depth ≤ 2 * frames.length
  application : ∀ pl, origin = .Application pl → depth = 2 * pl.frame.val + 1
  row : ∀ pl j, origin = .Row pl j → ∃ caller, frames[pl.frame.val]? = some caller ∧
    depth = caller.depth.val
  root : origin = .Root → depth = 0

theorem get_two {α : Type} {l : List α} {a b x : α} {i : Nat} (h : (l ++ [a, b])[i]? = some x) :
    l[i]? = some x ∨ (i = l.length ∧ x = a) ∨ (i = l.length + 1 ∧ x = b) := by
  rcases Nat.lt_or_ge i l.length with hl | hl
  · rw [List.getElem?_append_left hl] at h; exact .inl h
  · rw [List.getElem?_append_right hl] at h
    have h2 : i - l.length < 2 := by
      have := (List.getElem?_eq_some_iff.mp h).1
      simpa using this
    rcases Nat.lt_or_ge (i - l.length) 1 with h1 | h1
    · have : i - l.length = 0 := by omega
      rw [this] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact .inr (.inl ⟨by omega, h.symm⟩)
    · have : i - l.length = 1 := by omega
      rw [this] at h
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
      exact .inr (.inr ⟨by omega, h.symm⟩)

section

variable {d : Usize} {definition : Definition} {origin : Origin} {outer : List Binding}
  {part : Option Usize} {depth : Nat} {f g : Frame} {k : Usize}

/-- The two frames of an instance. -/
structure Pair (definition : Definition) (origin : Origin) (outer : List Binding)
    (part : Option Usize) (depth : Nat) (f g : Frame) (k : Usize) (i : Usize) : Prop where
  next : i.val = k.val + 1
  fScope : f.scope = definition.provider_scope
  gScope : g.scope = definition.scope
  fInstance : f.instance = i
  gInstance : g.instance = i
  fOrigin : f.origin = origin
  gOrigin : g.origin = origin
  fPart : f.part = part
  gPart : g.part = part
  fImplicits : f.implicits.val = outer
  gImplicits : g.implicits.val = Specification.bind definition.providers.val k outer
  fVariables : f.variables.val = []
  gVariables : g.variables.val = []
  fDepth : f.depth.val = 2 * k.val
  gDepth : g.depth.val = depth

theorem _root_.Lemma.Specification.VariablesOk.none {depth inst : Nat}
    {ls : List planning.ranking.Level} : VariablesOk p frames depth inst [] ls [] where
  count := rfl
  covered := by simp
  bound k b v l hb := by simp at hb

theorem _root_.Lemma.Specification.IsMade.later {i j : Nat} (hij : i ≤ j) (h : IsMade p request frames i d origin part) :
    IsMade p request frames j d origin part := by
  cases origin with
  | Root => exact h
  | Application place =>
    obtain ⟨node, app, caller, h1, h2, h3, h4, h5, rest⟩ := h
    exact ⟨node, app, caller, h1, h2, h3, h4, by omega, rest⟩
  | Row place j' =>
    obtain ⟨caller, d', df, x, pm, n, m, h1, h2, rest⟩ := h
    exact ⟨caller, d', df, x, pm, n, m, h1, by omega, rest⟩
  | Predicate _ => exact h
  | Element _ _ => exact h

theorem _root_.Lemma.Specification.IsMade.notPredicate {i : Nat} (h : IsMade p request frames i d origin part) (pl : Place)
    (ho : origin = .Predicate pl) : False := by
  subst ho; exact h

theorem _root_.Lemma.Specification.IsMade.notElement {i : Nat} (h : IsMade p request frames i d origin part) (pl : Place)
    (j : Usize) (ho : origin = .Element pl j) : False := by
  subst ho; exact h

/-- The frames with those of an instance are made as frames are. -/
theorem Making.tree (hp : Premises p) (htree : FrameTree p request frames)
    (hm : Making p request frames d definition origin outer part depth)
    (hfS : f.scope = definition.provider_scope) (hgS : g.scope = definition.scope)
    (hfO : f.origin = origin) (hgO : g.origin = origin) (hfP : f.part = part)
    (hgP : g.part = part) :
    FrameTree p request (frames ++ [f, g]) := by
  obtain ⟨⟨hs1, hs2, -⟩, -, -⟩ := premises_definition hp hm.definitionIs
  have hfs : scopeAt p f = some (.Provider d) := by rw [scopeAt, hfS]; exact hs2
  have hgs : scopeAt p g = some (.Definition d) := by rw [scopeAt, hgS]; exact hs1
  have hgi : (frames ++ [f, g])[frames.length + 1]? = some g := by
    rw [List.getElem?_append_right (by omega)]; simp
  have hmade := hm.made.extend [f, g]
  refine htree.add ?_ ?_ ?_ ?_
  · intro j x hj
    match j, hj with
    | 0, hj =>
      obtain rfl : f = x := by simpa using hj
      unfold Made
      rw [hfs]
      refine ⟨?_, frames.length + 1, g, hgi, hgs, by rw [hgO, hfO]⟩
      rw [hfO, hfP]
      exact hmade
    | 1, hj =>
      obtain rfl : g = x := by simpa using hj
      unfold Made
      rw [hgs]
      simp only [hgO, hgP]
      exact hmade.later (by omega)
    | j + 2, hj => simp at hj
  · intro x hx y hy hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [hfO]; exact hm.fresh y hy (.inl (hxy.trans hfS))
    · rw [hgO]; exact hm.fresh y hy (.inr (hxy.trans hgS))
  · intro i' j' x y hi hj hs _
    have hne : f.scope ≠ g.scope := by
      intro he
      rw [scopeAt, he, ← scopeAt, hgs] at hfs
      simp at hfs
    match i', j', hi, hj with
    | 0, 0, _, _ => rfl
    | 1, 1, _, _ => rfl
    | 0, 1, hi, hj =>
      simp at hi hj
      subst hi hj
      exact absurd hs hne
    | 1, 0, hi, hj =>
      simp at hi hj
      subst hi hj
      exact absurd hs.symm hne
    | i' + 2, _, hi, _ => simp at hi
    | 0, j' + 2, _, hj => simp at hj
    | 1, j' + 2, _, hj => simp at hj
  · intro x hx d' hd'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [hfs] at hd'; simp at hd'
    · rw [hgs] at hd'
      injection hd' with hd'
      injection hd' with hd'
      subst hd'
      exact ⟨definition, hm.definitionIs, hgS⟩

theorem Pair.isInstance {i : Usize} (hd : p.definitions.val[d.val]? = some definition)
    (hk : k.val = frames.length) (hpair : Pair definition origin outer part depth f g k i) :
    IsInstance p (frames ++ [f, g]) i d origin outer part := by
  refine ⟨definition, k, f, g, hd, hpair.next, ?_, ?_, hpair.fScope, hpair.gScope, hpair.fInstance,
    hpair.gInstance, hpair.fOrigin, hpair.gOrigin, hpair.fPart, hpair.gPart, hpair.fImplicits,
    hpair.gImplicits, hpair.fVariables, hpair.gVariables⟩
  · rw [hk, List.getElem?_append_right (by omega)]; simp
  · rw [hpair.next, hk, List.getElem?_append_right (by omega)]; simp

/-- The frames with those of an instance, when each frame is as frames are. -/
theorem Making.ok (hp : Premises p)
    (heach : ∀ (i : Nat) frame, frames[i]? = some frame → ∃ scope, FrameOk p frames i frame scope)
    (htree : FrameTree p request frames)
    (hformed : ∀ k : Usize, k.val < frames.length → Formed p frames k)
    (hm : Making p request frames d definition origin outer part depth) {i : Usize}
    (hk : k.val = frames.length) (hpair : Pair definition origin outer part depth f g k i)
    (hroot : IsRoot p (frames ++ [f, g])) : FramesOk p request (frames ++ [f, g]) := by
  obtain ⟨⟨hs1, hs2, hv1, hv2, -, -, -, hps, -⟩, ⟨-, hpr⟩, hpt⟩ :=
    premises_definition hp hm.definitionIs
  have hfs : scopeAt p f = some (.Provider d) := by rw [scopeAt, hpair.fScope]; exact hs2
  have hgs : scopeAt p g = some (.Definition d) := by rw [scopeAt, hpair.gScope]; exact hs1
  have hgi : (frames ++ [f, g])[i.val]? = some g := by
    rw [hpair.next, hk, List.getElem?_append_right (by omega)]; simp
  have hfk : (frames ++ [f, g])[k.val]? = some f := by
    rw [hk, List.getElem?_append_right (by omega)]; simp
  have houter := hm.outer.extend [f, g]
  have hinner := houter.bind hfk hpair.fScope hps hpr hpt.2.2
  have tree := hm.tree hp htree hpair.fScope hpair.gScope hpair.fOrigin hpair.gOrigin hpair.fPart
    hpair.gPart
  have hinst := hpair.isInstance hm.definitionIs hk
  refine ⟨hroot, ?_, tree, ?_⟩
  swap
  · intro k' hk'
    rcases Nat.lt_or_ge k'.val frames.length with hl | hl
    · exact (hformed k' hl).extend _
    · have hn := hpair.next
      simp only [List.length_append, List.length_cons, List.length_nil] at hk'
      rcases Nat.lt_or_ge k'.val (frames.length + 1) with hl' | hl'
      · exact .providers hinst (by omega)
      · obtain rfl : k' = i := by scalar_tac
        exact .instance' hinst
  intro j frame hj
  rcases get_two hj with hj | ⟨hj', rfl⟩ | ⟨hj', rfl⟩
  · obtain ⟨scope, h⟩ := heach j frame hj
    exact ⟨scope, h.extend _⟩
  · refine ⟨.Provider d, hfs, ?_, ?_, ?_, ?_, ?_⟩
    · intro d' hd
      simp only [definitionOf, Option.some.injEq] at hd
      subst hd
      exact ⟨g, definition, by rw [hpair.fInstance]; exact hgi,
        by rw [hpair.gInstance, hpair.fInstance], hm.definitionIs, hpair.gScope,
        by rw [hpair.gPart, hpair.fPart], by
          rw [hpair.gDepth, hpair.fDepth, hk]; exact hm.depthLe⟩
    · intro d' hd; simp at hd
    · rw [hpair.fImplicits]; exact houter
    · rw [hpair.fScope, hv2, hpair.fVariables]; exact .none
    · refine ⟨fun _ _ => by rw [hpair.fDepth, hk, hj'], fun d pl h => by simp at h,
        fun d pl j h => by simp at h, fun pl ho => ?_, fun pl j ho => ?_, fun g' pl hg => ?_, by rw [hpair.fDepth, hk, hj'],
        fun h => by simp at h, fun d h => by simp at h⟩
      · rw [hpair.fOrigin] at ho
        exact (hm.made.notPredicate pl ho).elim
      · rw [hpair.fOrigin] at ho
        exact (hm.made.notElement pl j ho).elim
      rw [hpair.fImplicits] at hg
      obtain ⟨_, _, ⟨fr, _, hfr, -⟩, -⟩ := hm.outer.bound g' pl hg
      rw [hj']
      exact (List.getElem?_eq_some_iff.mp hfr).1
  · refine ⟨.Definition d, hgs, ?_, ?_, ?_, ?_, ?_⟩
    · intro d' hd
      simp only [definitionOf, Option.some.injEq] at hd
      subst hd
      exact ⟨frame, definition, by rw [hpair.gInstance]; exact hgi, rfl, hm.definitionIs,
        hpair.gScope, rfl, le_refl _⟩
    · intro d' _; rw [hpair.gInstance, hpair.next, hk, hj']
    · rw [hpair.gImplicits]; exact hinner
    · rw [hpair.gScope, hv1, hpair.gVariables]; exact .none
    · refine ⟨fun d h => by simp at h, fun _ pl _ ho => ?_, fun _ pl j _ ho => ?_,
        fun pl ho => ?_, fun pl j ho => ?_, fun g' pl hg => ?_,
        by have := hm.depthLe; rw [hpair.gDepth]; omega, fun h => by simp at h,
        fun _ _ ho => ?_⟩
      · rw [hpair.gOrigin] at ho
        rw [hpair.gDepth]
        exact hm.application pl ho
      · rw [hpair.gOrigin] at ho
        obtain ⟨caller, h1, h2⟩ := hm.row pl j ho
        refine ⟨caller, get_extend _ h1, ?_⟩
        have := hpair.gDepth
        scalar_tac
      · rw [hpair.gOrigin] at ho
        exact (hm.made.notPredicate pl ho).elim
      · rw [hpair.gOrigin] at ho
        exact (hm.made.notElement pl j ho).elim
      · rw [hpair.gImplicits] at hg
        unfold Specification.bind at hg
        rw [List.getElem?_mapIdx] at hg
        cases ho : outer[g']? with
        | none => rw [ho] at hg; simp at hg
        | some b =>
          rw [ho] at hg
          simp only [Option.map_some, Option.some.injEq] at hg
          cases hp' : providerOf definition.providers.val g' with
          | none =>
            rw [hp'] at hg
            simp only at hg
            subst hg
            obtain ⟨_, _, ⟨fr, _, hfr, -⟩, -⟩ := hm.outer.bound g' pl ho
            have := (List.getElem?_eq_some_iff.mp hfr).1
            omega
          | some t =>
            rw [hp'] at hg
            simp only [Binding.Place.injEq] at hg
            subst hg
            simp only
            omega
      · rw [hpair.gOrigin] at ho
        rw [hpair.gDepth]
        exact hm.root ho

end

end Lemma.Proofs
