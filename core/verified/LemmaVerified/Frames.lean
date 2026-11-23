import LemmaVerified.Table

/-! How frames are made (`core/src/frames.rs`). -/

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Proofs

open answers programs planning tables Rules

/-! ## Rules and more frames -/

theorem get_extend {α : Type} {l : List α} {i : Nat} {a : α} (more : List α)
    (h : l[i]? = some a) : (l ++ more)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]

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
  | Binder =>
    obtain ⟨f, v, h1, h2⟩ := h
    exact ⟨f, v, get_extend more h1, h2⟩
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

/-! ## Frames and more frames -/

variable {p : Program} {layout : Layout} {request : Request} {owners : List intake.Owner}
  {pending : List Place} {frames : List Frame}

theorem FrameOk.extend {i : Nat} {frame : Frame} {scope : Scope} (more : List Frame)
    (h : FrameOk p request owners frames i frame scope) :
    FrameOk p request owners (frames ++ more) i frame scope where
  atScope := h.atScope
  instance' d hd := by
    obtain ⟨inst, definition, h1, rest⟩ := h.instance' d hd
    exact ⟨inst, definition, get_extend more h1, rest⟩
  own := h.own
  count := h.count
  implicits g pl hg := by
    obtain ⟨implicit, h1, h2, rest⟩ := h.implicits g pl hg
    exact ⟨implicit, h1, h2.extend more, rest⟩
  part := h.part
  origin place hp := by
    obtain ⟨node, application, h1, h2, h3, h4⟩ := h.origin place hp
    exact ⟨node, application, h1, h2, h3.extend more, h4⟩
  binder d x hd := by
    obtain ⟨w, definition, parameter, h1, h2, h3, h4⟩ := h.binder d x hd
    exact ⟨w, definition, parameter, h1, h2, h3, h4.extend more⟩

theorem Bounded.mono {U U' : Universe} {l : List Place} (hu : U ⊆ U') (h : Bounded U l) :
    Bounded U' l := ⟨h.ascending, fun k hk => hu (h.mem k hk)⟩

theorem Wf.mono {U U' : Universe} {a : Analysis} (hu : U ⊆ U') (h : Wf U a) : Wf U' a :=
  ⟨h.openKeys.mono hu, h.asked.mono hu, fun ks hk => (h.outcome ks hk).mono hu⟩

/-- A table with more frames, and slots without entries for them. -/
theorem TableOk.grow {entries : List Entry} {slots : List (Option Usize)}
    (h : TableOk p layout request owners pending frames entries slots) (more : List Frame)
    (pending' : List Place) (hf : FramesOk p request owners (frames ++ more))
    (hb : BasesOk p (frames ++ more)) {count : Nat}
    (hn : (frames ++ more).length ≤ 3 + 2 * (entries.length + pending'.length))
    (hc : count = (more.map fun frame => sizeOf p frame.scope.val).sum)
    (hi : ∀ frame ∈ more, ∀ place, frame.origin = .Application place → place ∈ pending')
    (hp : ∀ place ∈ pending, place ∈ pending')
    (hp' : ∀ frame ∈ more, ∀ place, frame.origin = .Predicate place → place ∈ pending') :
    TableOk p layout request owners pending' (frames ++ more) entries
      (slots ++ List.replicate count none) where
  made := hf
  bases := hb
  count := hn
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
  typed e he node hn := (h.typed e he node hn).extend more
  before := h.before
  ruled e he := by
    obtain ⟨node, hn, places, hr, hα⟩ := h.ruled e he
    exact ⟨node, hn, places, hr, fun α ha => Rule_extend more (hα α ha)⟩
  instances i frame place hfr ho := by
    rcases Nat.lt_or_ge i frames.length with hl | hl
    · rw [List.getElem?_append_left hl] at hfr
      exact (h.instances i frame place hfr ho).imp_right (hp place)
    · rw [List.getElem?_append_right hl] at hfr
      exact .inr (hi frame (List.mem_of_getElem? hfr) place ho)
  predicates i frame place hfr ho := by
    rcases Nat.lt_or_ge i frames.length with hl | hl
    · rw [List.getElem?_append_left hl] at hfr
      exact (h.predicates i frame place hfr ho).imp_right (hp place)
    · rw [List.getElem?_append_right hl] at hfr
      exact .inr (hp' frame (List.mem_of_getElem? hfr) place ho)

/-! ## What the premises say -/

theorem firstOf_all {a b c : Prop} (h : firstOf a b c = none) : a ∧ b ∧ c := by
  unfold firstOf at h
  refine ⟨?_, ?_, ?_⟩
  · by_contra ha; simp [ha] at h
  · by_contra hb; by_cases ha : a <;> simp [ha, hb] at h
  · by_contra hc; by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb, hc] at h

theorem premises_term (h : ∀ site, failing p site = none) {e : Usize} {node : Node}
    (he : p.terms.val[e.val]? = some node) : Scoped p e node ∧ Ranked p node ∧ Typed p node := by
  have := h (.Term e)
  simp only [failing, he] at this
  exact firstOf_all this

theorem premises_definition (h : ∀ site, failing p site = none) {d : Usize}
    {definition : Definition} (hd : p.definitions.val[d.val]? = some definition) :
    DefinitionScoped p d definition ∧ ProvidersRanked p definition.providers.val ∧
      DefinitionTyped p definition := by
  have := h (.Definition d)
  simp only [failing, hd] at this
  exact firstOf_all this

theorem premises_implicit (h : ∀ site, failing p site = none) {g : Usize} {i : Implicit}
    (hg : p.implicits.val[g.val]? = some i) : HasScope p i.root 0#usize ∧
      HasRankBelow p i.root i.rank ∧ WellFormedType p i.declared ∧ HasType p i.root i.declared := by
  have := h (.Implicit g)
  simp only [failing, hg] at this
  exact firstOf_all this

theorem premises_root (h : ∀ site, failing p site = none) : RootScoped p ∧ RootTyped p := by
  have := h .Program
  simp only [failing] at this
  exact ⟨(firstOf_all this).1, (firstOf_all this).2.2⟩

/-! ## The frames of an instance -/

/-- The bindings that a frame has received are of the implicit parameters. -/
structure BindingsOk (p : Program) (frames : List Frame) (outer : List Binding) : Prop where
  count : outer.length = p.implicits.val.length
  bound : ∀ (g : Nat) pl, outer[g]? = some (.Place pl) → ∃ implicit,
    p.implicits.val[g]? = some implicit ∧ Valid p frames pl ∧
    HasType p pl.term implicit.declared ∧ HasRankBelow p pl.term implicit.rank

theorem providerOf_mem {providers : List Provider} {g : Nat} {t : Usize}
    (h : providerOf providers g = some t) : ∃ b ∈ providers, b.implicit.val = g ∧ b.term = t := by
  unfold providerOf at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨b, hb, rfl⟩ := h
  have := List.find?_some hb
  exact ⟨b, List.mem_of_find?_eq_some hb, by simpa using this, rfl⟩

/-- Providers of a scope, inside bindings, for a frame of that scope. -/
theorem BindingsOk.bind {outer : List Binding} (h : BindingsOk p frames outer)
    {providers : List Provider} {k : Usize} {frame : Frame} {scope : Usize}
    (hf : frames[k.val]? = some frame) (hsc : frame.scope = scope)
    (hs : ProvidersScoped p scope providers) (hr : ProvidersRanked p providers)
    (ht : ProvidersTyped p providers) : BindingsOk p frames (Rules.bind providers k outer) where
  count := by unfold Rules.bind; rw [List.length_mapIdx]; exact h.count
  bound g pl hg := by
    unfold Rules.bind at hg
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
        obtain ⟨i, hi, hrank⟩ := hr b' hb'
        obtain ⟨i', hi', htype⟩ := ht b' hb'
        obtain ⟨⟨node, hn, hns⟩, -⟩ := hs.1 b' hb'
        rw [hbg] at hi hi'
        rw [hi] at hi'
        have hii := Option.some.inj hi'
        subst hii
        subst hg
        rw [hbt] at hrank htype hn
        exact ⟨i, hi, ⟨frame, node, hf, hn, by rw [hsc, hns]⟩, htype, hrank⟩

theorem BindingsOk.extend {outer : List Binding} (h : BindingsOk p frames outer)
    (more : List Frame) : BindingsOk p (frames ++ more) outer where
  count := h.count
  bound g pl hg := by
    obtain ⟨i, h1, h2, h3⟩ := h.bound g pl hg
    exact ⟨i, h1, h2.extend more, h3⟩

theorem rootBindings_ok (p : Program) (frames : List Frame) :
    BindingsOk p frames (rootBindings p) where
  count := by unfold rootBindings; rw [List.length_map]
  bound g pl hg := by
    unfold rootBindings at hg
    rw [List.getElem?_map] at hg
    cases h : p.implicits.val[g]? with
    | none => rw [h] at hg; simp at hg
    | some i => rw [h] at hg; simp at hg

theorem FrameOk.bindings {i : Nat} {frame : Frame} {scope : Scope}
    (h : FrameOk p request owners frames i frame scope) :
    BindingsOk p frames frame.implicits.val := ⟨h.count, h.implicits⟩

/-- What an instance is made of. -/
structure Making (p : Program) (request : Request) (owners : List intake.Owner)
    (frames : List Frame) (d : Usize) (definition : Definition) (origin : Origin)
    (outer : List Binding) (part : Option Usize) : Prop where
  definition : p.definitions.val[d.val]? = some definition
  outer : BindingsOk p frames outer
  part : ∀ n, part = some n → ∃ q owner, request.parts.val[n.val]? = some q ∧
    owners[n.val]? = some owner ∧ owner.definition = some d ∧
    owner.application = originTerm origin
  made : (origin = .Root ∧ frames.length = 1 ∧ p.root = d) ∨
    ∃ place node application caller, origin = .Application place ∧
      p.terms.val[place.term.val]? = some node ∧ node.term = .Apply application ∧
      application.definition = d ∧ frames[place.frame.val]? = some caller ∧
      caller.scope = node.scope
  fresh : ∀ place, origin = .Application place → ∀ (i : Nat) frame, frames[i]? = some frame →
    frame.origin ≠ .Application place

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

theorem get_one {α : Type} {l : List α} {a x : α} {i : Nat} (h : (l ++ [a])[i]? = some x) :
    l[i]? = some x ∨ (i = l.length ∧ x = a) := by
  rcases Nat.lt_or_ge i l.length with hl | hl
  · rw [List.getElem?_append_left hl] at h; exact .inl h
  · rw [List.getElem?_append_right hl] at h
    have h2 : i - l.length < 1 := by
      have := (List.getElem?_eq_some_iff.mp h).1
      simpa using this
    have : i - l.length = 0 := by omega
    rw [this] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact .inr ⟨by omega, h.symm⟩

section

variable {d : Usize} {definition : Definition} {origin : Origin} {outer : List Binding}
  {part : Option Usize} {f g : Frame} {k : Usize}

/-- The two frames of an instance. -/
structure Pair (definition : Definition) (origin : Origin) (outer : List Binding)
    (part : Option Usize) (f g : Frame) (k : Usize) (i : Usize) : Prop where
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
  gImplicits : g.implicits.val = Rules.bind definition.providers.val k outer

theorem Making.tree (hp : ∀ site, failing p site = none) (ht : FrameTree p frames)
    (hm : Making p request owners frames d definition origin outer part) 
    (hfS : f.scope = definition.provider_scope) (hgS : g.scope = definition.scope)
    (hfO : f.origin = origin) (hgO : g.origin = origin) :
    FrameTree p (frames ++ [f, g]) := by
  obtain ⟨⟨hs1, hs2, -⟩, -, -⟩ := premises_definition hp hm.definition
  have hfs : scopeAt p f = some (.Provider d) := by rw [scopeAt, hfS]; exact hs2
  have hgs : scopeAt p g = some (.Definition d) := by rw [scopeAt, hgS]; exact hs1
  have hnoP : ∀ place, origin ≠ .Predicate place := by
    intro place ho
    rcases hm.made with ⟨h, -⟩ | ⟨pl, _, _, _, h, -⟩ <;> rw [h] at ho <;> cases ho
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro frame hfr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfr
    rcases hfr with hfr | rfl | rfl
    · exact ht.scope frame hfr
    · rw [hfs]; simp
    · rw [hgs]; simp
  · intro j frame hj hsc
    rcases get_two hj with hj | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ht.root j frame hj hsc
    · rw [hfs] at hsc; simp at hsc
    · rw [hgs] at hsc; simp at hsc
  · intro j frame d' hj hsc
    rcases get_two hj with hj | ⟨-, rfl⟩ | ⟨hj, rfl⟩
    · rcases ht.instance' j frame d' hj hsc with h | ⟨pl, node, app, c, h1, h2, h3, h4, h5, h6⟩
      · exact .inl h
      · exact .inr ⟨pl, node, app, c, h1, h2, h3, h4, get_extend _ h5, h6⟩
    · rw [hfs] at hsc; simp at hsc
    · rw [hgs] at hsc
      simp only [Option.some.injEq, Scope.Definition.injEq] at hsc
      subst hsc
      rcases hm.made with ⟨h1, h2, h3⟩ | ⟨pl, node, app, c, h1, h2, h3, h4, h5, h6⟩
      · exact .inl ⟨by rw [hgO, h1], by omega, h3⟩
      · exact .inr ⟨pl, node, app, c, by rw [hgO, h1], h2, h3, h4, get_extend _ h5, h6⟩
  · intro i' j' frame frame' d1 d2 place hi hj hs hs' ho ho'
    rcases get_two hi with hi' | ⟨-, hfe⟩ | ⟨hi', hfe⟩ <;>
      rcases get_two hj with hj' | ⟨-, hge⟩ | ⟨hj', hge⟩
    · exact ht.once i' j' frame frame' d1 d2 place hi' hj' hs hs' ho ho'
    · rw [hge, hfs] at hs'; simp at hs'
    · rw [hge, hgO] at ho'
      exact absurd ho (hm.fresh place ho' i' frame hi')
    · rw [hfe, hfs] at hs; simp at hs
    · rw [hfe, hfs] at hs; simp at hs
    · rw [hfe, hfs] at hs; simp at hs
    · rw [hfe, hgO] at ho
      exact absurd ho' (hm.fresh place ho j' frame' hj')
    · rw [hge, hfs] at hs'; simp at hs'
    · omega
  · intro j frame d' hj hsc
    rcases get_two hj with hj | ⟨hj', rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨frame', h1, h2⟩ := ht.provider j frame d' hj hsc
      exact ⟨frame', get_extend _ h1, h2⟩
    · rw [hfs] at hsc
      simp only [Option.some.injEq, Scope.Provider.injEq] at hsc
      subst hsc
      refine ⟨g, ?_, hgs⟩
      rw [hj', List.getElem?_append_right (by omega)]
      simp
    · rw [hgs] at hsc; simp at hsc
  · intro j frame d' x hj hsc
    rcases get_two hj with hj | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨pl, fr, df, pm, h1, h2, h3⟩ := ht.predicate j frame d' x hj hsc
      exact ⟨pl, fr, df, pm, h1, get_extend _ h2, h3⟩
    · rw [hfs] at hsc; simp at hsc
    · rw [hgs] at hsc; simp at hsc
  · intro i' j' frame frame' place hi hj ho ho'
    rcases get_two hi with hi | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rcases get_two hj with hj | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ht.predicateOnce i' j' frame frame' place hi hj ho ho'
      · rw [hfO] at ho'; exact absurd ho' (hnoP place)
      · rw [hgO] at ho'; exact absurd ho' (hnoP place)
    · rw [hfO] at ho; exact absurd ho (hnoP place)
    · rw [hgO] at ho; exact absurd ho (hnoP place)

theorem Making.ok (hp : ∀ site, failing p site = none)
    (heach : ∀ (i : Nat) frame, frames[i]? = some frame →
      ∃ scope, FrameOk p request owners frames i frame scope) (htree : FrameTree p frames)
    (hm : Making p request owners frames d definition origin outer part) {i : Usize}
    (hk : k.val = frames.length) (hpair : Pair definition origin outer part f g k i)
    (hroot : IsRoot p (frames ++ [f, g])) :
    FramesOk p request owners (frames ++ [f, g]) := by
  obtain ⟨⟨hs1, hs2, -, -, -, hps, -⟩, hpr, hpt⟩ := premises_definition hp hm.definition
  have hfs : scopeAt p f = some (.Provider d) := by rw [scopeAt, hpair.fScope]; exact hs2
  have hgs : scopeAt p g = some (.Definition d) := by rw [scopeAt, hpair.gScope]; exact hs1
  have hgi : (frames ++ [f, g])[i.val]? = some g := by
    rw [hpair.next, hk, List.getElem?_append_right (by omega)]; simp
  have hfk : (frames ++ [f, g])[k.val]? = some f := by
    rw [hk, List.getElem?_append_right (by omega)]; simp
  have houter := hm.outer.extend [f, g]
  have hinner := houter.bind hfk hpair.fScope hps hpr hpt.2.2
  have horigin : ∀ place, origin = .Application place → ∃ node application,
      p.terms.val[place.term.val]? = some node ∧ node.term = .Apply application ∧
      Valid p (frames ++ [f, g]) place ∧ application.definition = d := by
    intro place ho
    rcases hm.made with ⟨h, -⟩ | ⟨pl, node, app, c, h1, h2, h3, h4, h5, h6⟩
    · rw [h] at ho; cases ho
    · rw [h1] at ho
      injection ho with ho
      subst ho
      exact ⟨node, app, h2, h3, ⟨c, node, get_extend _ h5, h2, h6⟩, h4⟩
  refine ⟨hroot, ?_, hm.tree hp htree hpair.fScope hpair.gScope hpair.fOrigin hpair.gOrigin⟩
  intro j frame hj
  rcases get_two hj with hj | ⟨hj', rfl⟩ | ⟨hj', rfl⟩
  · obtain ⟨scope, h⟩ := heach j frame hj
    exact ⟨scope, h.extend _⟩
  · refine ⟨.Provider d, hfs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d' hd
      simp only [definitionOf, Option.some.injEq] at hd
      subst hd
      exact ⟨g, definition, by rw [hpair.fInstance]; exact hgi, by rw [hpair.gInstance, hpair.fInstance],
        hm.definition, hpair.gScope, by rw [hpair.gPart, hpair.fPart]⟩
    · intro d' hd; simp at hd
    · rw [hpair.fImplicits]; exact houter.count
    · rw [hpair.fImplicits]; exact houter.bound
    · intro n hn
      rw [hpair.fPart] at hn
      obtain ⟨q, owner, h1, h2, h3, h4⟩ := hm.part n hn
      exact ⟨q, owner, h1, h2, h3, fun d' hd => by simp at hd⟩
    · intro place ho
      rw [hpair.fOrigin] at ho
      obtain ⟨node, app, h1, h2, h3, h4⟩ := horigin place ho
      exact ⟨node, app, h1, h2, h3, fun d' hd => by simp at hd⟩
    · intro d' x hd; simp at hd
  · refine ⟨.Definition d, hgs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d' hd
      simp only [definitionOf, Option.some.injEq] at hd
      subst hd
      exact ⟨frame, definition, by rw [hpair.gInstance]; exact hgi, rfl, hm.definition,
        hpair.gScope, rfl⟩
    · intro d' _; rw [hpair.gInstance, hpair.next, hk, hj']
    · rw [hpair.gImplicits]; exact hinner.count
    · rw [hpair.gImplicits]; exact hinner.bound
    · intro n hn
      rw [hpair.gPart] at hn
      obtain ⟨q, owner, h1, h2, h3, h4⟩ := hm.part n hn
      exact ⟨q, owner, h1, h2, h3, fun d' _ => by rw [hpair.gOrigin]; exact h4⟩
    · intro place ho
      rw [hpair.gOrigin] at ho
      obtain ⟨node, app, h1, h2, h3, h4⟩ := horigin place ho
      refine ⟨node, app, h1, h2, h3, fun d' hd => ?_⟩
      injection hd with hd
      exact hd ▸ h4
    · intro d' x hd; simp at hd

theorem Pair.isInstance {i : Usize} (hd : p.definitions.val[d.val]? = some definition)
    (hk : k.val = frames.length) (hpair : Pair definition origin outer part f g k i) :
    IsInstance p (frames ++ [f, g]) i d origin outer part := by
  refine ⟨definition, k, f, g, hd, hpair.next, ?_, ?_, hpair.fScope, hpair.gScope, hpair.fInstance,
    hpair.gInstance, hpair.fOrigin, hpair.gOrigin, hpair.fPart, hpair.gPart, hpair.fImplicits,
    hpair.gImplicits⟩
  · rw [hk, List.getElem?_append_right (by omega)]; simp
  · rw [hpair.next, hk, List.getElem?_append_right (by omega)]; simp

end

end Lemma.Proofs
