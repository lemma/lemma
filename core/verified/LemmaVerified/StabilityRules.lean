import LemmaVerified.Constancy
import LemmaVerified.Explanation
import LemmaVerified.StabilityCombinators
import LemmaVerified.StabilityFrames

/-! Stability of the rules of the terms (`CORE.md` 12, theorem 7): at the same place in two
answers, a rule gives a stable analysis when what it reads is stable. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Stability

open answers programs planning Rules Proofs

/-! ## The place of a parameter -/

section

variable {p : Program} {F F' : List Frame}

/-- The places of a parameter, and of its request value, are in an instance frame. -/
theorem parameter_site (hp : ∀ site, failing p site = none) {place : Place} {node : Node}
    {f : Frame} {x : Usize} {definition : Definition}
    (hn : p.terms.val[place.term.val]? = some node) (hf : F[place.frame.val]? = some f)
    (hs : f.scope = node.scope) (ht : node.term = .Parameter x ∨ node.term = .Given x)
    (hd : definitionAt p F place.frame = some definition) :
    ∃ d, scopeAt p f = some (.Definition d) ∧ p.definitions.val[d.val]? = some definition := by
  obtain ⟨scope, hscope, -, hm⟩ := term_scoped hp hn
  have hx : ∃ parameter, scopeParameter p scope x = some parameter := by
    rcases ht with ht | ht <;> rw [ht] at hm <;> exact ⟨_, hm.choose_spec.1⟩
  obtain ⟨parameter, hx⟩ := hx
  have hat : scopeAt p f = some scope := by rw [scopeAt, hs]; exact hscope
  cases scope with
  | Definition d =>
    refine ⟨d, hat, ?_⟩
    unfold scopeAt at hat
    simpa [definitionAt, hf, hat, definitionOf] using hd
  | _ => simp [scopeParameter] at hx

/-- The argument that binds a parameter is at the same place in two answers. -/
theorem argument_same (p : Program) {f f' : Frame} {own own' : Usize} (x : Usize)
    (ho : SameOrigin F F' f.origin f'.origin) (hown : Same F F' own.val own'.val) :
    Option.Rel (SamePlace F F') (argumentPlace p f own x) (argumentPlace p f' own' x) := by
  unfold argumentPlace
  generalize f.origin = o at ho
  generalize f'.origin = o' at ho
  cases ho with
  | @application pl pl' ht hs =>
    simp only [← ht]
    cases p.terms.val[pl.term.val]? with
    | none => exact .none
    | some node =>
      simp only
      split
      · rename_i application _
        cases argumentOf application.arguments.val x with
        | none => exact .none
        | some a =>
          refine .some ⟨rfl, ?_⟩
          show Same F F' (if a.literal then own else pl.frame).val
            (if a.literal then own' else pl'.frame).val
          split
          · exact hown
          · exact hs
      · exact .none
  | _ => exact .none

end

/-! ## The rules -/

section

variable {p : Program} {rows : Nat} {request request' : Request} {owners' : List intake.Owner}
  {φ : Nat → Nat} {A A' : Answer}

/-- The place of a request value that a request does not give is open, when it is required. -/
theorem given_open (hp : ∀ site, failing p site = none) (h : IsAnswer p request A) {e : Entry}
    (he : e ∈ A.entries.val) {f : Frame} {d x : Usize} {definition : Definition}
    {parameter : Parameter} (hf : A.frames.val[e.place.frame.val]? = some f)
    (hs : scopeAt p f = some (.Definition d)) (hd : p.definitions.val[d.val]? = some definition)
    (hx : definition.parameters.val[x.val]? = some parameter)
    (ht : e.place.term = parameter.given) (hg : provided request f x = none)
    (hl : parameter.declared.list = none) : (reading e.analysis).openKeys ≠ ∅ := by
  obtain ⟨node, f₀, hn, hf₀, -, reads, -, hrule⟩ := h.ruled e he
  obtain ⟨-, ⟨node', hn', -, hterm⟩, -⟩ := parameter_scoped hp hd hx
  rw [ht, hn'] at hn
  obtain rfl := Option.some.inj hn
  rw [hterm] at hrule
  obtain ⟨f₁, definition', parameter', hf₁, hd', hx', hrule⟩ := hrule
  obtain rfl := Option.some.inj (hf₁.symm.trans hf)
  have hd'' : definitionAt p A.frames.val e.place.frame = some definition := by
    unfold scopeAt at hs
    simp [definitionAt, hf, hs, definitionOf, hd]
  obtain rfl := Option.some.inj (hd'.symm.trans hd'')
  obtain rfl := Option.some.inj (hx'.symm.trans hx)
  rw [hg] at hrule
  obtain ⟨-, hrule⟩ := hrule
  rw [ite_eq_left hl] at hrule
  rw [hrule]
  simp

/-- What a parameter is before its predicates. -/
theorem raw_stable (hp : ∀ site, failing p site = none) (ho' : OwnersOk p rows request' owners')
    (hx : Extends p owners' φ request request') (h : Good p request A) (h' : Good p request' A')
    {place place' : Place} (hs : SamePlace A.frames.val A'.frames.val place place') {f f' : Frame}
    (hf : A.frames.val[place.frame.val]? = some f)
    (hf' : A'.frames.val[place'.frame.val]? = some f') {d x : Usize} {definition : Definition}
    {parameter : Parameter} (hat : scopeAt p f = some (.Definition d))
    (hat' : scopeAt p f' = some (.Definition d))
    (hd : p.definitions.val[d.val]? = some definition)
    (hpx : definition.parameters.val[x.val]? = some parameter)
    (hentries : ∀ y ∈ (raw p request (analysisAt A.entries.val) f parameter place x).reads,
      ∃ e ∈ A.entries.val, e.place = y.1)
    (hk : Known A.frames.val A'.frames.val (analysisAt A.entries.val) (analysisAt A'.entries.val)
      (raw p request (analysisAt A.entries.val) f parameter place x).reads
      (raw p request' (analysisAt A'.entries.val) f' parameter place' x).reads) :
    Stable A.frames.val A'.frames.val
      (raw p request (analysisAt A.entries.val) f parameter place x).reading
      (raw p request' (analysisAt A'.entries.val) f' parameter place' x).reading ∧
    ((raw p request (analysisAt A.entries.val) f parameter place x).reading.openKeys = ∅ →
      (raw p request (analysisAt A.entries.val) f parameter place x).provided =
        (raw p request' (analysisAt A'.entries.val) f' parameter place' x).provided) := by
  have hh := hs.2.holds hp ho' hx h h' hf hf'
  have harg := argument_same p x (hs.2.elim hf hf').2.1 hs.2
  unfold Rules.raw at hk hentries ⊢
  generalize argumentPlace p f place.frame x = ap at harg hk hentries ⊢
  generalize argumentPlace p f' place'.frame x = ap' at harg hk ⊢
  cases harg with
  | some harg => exact ⟨hk.head harg, fun _ => rfl⟩
  | none =>
    simp only at hk hentries ⊢
    cases hg : provided request f x with
    | some g =>
      obtain ⟨g', hg', -⟩ := same_provided hx hh.part hg
      simp only [hg, hg'] at hk ⊢
      exact ⟨hk.head ⟨rfl, hs.2⟩, fun _ => trivial⟩
    | none =>
      cases hg' : provided request' f' x with
      | none =>
        simp only [hg, hg'] at hk ⊢
        cases hdef : parameter.default with
        | none => simp only [hdef] at hk ⊢; exact ⟨hk.head ⟨rfl, hs.2⟩, fun _ => trivial⟩
        | some t => simp only [hdef] at hk ⊢; exact ⟨hk.head ⟨rfl, hs.2⟩, fun _ => trivial⟩
      | some g' =>
        obtain ⟨hdef, hl⟩ := more_provided hp ho' hx h' hf' hh.part hat' hd hpx hg hg'
        simp only [hg, hg', hdef] at hk hentries ⊢
        refine ⟨hk.head ⟨rfl, hs.2⟩, fun hopen => ?_⟩
        obtain ⟨e, he, hplace⟩ := hentries _ List.mem_cons_self
        simp only at hplace
        rw [← hplace, Explanation.analysisAt_entry h.isAnswer.once he] at hopen
        exact absurd hopen (given_open hp h.isAnswer he (by rw [hplace]; exact hf) hat hd hpx
          (by rw [hplace]) hg hl)

/-- The place of the request value of a parameter. -/
theorem given_stable (hp : ∀ site, failing p site = none) (ho' : OwnersOk p rows request' owners')
    (hx : Extends p owners' φ request request') (h : Good p request A) (h' : Good p request' A')
    {place place' : Place} (hs : SamePlace A.frames.val A'.frames.val place place') {node : Node}
    {f f' : Frame} (hn : p.terms.val[place.term.val]? = some node)
    (hf : A.frames.val[place.frame.val]? = some f)
    (hf' : A'.frames.val[place'.frame.val]? = some f') (hscope : f.scope = node.scope) {x : Usize}
    (ht : node.term = .Given x) {α α' : Analyses} {a a' : Reading}
    {reads reads' : List (Place × Bool)}
    (hr : GivenRule p request A.frames.val α place x a reads)
    (hr' : GivenRule p request' A'.frames.val α' place' x a' reads')
    (hk : Known A.frames.val A'.frames.val α α' reads reads') :
    Stable A.frames.val A'.frames.val a a' := by
  have hh := hs.2.holds hp ho' hx h h' hf hf'
  obtain ⟨g₀, definition, parameter, hg₀, hd, hpx, hr⟩ := hr
  obtain ⟨g₀', definition', parameter', hg₀', hd', hpx', hr'⟩ := hr'
  obtain rfl := Option.some.inj (hg₀.symm.trans hf)
  obtain rfl := Option.some.inj (hg₀'.symm.trans hf')
  rw [← definitionAt_same hs.2, hd] at hd'
  obtain rfl := Option.some.inj hd'
  obtain rfl := Option.some.inj (hpx'.symm.trans hpx)
  obtain ⟨d, hat, hdef⟩ := parameter_site hp hn hf hscope (.inr ht) hd
  have hat' : scopeAt p g₀' = some (.Definition d) := by
    rw [scopeAt, ← (hs.2.elim hf hf').1]; exact hat
  cases hg : provided request g₀ x with
  | none =>
    rw [hg] at hr
    obtain ⟨-, hr⟩ := hr
    by_cases hl : parameter'.declared.list = none
    · rw [ite_eq_left hl] at hr
      subst hr
      exact missing_stable _ _ _
    · rw [ite_eq_right hl] at hr
      subst hr
      cases hg' : provided request' g₀' x with
      | some g' => exact absurd (more_provided hp ho' hx h' hf' hh.part hat' hdef hpx hg hg').2 hl
      | none =>
        rw [hg'] at hr'
        obtain ⟨-, hr'⟩ := hr'
        rw [ite_eq_right hl] at hr'
        subst hr'
        exact settledValue_stable (.list .nil)
  | some g =>
    obtain ⟨g', hg', hsame⟩ := same_provided hx hh.part hg
    rw [hg] at hr
    rw [hg'] at hr'
    have plain : ∀ {g : Given},
        (match measureOf parameter'.declared with
          | some m => GivenMeasure p A.frames.val α place (offsetOf request.instant) m.family
              parameter'.owner g a reads
          | none => a = constant (givenOut ⟨0#usize, none, fun _ => 0,
              offsetOf request.instant⟩ g) ∧ reads = []) →
        (match measureOf parameter'.declared with
          | some m => GivenMeasure p A'.frames.val α' place' (offsetOf request'.instant) m.family
              parameter'.owner g a' reads'
          | none => a' = constant (givenOut ⟨0#usize, none, fun _ => 0,
              offsetOf request'.instant⟩ g) ∧ reads' = []) →
        Stable A.frames.val A'.frames.val a a' := by
      intro g hr hr'
      rw [hx.instant] at hr'
      cases hm : measureOf parameter'.declared with
      | some m =>
        rw [hm] at hr hr'
        exact givenMeasure_stable hs.2 hr hr' hk
      | none =>
        rw [hm] at hr hr'
        obtain ⟨rfl, -⟩ := hr
        obtain ⟨rfl, -⟩ := hr'
        exact constant_stable (givenOut_same (reader_same .none) _)
    cases hsame with
    | item => exact plain hr hr'
    | list => exact plain hr hr'
    | @rows ns ns' hlen _ =>
      obtain ⟨-, d₁, is, hd₁, hare, rfl⟩ := hr
      obtain ⟨-, d₂, is', hd₂, hare', rfl⟩ := hr'
      obtain rfl := Option.some.inj (hd₁.symm.trans hd₂)
      exact settledValue_stable (.list (same_rows hare hare' hs hlen ns.property))

/-- The place of a parameter. -/
theorem parameter_stable (hp : ∀ site, failing p site = none)
    (ho' : OwnersOk p rows request' owners') (hx : Extends p owners' φ request request')
    (h : Good p request A) (h' : Good p request' A') {place place' : Place}
    (hs : SamePlace A.frames.val A'.frames.val place place') {node : Node} {f f' : Frame}
    (hn : p.terms.val[place.term.val]? = some node)
    (hf : A.frames.val[place.frame.val]? = some f)
    (hf' : A'.frames.val[place'.frame.val]? = some f') (hscope : f.scope = node.scope) {x : Usize}
    (ht : node.term = .Parameter x) {a a' : Reading} {reads reads' : List (Place × Bool)}
    (hr : ParameterRule p request A.frames.val (analysisAt A.entries.val) place x a reads)
    (hr' : ParameterRule p request' A'.frames.val (analysisAt A'.entries.val) place' x a' reads')
    (hentries : ∀ y ∈ reads, ∃ e ∈ A.entries.val, e.place = y.1)
    (hk : Known A.frames.val A'.frames.val (analysisAt A.entries.val) (analysisAt A'.entries.val)
      reads reads') : Stable A.frames.val A'.frames.val a a' := by
  obtain ⟨g₀, definition, parameter, hg₀, hd, hpx, hr⟩ := hr
  obtain ⟨g₀', definition', parameter', hg₀', hd', hpx', hr'⟩ := hr'
  obtain rfl := Option.some.inj (hg₀.symm.trans hf)
  obtain rfl := Option.some.inj (hg₀'.symm.trans hf')
  rw [← definitionAt_same hs.2, hd] at hd'
  obtain rfl := Option.some.inj hd'
  obtain rfl := Option.some.inj (hpx'.symm.trans hpx)
  obtain ⟨d, hat, hdef⟩ := parameter_site hp hn hf hscope (.inl ht) hd
  have hat' : scopeAt p g₀' = some (.Definition d) := by
    rw [scopeAt, ← (hs.2.elim hf hf').1]; exact hat
  have hsub : (raw p request (analysisAt A.entries.val) g₀ parameter' place x).reads ⊆ reads := by
    rcases hr with ⟨-, -, rfl⟩ | ⟨v, k, -, -, -, -, rfl⟩
    · exact List.Subset.refl _
    · exact List.subset_append_left _ _
  have hsub' : (raw p request' (analysisAt A'.entries.val) g₀' parameter' place' x).reads ⊆
      reads' := by
    rcases hr' with ⟨-, -, rfl⟩ | ⟨v, k, -, -, -, -, rfl⟩
    · exact List.Subset.refl _
    · exact List.subset_append_left _ _
  obtain ⟨hraw, hprov⟩ := raw_stable hp ho' hx h h' hs hf hf' hat hat' hdef hpx
    (fun y hy => hentries y (hsub hy)) (hk.mono hsub hsub')
  exact refine_stable hs hprov hr hr' hraw
    (fun k k' v v' hv hP hP' => same_predicate hP hP' hs hv) hk

/-- The rule of a term at the same place in two answers. -/
theorem rule_stable (hp : ∀ site, failing p site = none)
    (ho' : OwnersOk p rows request' owners') (hx : Extends p owners' φ request request')
    (h : Good p request A) (h' : Good p request' A') {place place' : Place}
    (hs : SamePlace A.frames.val A'.frames.val place place') {node : Node} {f f' : Frame}
    (hn : p.terms.val[place.term.val]? = some node)
    (hf : A.frames.val[place.frame.val]? = some f)
    (hf' : A'.frames.val[place'.frame.val]? = some f') (hscope : f.scope = node.scope)
    {a a' : Reading} {reads reads' : List (Place × Bool)}
    (hr : Rule p request A.frames.val (analysisAt A.entries.val) place a reads node.term)
    (hr' : Rule p request' A'.frames.val (analysisAt A'.entries.val) place' a' reads' node.term)
    (hentries : ∀ y ∈ reads, ∃ e ∈ A.entries.val, e.place = y.1)
    (hk : Known A.frames.val A'.frames.val (analysisAt A.entries.val) (analysisAt A'.entries.val)
      reads reads') : Stable A.frames.val A'.frames.val a a' := by
  have hh := hs.2.holds hp ho' hx h h' hf hf'
  have hi := hs.2
  have hsc := term_scoped hp hn
  have hin : ∀ d, (p.scopes.val[node.scope.val]?.bind definitionOf) = some d →
      Same A.frames.val A'.frames.val f.instance.val f'.instance.val := by
    intro d hd
    rw [Option.bind_eq_some_iff] at hd
    obtain ⟨scope, h1, h2⟩ := hd
    exact hh.instance' scope d (by rw [scopeAt, hscope]; exact h1) h2
  cases ht : node.term with
  | Boolean b =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    exact settledValue_stable .boolean
  | Number r =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    exact settledValue_stable .number
  | Ratio r =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    exact settledValue_stable .ratio
  | Text t =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    exact settledValue_stable .text
  | Date d =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    rw [hx.instant]
    exact settledValue_stable .date
  | Time t =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    rw [hx.instant]
    exact settledValue_stable .time
  | Instant =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    rw [hx.instant]
    exact settledValue_stable .date
  | Veto k m =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    exact veto_stable k m
  | Parameter x =>
    rw [ht] at hr hr'
    exact parameter_stable hp ho' hx h h' hs hn hf hf' hscope ht hr hr' hentries hk
  | Given x =>
    rw [ht] at hr hr'
    exact given_stable hp ho' hx h h' hs hn hf hf' hscope ht hr hr' hk
  | Read l =>
    rw [ht] at hr hr'
    obtain ⟨_, -, -, hm⟩ := hsc
    rw [ht] at hm
    obtain ⟨definition, hdef, -⟩ := hm
    have hsame : Same A.frames.val A'.frames.val f.instance.val f'.instance.val := by
      cases hd : p.scopes.val[node.scope.val]?.bind definitionOf with
      | some d => exact hin d hd
      | none =>
        unfold scopeDefinition at hdef
        rw [Option.bind_eq_bind, Option.bind_eq_bind, ← Option.bind_assoc, hd] at hdef
        simp at hdef
    obtain ⟨g, D, fld, hg, hD, hfld, hfo⟩ := hr
    obtain ⟨g', D', fld', hg', hD', hfld', hfo'⟩ := hr'
    obtain rfl := Option.some.inj (hf.symm.trans hg)
    obtain rfl := Option.some.inj (hf'.symm.trans hg')
    rw [← definitionAt_same hsame, hD] at hD'
    obtain rfl := Option.some.inj hD'
    obtain rfl := Option.some.inj (hfld.symm.trans hfld')
    exact follows_stable (pl := ⟨f.instance, fld.2.2⟩) (pl' := ⟨f'.instance, fld.2.2⟩) ⟨rfl, hsame⟩
      hfo hfo' hk
  | Binder k =>
    rw [ht] at hr hr'
    obtain ⟨g, b, hg, hb, he⟩ := hr
    obtain ⟨g', b', hg', hb', he'⟩ := hr'
    obtain rfl := Option.some.inj (hg.symm.trans hf)
    obtain rfl := Option.some.inj (hg'.symm.trans hf')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    refine force_stable ((hs.2.elim hf hf').2.2.get (j := k.val) ?_ ?_) hk
    · rw [List.getElem?_map, hb]; rfl
    · rw [List.getElem?_map, hb']; rfl
  | Implicit g =>
    rw [ht] at hr hr'
    obtain ⟨f₀, b, hf₀, hb, hr⟩ := hr
    obtain ⟨f₀', b', hf₀', hb', hr'⟩ := hr'
    obtain rfl := Option.some.inj (hf₀.symm.trans hf)
    obtain rfl := Option.some.inj (hf₀'.symm.trans hf')
    have hbind := forall₂_get hh.implicits hb hb'
    cases hbind with
    | place hpl => exact follows_stable hpl hr hr' hk
    | root =>
      obtain ⟨i, hi, hfo⟩ := hr
      obtain ⟨i', hi', hfo'⟩ := hr'
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      refine follows_stable (pl := ⟨0#usize, i.root⟩) (pl' := ⟨0#usize, i.root⟩) ⟨rfl, ?_⟩
        hfo hfo' hk
      exact (same_root h.isAnswer.root h'.isAnswer.root h.tree h'.tree hp).1
  | Project e label ds =>
    rw [ht] at hr hr'
    exact project_stable (operand := ⟨place.frame, e⟩) (operand' := ⟨place'.frame, e⟩) ⟨rfl, hi⟩
      hr hr' hk
  | Apply application =>
    rw [ht] at hr hr'
    obtain ⟨_, i, -, rfl, -, hw⟩ := hr
    obtain ⟨_, i', -, rfl, -, hw'⟩ := hr'
    exact settledValue_stable (same_application hw hw' hs)
  | Primitive op es =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact primitive_stable op (samePlaces hi _) hk
  | Junction β es =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact junctionOf_stable β (samePlaces hi _) hk
  | Choose d bs =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    refine choose_stable (forall₂_reverse (forall₂_map (R := Eq) (forall₂_self fun _ _ => rfl) ?_))
      (.some ⟨rfl, hi⟩) hk
    rintro b _ rfl
    exact ⟨⟨rfl, hi⟩, ⟨rfl, hi⟩⟩
  | Probe e =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact probe_stable (hk.head ⟨rfl, hi⟩)
  | List es =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    have := places_same (samePlaces hi es.val)
    rw [List.map_map, List.map_map] at this
    exact settledValue_stable this
  | Each each =>
    rw [ht] at hr hr'
    refine each_stable hi hr hr' (fun es es' ks ks' hlist he hks hks' => ?_) hk
    exact same_elements hks hks' hs he (Explanation.listsWithin_entries _ _ _ hlist)
  | End last list =>
    rw [ht] at hr hr'
    exact end_stable (list := ⟨place.frame, list⟩) (list' := ⟨place'.frame, list⟩) ⟨rfl, hi⟩
      hr hr' hk
  | Own =>
    rw [ht] at hr hr'
    obtain ⟨scope, hscope', -, hown⟩ := hsc
    rw [ht] at hown
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hown
    obtain ⟨g, hg, rfl, -⟩ := hr
    obtain ⟨g', hg', rfl, -⟩ := hr'
    obtain rfl := Option.some.inj (hg.symm.trans hf)
    obtain rfl := Option.some.inj (hg'.symm.trans hf')
    exact settledValue_stable (.instance' (hin d (by rw [hscope']; exact hd)))
  | Quantity q =>
    rw [ht] at hr hr'
    exact quantity_stable hi hr hr' hk
  | Magnitude m =>
    rw [ht] at hr hr'
    exact magnitude_stable hi hr hr' hk
  | Sized op es sizing =>
    rw [ht] at hr hr'
    exact sized_stable hi hr hr' hk

end

end Lemma.Stability
