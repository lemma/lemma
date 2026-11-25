import Proofs.Explanation
import Proofs.NoGiven
import Proofs.StabilityCombinators

/-! Stability of the rules of the terms (`CORE.md` 12, theorem 7): at the same place in two
answers, what a rule gives stays when what it reads stays. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Stability

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification Proofs

/-! ## The place of a parameter -/

section

variable {p : Program} {F F' : List Frame}

/-- The places of a parameter, and of its request value, are in an instance frame. -/
theorem parameter_site (hp : Premises p) {place : Place} {node : Node}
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

variable {p : Program} {request request' : Request} {A A' : Answer}

/-- What a parameter is before its predicates, where both requests give it the same. -/
theorem raw_stays {place place' : Place} {f f' : Frame}
    {F F' : List Frame} {α α' : Analyses} (hs : SamePlace F F' place place')
    {x : Usize} {parameter : Parameter} (ho : SameOrigin F F' f.origin f'.origin)
    (hg : argumentPlace p f place.frame x = none →
      SameGiven (provided request f x) (provided request' f' x))
    (hk : Known F F' α α' (raw p request α f parameter place x).reads
      (raw p request' α' f' parameter place' x).reads) :
    Stays F F' (raw p request α f parameter place x).outcome
      (raw p request' α' f' parameter place' x).outcome ∧
    (raw p request α f parameter place x).provided =
      (raw p request' α' f' parameter place' x).provided := by
  have harg := argument_same p x ho hs.2
  unfold Specification.raw at hk ⊢
  generalize argumentPlace p f place.frame x = argument at harg hg hk ⊢
  generalize argumentPlace p f' place'.frame x = argument' at harg hk ⊢
  cases harg with
  | some harg => exact ⟨hk.head harg, rfl⟩
  | none =>
    have hg := hg rfl
    generalize provided request f x = g at hg hk ⊢
    generalize provided request' f' x = g' at hg hk ⊢
    cases hg with
    | nothing =>
      cases hd : parameter.default <;>
        (simp only [hd] at hk ⊢; exact ⟨hk.head ⟨rfl, hs.2⟩, trivial⟩)
    | _ => exact ⟨hk.head ⟨rfl, hs.2⟩, rfl⟩

/-- The place of the request value of a parameter, where both requests give it the same. -/
theorem given_stays {F F' : List Frame} {α α' : Analyses} {place place' : Place}
    (hinstant : request'.instant = request.instant) (hs : SamePlace F F' place place')
    {f f' : Frame} (hf : F[place.frame.val]? = some f)
    (hf' : F'[place'.frame.val]? = some f') {x : Usize}
    (hg : SameGiven (provided request f x) (provided request' f' x)) {a a' : Out}
    {reads reads' : List Place} (hr : GivenRule p request F α place x a reads)
    (hr' : GivenRule p request' F' α' place' x a' reads')
    (hk : Known F F' α α' reads reads') : Stays F F' a a' := by
  obtain ⟨g₀, definition, parameter, hg₀, hd, hpx, hr⟩ := hr
  obtain ⟨g₀', definition', parameter', hg₀', hd', hpx', hr'⟩ := hr'
  obtain rfl := Option.some.inj (hg₀.symm.trans hf)
  obtain rfl := Option.some.inj (hg₀'.symm.trans hf')
  rw [← definitionAt_same hs.2, hd] at hd'
  obtain rfl := Option.some.inj hd'
  obtain rfl := Option.some.inj (hpx'.symm.trans hpx)
  have plain : ∀ {g : Given},
      (match measureOf parameter'.declared with
        | some m => GivenMeasure p F α place (offsetOf request.instant) m.family
            parameter'.owner g a reads
        | none => a = givenOut ⟨0#usize, none, fun _ => 0, offsetOf request.instant⟩ g ∧
            reads = []) →
      (match measureOf parameter'.declared with
        | some m => GivenMeasure p F' α' place' (offsetOf request'.instant) m.family
            parameter'.owner g a' reads'
        | none => a' = givenOut ⟨0#usize, none, fun _ => 0, offsetOf request'.instant⟩ g ∧
            reads' = []) →
      Stays F F' a a' := by
    intro g hr hr'
    rw [hinstant] at hr'
    cases hm : measureOf parameter'.declared with
    | some m =>
      rw [hm] at hr hr'
      exact givenMeasure_stays hs.2 hr hr' hk
    | none =>
      rw [hm] at hr hr'
      rw [hr.1, hr'.1]
      exact SameOut.stays (givenOut_same (reader_same .none) _)
  generalize provided request g₀ x = g at hg hr
  generalize provided request' g₀' x = g' at hg hr'
  cases hg with
  | nothing =>
    obtain ⟨-, hr⟩ := hr
    obtain ⟨-, hr'⟩ := hr'
    by_cases hl : parameter'.declared.list = none
    · rw [ite_eq_left hl] at hr
      rw [hr]
      exact waits_stays _ _
    · rw [ite_eq_right hl] at hr hr'
      rw [hr, hr']
      exact value_stays (.list .nil)
  | item => exact plain hr hr'
  | list => exact plain hr hr'
  | @rows ns ns' hlen =>
    obtain ⟨-, d, is, hd₁, hare, rfl⟩ := hr
    obtain ⟨-, d', is', hd₂, hare', rfl⟩ := hr'
    obtain rfl := Option.some.inj (hd₁.symm.trans hd₂)
    exact value_stays (.list (same_rows hare hare' hs hlen ns.property))
  | invalid =>
    rw [hr.2]
    exact waits_stays _ _

/-- The place of a parameter, where both requests give it the same. -/
theorem parameter_stays {F F' : List Frame} {α α' : Analyses} {place place' : Place}
    (hs : SamePlace F F' place place') {f f' : Frame} (hf : F[place.frame.val]? = some f)
    (hf' : F'[place'.frame.val]? = some f') {x : Usize}
    (hg : argumentPlace p f place.frame x = none →
      SameGiven (provided request f x) (provided request' f' x)) {a a' : Out}
    {reads reads' : List Place} (hr : ParameterRule p request F α place x a reads)
    (hr' : ParameterRule p request' F' α' place' x a' reads')
    (hk : Known F F' α α' reads reads') : Stays F F' a a' := by
  obtain ⟨g₀, definition, parameter, hg₀, hd, hpx, hr⟩ := hr
  obtain ⟨g₀', definition', parameter', hg₀', hd', hpx', hr'⟩ := hr'
  obtain rfl := Option.some.inj (hg₀.symm.trans hf)
  obtain rfl := Option.some.inj (hg₀'.symm.trans hf')
  rw [← definitionAt_same hs.2, hd] at hd'
  obtain rfl := Option.some.inj hd'
  obtain rfl := Option.some.inj (hpx'.symm.trans hpx)
  have hsub : (raw p request α g₀ parameter' place x).reads ⊆ reads := by
    rcases hr with ⟨-, -, rfl⟩ | ⟨_, _, -, -, -, -, rfl⟩
    · exact List.Subset.refl _
    · exact List.subset_append_left _ _
  have hsub' : (raw p request' α' g₀' parameter' place' x).reads ⊆ reads' := by
    rcases hr' with ⟨-, -, rfl⟩ | ⟨_, _, -, -, -, -, rfl⟩
    · exact List.Subset.refl _
    · exact List.subset_append_left _ _
  obtain ⟨hraw, hprov⟩ := raw_stays hs (hs.2.elim hf hf').2.1 hg (hk.mono hsub hsub')
  exact refine_stays hprov hr hr' hraw
    (fun _ _ _ _ hv hP hP' => same_predicate hP hP' hs hv) hk

/-- The places that both rules read stay. They do where the place is not of a request value, or both
requests give it the same. -/
theorem known_of (hp : Premises p) (hh : HoldsNoGiven p A.frames.val (analysisAt A.entries.val))
    (h : Good p request A) (h' : Good p request' A') {place place' : Place}
    (hs : SamePlace A.frames.val A'.frames.val place place') {node : Node}
    {f : Frame} (hn : p.terms.val[place.term.val]? = some node)
    (hf : A.frames.val[place.frame.val]? = some f) (hscope : f.scope = node.scope)
    (hg : ∀ x, node.term = .Parameter x → argumentPlace p f place.frame x = none →
      GivenAlike request request' A A' place.frame place'.frame x)
    {a : Out} {reads reads' : List Place}
    (hr : Rule p request A.frames.val (analysisAt A.entries.val) place a reads node.term)
    (hk : ∀ x ∈ reads, ∀ x' ∈ reads', SamePlace A.frames.val A'.frames.val x x' →
      SameAt p request request' A A' x x' →
      Stays A.frames.val A'.frames.val (analysisAt A.entries.val x) (analysisAt A'.entries.val x')) :
    Known A.frames.val A'.frames.val (analysisAt A.entries.val) (analysisAt A'.entries.val)
      reads reads' := by
  intro q hq q' hq' hsame
  refine hk q hq q' hq' hsame fun node' x hn' ht' => ?_
  have hgiven : ¬ NotGiven p q := fun hg => hg node' x hn' ht'
  by_cases hpar : ∃ y, node.term = .Parameter y
  · obtain ⟨y, hy⟩ := hpar
    rw [hy] at hr
    obtain ⟨f₀, definition, parameter, hf₀, hd, hx, harg, -, rfl⟩ := parameter_reads hp hr hq hgiven
    obtain rfl := Option.some.inj (hf₀.symm.trans hf)
    obtain ⟨d, -, hdd⟩ := parameter_site hp hn hf hscope (.inl hy) hd
    obtain ⟨-, ⟨given, hterm, -, hgt⟩, -⟩ := parameter_scoped hp hdd hx
    obtain rfl := Option.some.inj (hterm.symm.trans hn')
    obtain rfl := Term.Given.inj (hgt.symm.trans ht')
    rw [← UScalar.eq_of_val_eq (Same.right h.tree h'.tree hs.2 hsame.2)]
    exact hg y hy harg
  · exact absurd (rule_noGiven hp hh hn hr (fun y hy => hpar ⟨y, hy⟩) q hq) hgiven

/-- The rule of a term at the same place in two answers. -/
theorem rule_stays (hp : Premises p) (hinstant : request'.instant = request.instant)
    (h : Good p request A) (h' : Good p request' A') {place place' : Place}
    (hs : SamePlace A.frames.val A'.frames.val place place') {node : Node} {f f' : Frame}
    (hn : p.terms.val[place.term.val]? = some node)
    (hf : A.frames.val[place.frame.val]? = some f)
    (hf' : A'.frames.val[place'.frame.val]? = some f') (hscope : f.scope = node.scope)
    {a a' : Out} {reads reads' : List Place}
    (hr : Rule p request A.frames.val (analysisAt A.entries.val) place a reads node.term)
    (hr' : Rule p request' A'.frames.val (analysisAt A'.entries.val) place' a' reads' node.term)
    (hg : ∀ x, node.term = .Parameter x → argumentPlace p f place.frame x = none →
      SameGiven (provided request f x) (provided request' f' x))
    (hgiven : ∀ x, node.term = .Given x → SameGiven (provided request f x) (provided request' f' x))
    (hk : Known A.frames.val A'.frames.val (analysisAt A.entries.val) (analysisAt A'.entries.val)
      reads reads') : Stays A.frames.val A'.frames.val a a' := by
  have hh := hs.2.holds hp h h' hf hf'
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
    exact value_stays .boolean
  | Number r =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    exact value_stays .number
  | Ratio r =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    exact value_stays .ratio
  | Text t =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    exact value_stays .text
  | Date d =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    rw [hinstant]
    exact value_stays .date
  | Time t =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    rw [hinstant]
    exact value_stays .time
  | Instant =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    rw [hinstant]
    exact value_stays .date
  | Veto m =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    exact veto_stays _
  | Parameter x =>
    rw [ht] at hr hr'
    exact parameter_stays hs hf hf' (hg x ht) hr hr' hk
  | Given x =>
    rw [ht] at hr hr'
    exact given_stays hinstant hs hf hf' (hgiven x ht) hr hr' hk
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
    exact follows_stays (pl := ⟨f.instance, fld.2.2⟩) (pl' := ⟨f'.instance, fld.2.2⟩) ⟨rfl, hsame⟩
      hfo hfo' hk
  | Binder k =>
    rw [ht] at hr hr'
    obtain ⟨g, b, hg, hb, he⟩ := hr
    obtain ⟨g', b', hg', hb', he'⟩ := hr'
    obtain rfl := Option.some.inj (hg.symm.trans hf)
    obtain rfl := Option.some.inj (hg'.symm.trans hf')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    refine force_stays ((hs.2.elim hf hf').2.2.get (j := k.val) ?_ ?_) hk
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
    | place hpl => exact follows_stays hpl hr hr' hk
    | root =>
      obtain ⟨i, hi, hfo⟩ := hr
      obtain ⟨i', hi', hfo'⟩ := hr'
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      refine follows_stays (pl := ⟨0#usize, i.root⟩) (pl' := ⟨0#usize, i.root⟩) ⟨rfl, ?_⟩
        hfo hfo' hk
      exact (same_root h.isAnswer.root h'.isAnswer.root h.tree h'.tree hp).1
  | Project e label ds =>
    rw [ht] at hr hr'
    exact project_stays (operand := ⟨place.frame, e⟩) (operand' := ⟨place'.frame, e⟩) ⟨rfl, hi⟩
      hr hr' hk
  | Apply application =>
    rw [ht] at hr hr'
    obtain ⟨_, i, -, rfl, -, hw⟩ := hr
    obtain ⟨_, i', -, rfl, -, hw'⟩ := hr'
    exact value_stays (same_application hw hw' hs)
  | Primitive op es =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact primitive_stays op (samePlaces hi _) hk
  | Junction β es =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact junctionOf_stays β (samePlaces hi _) hk
  | Choose d bs =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    refine choose_stays (forall₂_reverse (forall₂_map (R := Eq) (forall₂_self fun _ _ => rfl) ?_))
      (.some ⟨rfl, hi⟩) hk
    rintro b _ rfl
    exact ⟨⟨rfl, hi⟩, ⟨rfl, hi⟩⟩
  | Probe e =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact probe_stays (hk.head ⟨rfl, hi⟩)
  | List es =>
    rw [ht] at hr hr'
    obtain ⟨rfl, -⟩ := hr
    obtain ⟨rfl, -⟩ := hr'
    have := places_same (samePlaces hi es.val)
    rw [List.map_map, List.map_map] at this
    exact value_stays this
  | Each each =>
    rw [ht] at hr hr'
    refine each_stays hi hr hr' (fun es es' ks ks' hlist he hks hks' => ?_) hk
    exact same_elements hks hks' hs he (Explanation.listsWithin_entries _ _ _ hlist)
  | End last list =>
    rw [ht] at hr hr'
    exact end_stays (list := ⟨place.frame, list⟩) (list' := ⟨place'.frame, list⟩) ⟨rfl, hi⟩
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
    exact value_stays (.instance' (hin d (by rw [hscope']; exact hd)))
  | Quantity q =>
    rw [ht] at hr hr'
    exact quantity_stays hi hr hr' hk
  | Magnitude m =>
    rw [ht] at hr hr'
    exact magnitude_stays hi hr hr' hk
  | Sized op es sizing =>
    rw [ht] at hr hr'
    exact sized_stays hi hr hr' hk

end

end Lemma.Stability
