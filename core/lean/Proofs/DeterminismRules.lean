import Proofs.DeterminismCombinators
import Proofs.DeterminismFrames
import Proofs.Stability

/-! Determinism of the rules of the terms (`CORE.md` 12, theorem 3): at the same place in two
answers for one request, a rule gives the same analysis and the same reads, when what it reads is
the same. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Determinism

open evaluation.values evaluation.answer ir.program evaluation.request planning planning.rejections planning.layout Specification Proofs Stability

section

variable {p : Program} {request : Request} {A A' : Answer}

/-- What a parameter is before its predicates. -/
theorem raw_agree {F F' : List Frame} {α α' : Analyses} {place place' : Place}
    (hs : SamePlace F F' place place') {f f' : Frame} {parameter : Parameter} (x : Usize)
    (ho : SameOrigin F F' f.origin f'.origin) (hpart : f.part = f'.part)
    (hk : Shared F F' α α' (raw p request α f parameter place x).reads
      (raw p request α' f' parameter place' x).reads) :
    SameRule F F' ((raw p request α f parameter place x).reading,
        (raw p request α f parameter place x).reads)
      ((raw p request α' f' parameter place' x).reading,
        (raw p request α' f' parameter place' x).reads) ∧
    (raw p request α f parameter place x).provided =
      (raw p request α' f' parameter place' x).provided := by
  have harg := argument_same p x ho hs.2
  have hprov : provided request f x = provided request f' x := by
    rw [provided_eq, provided_eq, hpart]
  unfold Specification.raw at hk ⊢
  rw [← hprov] at hk ⊢
  generalize argumentPlace p f place.frame x = ap at harg hk ⊢
  generalize argumentPlace p f' place'.frame x = ap' at harg hk ⊢
  cases harg with
  | some harg => exact ⟨⟨hk.head harg, .cons ⟨harg, rfl⟩ .nil⟩, rfl⟩
  | none =>
    simp only at hk ⊢
    cases hg : provided request f x with
    | some g =>
      simp only [hg] at hk ⊢
      exact ⟨⟨hk.head ⟨rfl, hs.2⟩, .cons ⟨⟨rfl, hs.2⟩, rfl⟩ .nil⟩, trivial⟩
    | none =>
      simp only [hg] at hk ⊢
      cases hdef : parameter.default with
      | none =>
        simp only [hdef] at hk ⊢
        exact ⟨⟨hk.head ⟨rfl, hs.2⟩, .cons ⟨⟨rfl, hs.2⟩, rfl⟩ .nil⟩, trivial⟩
      | some t =>
        simp only [hdef] at hk ⊢
        exact ⟨⟨hk.head ⟨rfl, hs.2⟩, .cons ⟨⟨rfl, hs.2⟩, rfl⟩ .nil⟩, trivial⟩

/-- The place of the request value of a parameter. -/
theorem given_agree {F F' : List Frame} {α α' : Analyses} {place place' : Place}
    (hs : SamePlace F F' place place') {f f' : Frame} (hf : F[place.frame.val]? = some f)
    (hf' : F'[place'.frame.val]? = some f') (hpart : f.part = f'.part) {x : Usize}
    {a a' : Reading} {reads reads' : List (Place × Bool)}
    (hr : GivenRule p request F α place x a reads)
    (hr' : GivenRule p request F' α' place' x a' reads')
    (hk : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  obtain ⟨g₀, definition, parameter, hg₀, hd, hpx, hr⟩ := hr
  obtain ⟨g₀', definition', parameter', hg₀', hd', hpx', hr'⟩ := hr'
  obtain rfl := Option.some.inj (hg₀.symm.trans hf)
  obtain rfl := Option.some.inj (hg₀'.symm.trans hf')
  rw [← definitionAt_same hs.2, hd] at hd'
  obtain rfl := Option.some.inj hd'
  obtain rfl := Option.some.inj (hpx'.symm.trans hpx)
  have hprov : provided request g₀' x = provided request g₀ x := by
    rw [provided_eq, provided_eq, hpart]
  rw [hprov] at hr'
  cases hg : provided request g₀ x with
  | none =>
    rw [hg] at hr hr'
    obtain ⟨rfl, hr⟩ := hr
    obtain ⟨rfl, hr'⟩ := hr'
    by_cases hl : parameter'.declared.list = none
    · rw [ite_eq_left hl] at hr hr'
      subst hr hr'
      have hkey : SameKeys F F' {(⟨place.frame, parameter'.term⟩ : Place)}
          {(⟨place'.frame, parameter'.term⟩ : Place)} := keys_singleton ⟨rfl, hs.2⟩
      exact ⟨⟨.veto (.missing hkey), hkey, hkey⟩, .nil⟩
    · rw [ite_eq_right hl] at hr hr'
      subst hr hr'
      exact ⟨settledValue_agree (.list .nil), .nil⟩
  | some g =>
    rw [hg] at hr hr'
    have plain : ∀ {g : Given},
        (match measureOf parameter'.declared with
          | some m => GivenMeasure p F α place (offsetOf request.instant) m.family
              parameter'.owner g a reads
          | none => a = constant (givenOut ⟨0#usize, none, fun _ => 0,
              offsetOf request.instant⟩ g) ∧ reads = []) →
        (match measureOf parameter'.declared with
          | some m => GivenMeasure p F' α' place' (offsetOf request.instant) m.family
              parameter'.owner g a' reads'
          | none => a' = constant (givenOut ⟨0#usize, none, fun _ => 0,
              offsetOf request.instant⟩ g) ∧ reads' = []) →
        SameRule F F' (a, reads) (a', reads') := by
      intro g hr hr'
      cases hm : measureOf parameter'.declared with
      | some m =>
        rw [hm] at hr hr'
        exact givenMeasure_agree hs.2 hr hr' hk
      | none =>
        rw [hm] at hr hr'
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨rfl, rfl⟩ := hr'
        exact ⟨constant_agree (givenOut_same (reader_same .none) _), .nil⟩
    cases g with
    | Item => exact plain hr hr'
    | List => exact plain hr hr'
    | Rows ns =>
      obtain ⟨rfl, d₁, is, hd₁, hare, rfl⟩ := hr
      obtain ⟨rfl, d₂, is', hd₂, hare', rfl⟩ := hr'
      obtain rfl := Option.some.inj (hd₁.symm.trans hd₂)
      exact ⟨settledValue_agree (.list (same_rows hare hare' hs rfl ns.property)), .nil⟩

/-- The place of a parameter. -/
theorem parameter_agree {F F' : List Frame} {α α' : Analyses} {place place' : Place}
    (hs : SamePlace F F' place place') {f f' : Frame} (hf : F[place.frame.val]? = some f)
    (hf' : F'[place'.frame.val]? = some f') (hpart : f.part = f'.part) {x : Usize}
    {a a' : Reading} {reads reads' : List (Place × Bool)}
    (hr : ParameterRule p request F α place x a reads)
    (hr' : ParameterRule p request F' α' place' x a' reads')
    (hk : Shared F F' α α' reads reads') : SameRule F F' (a, reads) (a', reads') := by
  obtain ⟨g₀, definition, parameter, hg₀, hd, hpx, hr⟩ := hr
  obtain ⟨g₀', definition', parameter', hg₀', hd', hpx', hr'⟩ := hr'
  obtain rfl := Option.some.inj (hg₀.symm.trans hf)
  obtain rfl := Option.some.inj (hg₀'.symm.trans hf')
  rw [← definitionAt_same hs.2, hd] at hd'
  obtain rfl := Option.some.inj hd'
  obtain rfl := Option.some.inj (hpx'.symm.trans hpx)
  have hsub : (raw p request α g₀ parameter' place x).reads ⊆ reads := by
    rcases hr with ⟨-, -, rfl⟩ | ⟨v, k, -, -, -, -, rfl⟩
    · exact List.Subset.refl _
    · exact List.subset_append_left _ _
  have hsub' : (raw p request α' g₀' parameter' place' x).reads ⊆ reads' := by
    rcases hr' with ⟨-, -, rfl⟩ | ⟨v, k, -, -, -, -, rfl⟩
    · exact List.Subset.refl _
    · exact List.subset_append_left _ _
  obtain ⟨hraw, hprov⟩ := raw_agree hs x (hs.2.elim hf hf').2.1 hpart (hk.mono hsub hsub')
  exact refine_agree hs hprov hr hr' hraw
    (fun k k' v v' hv hP hP' => same_predicate hP hP' hs hv) hk

/-- The rule of a term at the same place in two answers. -/
theorem rule_agree (hp : Premises p)
    (h : Good p request A) (h' : Good p request A') {place place' : Place}
    (hs : SamePlace A.frames.val A'.frames.val place place') {node : Node} {f f' : Frame}
    (hn : p.terms.val[place.term.val]? = some node)
    (hf : A.frames.val[place.frame.val]? = some f)
    (hf' : A'.frames.val[place'.frame.val]? = some f') (hscope : f.scope = node.scope)
    {a a' : Reading} {reads reads' : List (Place × Bool)}
    (hr : Rule p request A.frames.val (analysisAt A.entries.val) place a reads node.term)
    (hr' : Rule p request A'.frames.val (analysisAt A'.entries.val) place' a' reads' node.term)
    (hk : Shared A.frames.val A'.frames.val (analysisAt A.entries.val) (analysisAt A'.entries.val)
      reads reads') : SameRule A.frames.val A'.frames.val (a, reads) (a', reads') := by
  have hh := same_held hp h h' hs.2 hf hf'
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
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨settledValue_agree .boolean, .nil⟩
  | Number r =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨settledValue_agree .number, .nil⟩
  | Ratio r =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨settledValue_agree .ratio, .nil⟩
  | Text t =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨settledValue_agree .text, .nil⟩
  | Date d =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨settledValue_agree .date, .nil⟩
  | Time t =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨settledValue_agree .time, .nil⟩
  | Instant =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨settledValue_agree .date, .nil⟩
  | Veto k m =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨veto_agree k m, .nil⟩
  | Parameter x =>
    rw [ht] at hr hr'
    exact parameter_agree hs hf hf' hh.part hr hr' hk
  | Given x =>
    rw [ht] at hr hr'
    exact given_agree hs hf hf' hh.part hr hr' hk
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
    exact follows_agree (pl := ⟨f.instance, fld.2.2⟩) (pl' := ⟨f'.instance, fld.2.2⟩) ⟨rfl, hsame⟩
      hfo hfo' hk
  | Binder k =>
    rw [ht] at hr hr'
    obtain ⟨g, b, hg, hb, he⟩ := hr
    obtain ⟨g', b', hg', hb', he'⟩ := hr'
    obtain rfl := Option.some.inj (hg.symm.trans hf)
    obtain rfl := Option.some.inj (hg'.symm.trans hf')
    rw [he, he']
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
    refine force_agree ((hs.2.elim hf hf').2.2.get (j := k.val) ?_ ?_) hk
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
    | place hpl => exact follows_agree hpl hr hr' hk
    | root =>
      obtain ⟨i, hi, hfo⟩ := hr
      obtain ⟨i', hi', hfo'⟩ := hr'
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      refine follows_agree (pl := ⟨0#usize, i.root⟩) (pl' := ⟨0#usize, i.root⟩) ⟨rfl, ?_⟩
        hfo hfo' hk
      exact (same_root h.isAnswer.root h'.isAnswer.root h.tree h'.tree hp).1
  | Project e label ds =>
    rw [ht] at hr hr'
    exact project_agree (operand := ⟨place.frame, e⟩) (operand' := ⟨place'.frame, e⟩) ⟨rfl, hi⟩
      hr hr' hk
  | Apply application =>
    rw [ht] at hr hr'
    obtain ⟨_, i, -, rfl, rfl, hw⟩ := hr
    obtain ⟨_, i', -, rfl, rfl, hw'⟩ := hr'
    exact ⟨settledValue_agree (same_application hw hw' hs), .nil⟩
  | Primitive op es =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact primitive_agree op (samePlaces hi _) hk
  | Junction β es =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact junctionOf_agree β (samePlaces hi _) hk
  | Choose d bs =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    refine choose_agree (forall₂_reverse (forall₂_map (R := Eq) (forall₂_self fun _ _ => rfl) ?_))
      (.some ⟨rfl, hi⟩) hk
    rintro b _ rfl
    exact ⟨⟨rfl, hi⟩, ⟨rfl, hi⟩⟩
  | Probe e =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    exact ⟨probe_agree (hk.head ⟨rfl, hi⟩), .cons ⟨⟨rfl, hi⟩, rfl⟩ .nil⟩
  | List es =>
    rw [ht] at hr hr'
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hr'
    have := places_same (samePlaces hi es.val)
    rw [List.map_map, List.map_map] at this
    exact ⟨settledValue_agree this, .nil⟩
  | Each each =>
    rw [ht] at hr hr'
    refine each_agree hi hr hr' (fun es es' ks ks' hlist he hks hks' => ?_) hk
    exact same_elements hks hks' hs he (Explanation.listsWithin_entries _ _ _ hlist)
  | End last list =>
    rw [ht] at hr hr'
    exact end_agree (list := ⟨place.frame, list⟩) (list' := ⟨place'.frame, list⟩) ⟨rfl, hi⟩
      hr hr' hk
  | Own =>
    rw [ht] at hr hr'
    obtain ⟨scope, hscope', -, hown⟩ := hsc
    rw [ht] at hown
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hown
    obtain ⟨g, hg, rfl, rfl⟩ := hr
    obtain ⟨g', hg', rfl, rfl⟩ := hr'
    obtain rfl := Option.some.inj (hg.symm.trans hf)
    obtain rfl := Option.some.inj (hg'.symm.trans hf')
    exact ⟨settledValue_agree (.instance' (hin d (by rw [hscope']; exact hd))), .nil⟩
  | Quantity q =>
    rw [ht] at hr hr'
    exact quantity_agree hi hr hr' hk
  | Magnitude m =>
    rw [ht] at hr hr'
    exact magnitude_agree hi hr hr' hk
  | Sized op es sizing =>
    rw [ht] at hr hr'
    exact sized_agree hi hr hr' hk

end

end Lemma.Determinism
