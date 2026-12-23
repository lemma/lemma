module
public import Proofs.QueryVeto
public import Proofs.FinalIsFinal
public import Proofs.QueryNoCompletion
public import Proofs.QueryIrrelevance

/-! Whether an inspection needs an input is a question about completions
that settle the operand. Both an ordinary value and an established violation
settle it. The original source demand covers the comparison in either case. -/

@[expose] public section

namespace Lemma.Ir

variable {c t : Ctx} {A : Annotations} {π : Place} {k : Key}

theorem Outcome.inspectVeto_value (o : Outcome) :
    (∃ v, o.inspectVeto = .val v) ↔ o.AllFinal := by
  rw [← vetoStatus_false, ← inspectVeto_bool, inspectVeto_twice]

/-- Every missing source of the operand survives inspection and every
missing source of the comparison comes from the operand. -/
theorem Outcome.inspectVeto_present {o : Outcome} {s : Source} (hp : s.requirement = .present) :
    s ∈ o.inspectVeto.sources ↔ s ∈ o.sources := by
  by_cases h : o.AllFinal
  · have absent : s ∉ o.sources := fun hs =>
      (o.hasPresent_iff_not_allFinal.mp ⟨s, hs, hp⟩) h
    obtain ⟨v, e⟩ := o.inspectVeto_value.mpr h
    rw [e]
    exact iff_of_false (by simp [sources]) absent
  · rw [o.inspectVeto_unresolved h]

/-- A strict operation that combines violations is decidable by inspection
exactly when no operand has a missing source. This includes strict failures
where a value is impossible regardless of the other operands. -/
theorem Outcome.inspectVeto_combined {os : List Outcome} {o : Outcome}
    (combined : Outcome.combined os = some o) :
    (∃ v, o.inspectVeto = .val v) ↔ ∀ x ∈ os, x.AllFinal := by
  rw [o.inspectVeto_value]
  refine ⟨combined_allFinal combined, ?_⟩
  intro final s hs
  obtain ⟨x, hx, source⟩ := (combined_src combined).mp hs
  exact final x hx s source

/-- If a key is indispensable to a particular outcome, it is still
indispensable when observing a wider set of settled outcomes. At any
intermediate request, a settled outcome must equal the final one. -/
theorem EnablesFor.settled {narrow broad : Outcome → Prop}
    (needed : EnablesFor narrow c A π k) (includes : ∀ o, narrow o → broad o)
    (stable : ∀ o, broad o → o.AllFinal) : EnablesFor broad c A π k := by
  obtain ⟨t, ext, ⟨setup,prog,precision,ann,es,law,e,he,place,ok⟩,required⟩ := needed
  refine ⟨t, ext, ⟨setup,prog,precision,ann,es,law,e,he,place,includes _ ok⟩, ?_⟩
  rintro u cu ut ⟨setup',prog',precision',ann',es',law',e',he',place',earlier⟩
  have eq := stabilityTotalExact u t A es' es setup' setup law' law ut
    e' he' e he (place'.trans place.symm) (stable _ earlier)
  exact required u cu ut ⟨setup',prog',precision',ann',es',law',e',he',place',eq ▸ ok⟩

/-- An indispensable key for inspection enables either a value or a
fully established violation. These alternatives need not use the same
extension. An intermediate request cannot switch one decision to the other. -/
theorem inspection_enables :
    EnablesFor (fun o => ∃ v, o.inspectVeto = .val v) c A π k ↔
      EnablesValue c A π k ∨ EnablesFor (fun o => o.NoValue ∧ o.AllFinal) c A π k := by
  constructor
  · rintro ⟨t,ext,⟨setup,prog,precision,ann,es,law,e,he,place,value⟩,required⟩
    by_cases h : ∃ v, e.outcome = .val v
    · left
      refine ⟨t,ext,⟨setup,prog,precision,ann,es,law,e,he,place,h⟩,?_⟩
      rintro u cu ut ⟨s,p,d,a,xs,run,x,inxs,atx,v,hv⟩
      exact required u cu ut ⟨s,p,d,a,xs,run,x,inxs,atx,.bool false,
        Outcome.inspectVeto_bool.mpr (Outcome.vetoStatus_false.mpr ⟨v,hv⟩)⟩
    · right
      refine ⟨t,ext,⟨setup,prog,precision,ann,es,law,e,he,place,
        fun v eq => h ⟨v,eq⟩, e.outcome.inspectVeto_value.mp value⟩,?_⟩
      rintro u cu ut ⟨s,p,d,a,xs,run,x,inxs,atx,no,final⟩
      exact required u cu ut ⟨s,p,d,a,xs,run,x,inxs,atx,.bool true,
        Outcome.inspectVeto_bool.mpr (Outcome.vetoStatus_true.mpr ⟨no,final⟩)⟩
  · rintro (ordinary | failed)
    · apply EnablesFor.settled ordinary _ (fun o => o.inspectVeto_value.mp)
      rintro _ ⟨v,rfl⟩
      exact ⟨.bool false,rfl⟩
    · exact failed.settled (fun o h => o.inspectVeto_value.mpr h.2)
        (fun o => o.inspectVeto_value.mp)

/-- Inspection retains every key that can enable an operand value.
Its additional keys have a concrete witness leading to an all-final
violation. A missing source by itself is insufficient. -/
theorem inspection_needed :
    NeededAfter Outcome.inspectVeto c A π k ↔ SemanticNeeded c A π k ∨
      ∃ r es, Extends c r ∧ Setup r A ∧ TotalLaw r es ∧ r.req k = none ∧
        (∃ e ∈ es, e.place = π ∧ ∃ s ∈ e.outcome.sources,
          s.requirement = .present ∧ s.keyOf = some k) ∧
        EnablesFor (fun o => o.NoValue ∧ o.AllFinal) r A π k := by
  constructor
  · rintro ⟨r,es,ext,setup,law,absent,⟨e,he,place,s,source,hp,key⟩,enabled⟩
    have read := (Outcome.inspectVeto_present hp).mp source
    rcases inspection_enables.mp enabled with value | veto
    · exact .inl ⟨r,es,ext,setup,law,absent,⟨e,he,place,s,read,hp,key⟩,value⟩
    · exact .inr ⟨r,es,ext,setup,law,absent,⟨e,he,place,s,read,hp,key⟩,veto⟩
  · rintro (⟨r,es,ext,setup,law,absent,⟨e,he,place,s,source,hp,key⟩,value⟩ |
      ⟨r,es,ext,setup,law,absent,⟨e,he,place,s,source,hp,key⟩,veto⟩)
    · exact ⟨r,es,ext,setup,law,absent,⟨e,he,place,s,
        (Outcome.inspectVeto_present hp).mpr source,hp,key⟩,inspection_enables.mpr (.inl value)⟩
    · exact ⟨r,es,ext,setup,law,absent,⟨e,he,place,s,
        (Outcome.inspectVeto_present hp).mpr source,hp,key⟩,inspection_enables.mpr (.inr veto)⟩

/-- This statement concerns the semantic query. Shrinking of its
representation needs a separate proof for the graph construction. -/
theorem NeededAfter.shrinks {observe : Outcome → Outcome}
    (ext : Extends c t) (needed : NeededAfter observe t A π k) :
    NeededAfter observe c A π k := by
  obtain ⟨r, es, tr, rest⟩ := needed
  exact ⟨r, es, ext.trans tr, rest⟩

/-- The current source graph is empty exactly when the inspection
already returns a Boolean, regardless of the operand's type. -/
theorem inspection_decided {es : List Entry} {e : Entry}
    (setup : Setup c A) (law : TotalLaw c es) (entry : e ∈ es) :
    (∀ k, ¬ SourceDemand c A e.place k) ↔ ∃ b, e.outcome.inspectVeto = .val (.bool b) := by
  rw [sources_complete c A es setup law e entry, e.outcome.hasPresent_iff_not_allFinal,
    not_not, ← e.outcome.vetoStatus_decided]
  exact exists_congr fun _ => Outcome.inspectVeto_bool.symm

/-- Agreement on every source dependency preserves the decision and,
when unresolved, the entire ordered violation. -/
theorem inspection_irrelevance {es xs : List Entry} {e x : Entry}
    (setup : Setup c A) (other : Setup t A) (law : TotalLaw c es) (run : TotalLaw t xs)
    (prog : t.prog = c.prog) (prec : t.δ = c.δ) (ann : t.ann = c.ann)
    (entry : e ∈ es) (later : x ∈ xs) (same : e.place = x.place)
    (agree : ∀ k, SourceDemand c A e.place k ∨ Known c A e.place k → t.req k = c.req k) :
    x.outcome.inspectVeto = e.outcome.inspectVeto :=
  congrArg Outcome.inspectVeto (explanation_irrelevance c t A es xs setup other law run
    prog prec ann e entry x later same agree)

/-- Exclude an input from the mandatory set whenever there is a successful
operand or an established violation without it. -/
theorem inspection_required :
    RequiredInput (SuccessfulAfter Outcome.inspectVeto c A π) k ↔
      SemanticMust c A π k ∧
        ∀ w, Setup w A → w.prog = c.prog → w.δ = c.δ → w.ann = c.ann →
          ∀ es, TotalLaw w es → ∀ e ∈ es, e.place = π → e.outcome.NoValue →
            e.outcome.AllFinal → w.req k ≠ none := by
  constructor
  · intro required
    constructor
    · rintro w ⟨setup, prog, precision, ann, es, law, e, he, place, v, value⟩
      change e.outcome = .val v at value
      exact required w ⟨setup, prog, precision, ann, es, law, e, he, place,
        .bool false, Outcome.inspectVeto_bool.mpr (Outcome.vetoStatus_false.mpr ⟨v, value⟩)⟩
    · intro w setup prog precision ann es law e he place no final
      exact required w ⟨setup, prog, precision, ann, es, law, e, he, place,
        .bool true, Outcome.inspectVeto_bool.mpr (Outcome.vetoStatus_true.mpr ⟨no, final⟩)⟩
  · rintro ⟨success, failure⟩ w ⟨setup, prog, precision, ann, es, law, e, he, place, value⟩
    by_cases h : ∃ v, e.outcome = .val v
    · exact success w ⟨setup, prog, precision, ann, es, law, e, he, place, h⟩
    · exact failure w setup prog precision ann es law e he place (fun v eq => h ⟨v, eq⟩)
        (e.outcome.inspectVeto_value.mp value)

/-- Use the broader source graph to cover a comparison, including keys
that affect a final failure's explanation but cannot produce a value. -/
theorem inspection_covered (setup : Setup c A)
    (needed : NeededAfter Outcome.inspectVeto c A π k) : SourceDemand c A π k := by
  obtain ⟨r, es, ext, valid, law, _, ⟨e, he, rfl, s, hs, present, key⟩, _⟩ := needed
  obtain ⟨j, hj, covered⟩ := source_coverage c r A es setup valid law ext e he s
    ((Outcome.inspectVeto_present present).mp hs) present
  exact Option.some.inj (hj.symm.trans key) ▸ covered

/-- If a key has to be present for inspection to settle, an extension
that settles it witnesses relevance, even if the operand can never succeed. -/
theorem inspection_needed_of_blocked {es : List Entry} {e : Entry} {s : Source}
    (setup : Setup c A) (law : TotalLaw c es) (entry : e ∈ es) (absent : c.req k = none)
    (source : s ∈ e.outcome.sources) (present : s.requirement = .present)
    (key : s.keyOf = some k) (blocked : NoCompletion c A e.place)
    (ext : Extends c t) (settled : SuccessfulAfter Outcome.inspectVeto c A e.place t)
    (must : ∀ u, Extends c u → Extends u t →
      SuccessfulAfter Outcome.inspectVeto c A e.place u → u.req k ≠ none) :
    ¬ SemanticNeeded c A e.place k ∧ NeededAfter Outcome.inspectVeto c A e.place k := by
  constructor
  · rintro ⟨r, _, cr, _, _, _, _, w, rw', success, _⟩
    have cw := cr.trans rw'
    exact blocked w cw ⟨success.1, cw.1, cw.2.1, cw.2.2.1, success.2.2.2.2⟩
  · exact ⟨c, es, QueryTheorems.extends_refl c, setup, law, absent,
      ⟨e, entry, rfl, s, (Outcome.inspectVeto_present present).mpr source, present, key⟩,
      t, ext, settled, must⟩

section Strict

variable {Φ : Frame} {op : Op} {args : List Expr} {l : Nat}
  {D : Definition} {m : MemberDecl} {es : List Entry} {e : Entry}

/-- A strict primitive reading an unbound member without a default
retains that member's missing source, regardless of the other operands. -/
theorem inspection_strict_source
    (definition : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (free : Φ.instance.argument l = none) (part : Expr.name l ∈ args)
    (law : TotalLaw c es) (entry : e ∈ es) (place : e.place = ⟨Φ, .prim op args⟩)
    (absent : c.req (Φ.keyOf l) = none) :
    (⟨c.subject (Φ.instance.frame l), .present⟩ : Source) ∈ e.outcome.sources := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp entry
  have step := law.1.2 i e hi
  rw [place] at step
  generalize e.reads = reads at step
  cases step with
  | prim gets applied =>
    obtain ⟨o, operand, read⟩ := gets.mem_some
      (List.mem_map.mpr ⟨Expr.name l, part, rfl⟩)
    obtain ⟨j, a, _, atName, loc, value⟩ := Memo.ofEntries_take read
    have nameStep := law.1.2 j a atName
    rw [loc, value] at nameStep
    generalize a.reads = nameReads at nameStep
    cases nameStep with
    | «name» d hm looked =>
      rw [definition] at d
      cases d
      rw [member] at hm
      cases hm
      rw [input] at looked
      obtain ⟨n, x, _, atInput, pos, out⟩ := Memo.ofEntries_take looked
      have givenStep := law.1.2 n x atInput
      rw [pos, out] at givenStep
      have missing : Step c (Memo.ofEntries (es.take n)) ⟨Φ.instance.frame l, .given l none⟩
          [] (c.raise (Φ.instance.frame l) .present) := .givenPresent free absent
      have eq := (givenStep.det (fun _ _ _ a b => Option.some.inj (a.symm.trans b)) missing).2
      exact strict_final ⟨o, operand, by rw [eq]; exact List.mem_cons_self⟩ applied

/-- For instance, an input quantity remains mandatory to inspect a product
even if its price is a stated violation on every request. -/
theorem inspection_strict_required
    (definition : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (free : Φ.instance.argument l = none) (part : Expr.name l ∈ args) :
    RequiredInput (SuccessfulAfter Outcome.inspectVeto c A ⟨Φ, .prim op args⟩) (Φ.keyOf l) := by
  rintro w ⟨_, prog, _, _, entries, total, x, hx, place, value⟩ absent
  have source := inspection_strict_source (prog ▸ definition : w.prog.definitions[Φ.instance.definition]? = some D)
    member input free part total hx place absent
  exact (x.outcome.hasPresent_iff_not_allFinal.mp ⟨_, source, rfl⟩)
    (x.outcome.inspectVeto_value.mp value)

/-- The distinction between a strict computation and checking its veto
is observable in the semantic query. No assumption about either analysis
or about which keys are mandatory is needed. -/
theorem inspection_strict_distinction
    (definition : c.prog.definitions[Φ.instance.definition]? = some D)
    (member : D.member l = some m) (input : m.expr = .given l none)
    (free : Φ.instance.argument l = none) (part : Expr.name l ∈ args)
    (setup : Setup c A) (law : TotalLaw c es) (entry : e ∈ es)
    (place : e.place = ⟨Φ, .prim op args⟩) (absent : c.req (Φ.keyOf l) = none)
    {p : Expr} (other : p ∈ args) (stop : NoCompletion c A ⟨Φ,p⟩)
    (ext : Extends c t) (settled : SuccessfulAfter Outcome.inspectVeto c A e.place t) :
    ¬ SemanticNeeded c A e.place (Φ.keyOf l) ∧
      NeededAfter Outcome.inspectVeto c A e.place (Φ.keyOf l) := by
  have source := inspection_strict_source definition member input free part law entry place absent
  apply inspection_needed_of_blocked setup law entry absent source rfl _ _ ext settled
  · rw [place]
    exact fun u _ _ => inspection_strict_required definition member input free part u
  · have legal := (setup.definitionOk definition).2.1 m (member_mem_label member).1
    have about := legal.2.2.2.2.2.2.2.2.1 (by rw [input]; trivial)
    have correct : c.about (Φ.instance.frame l) = some l := by
      unfold Ctx.about
      rw [show (Φ.instance.frame l).instance = Φ.instance from rfl, definition]
      change (D.member l).map (·.about) = some l
      rw [member, Option.map_some, about, (member_mem_label member).2]
    simp [Source.keyOf, Ctx.subject, correct, Frame.keyOf]
    rfl
  · rw [place]
    exact NoCompletion.operand other stop

end Strict

end Lemma.Ir
