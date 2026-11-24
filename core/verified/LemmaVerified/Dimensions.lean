import LemmaVerified.Answers
import LemmaVerified.Scales

/-! Dimension soundness (`CORE.md` 12, theorem 6). -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open answers programs planning Rules

/-! ## The statements -/

/-- The value is a measure of the family, or a range with an end that is one. -/
inductive HasFamily : Val → Usize → Prop
  | measure {q F owner} : HasFamily (.measure q F owner) F
  | lower {a b F} : HasFamily a F → HasFamily (.range a b) F
  | upper {a b F} : HasFamily b F → HasFamily (.range a b) F

/-- The terms that take measures of one family (6.3). -/
def TakesOneFamily : Term → Prop
  | .Primitive op _ => op ∈ [Operator.Add, .Subtract, .Less, .AtMost, .Greater, .AtLeast, .Is,
      .Round, .Floor, .Ceiling, .Range, .Member]
  | .Sized op _ _ => op ∈ [Operator.Add, .Subtract, .Round, .Floor, .Ceiling]
  | .Magnitude _ => True
  | .Each each => match each.operator with
    | .Sort _ => True
    | .Sum _ => True
    | _ => False
  | _ => False

/-- The measure values that the rule of an entry reads are of the family. -/
def ReadsFamily (answer : Answer) (e : Entry) (F : Usize) : Prop :=
  ∀ r ∈ e.reads.val, ∀ x v, answer.entries.val[r.entry.val]? = some x →
    out x.analysis.outcome = .value v → ∀ G, HasFamily v G → G = F

/-- The value is the other, or a ready element of it. -/
def IsOrHolds (v w : Val) : Prop := w = v ∨ ∃ es, v = .list es ∧ Thunk.ready w ∈ es

/-! ## The family of a value is that of its type -/

theorem endVal_family {p : Program} {frames : List Frame} {i : Nat} {e : End} {T : EndType}
    (h : ItemIs p frames i (endItem e) (endBase T)) {G : Usize} (hG : HasFamily (endVal e) G) :
    ∃ m, T = .Measure m ∧ G = m.family := by
  cases e with
  | Measure v =>
    cases T with
    | Measure m =>
      cases h with
      | measure h1 =>
        cases hG
        exact ⟨m, rfl, h1⟩
    | _ => cases h
  | _ => cases hG

theorem ItemIs.hasFamily {p : Program} {frames : List Frame} {i : Nat} {x : Item} {T : Base}
    (h : ItemIs p frames i x T) {G : Usize} (hG : HasFamily (item x) G) :
    ∃ m, (T = .Measure m ∨ T = .Range (.Measure m)) ∧ G = m.family := by
  cases h with
  | measure h1 =>
    cases hG
    exact ⟨_, .inl rfl, h1⟩
  | range h1 h2 =>
    cases hG with
    | lower hG =>
      obtain ⟨m, rfl, hm⟩ := endVal_family h1 hG
      exact ⟨m, .inr rfl, hm⟩
    | upper hG =>
      obtain ⟨m, rfl, hm⟩ := endVal_family h2 hG
      exact ⟨m, .inr rfl, hm⟩
  | _ => cases hG

section

variable {p : Program} {limits : Limits} {request : Request} {answer : Answer}

theorem EvalAnswer.premises_hold (h : EvalAnswer p limits request answer) :
    ∀ site, failing p site = none := by
  obtain ⟨plan, owners, t, outlets, rfl, -, hs, -, -⟩ := h.table
  exact hs.premises

/-- The family of a value is that of the type of its term. -/
theorem EvalAnswer.family_of (h : EvalAnswer p limits request answer) {x : Entry}
    (hx : x ∈ answer.entries.val) {v : Val} (hv : out x.analysis.outcome = .value v) {G : Usize}
    (hG : HasFamily v G) {node : Node} (hn : p.terms.val[x.place.term.val]? = some node) :
    node.ty.list = none ∧
      ∃ m, (node.ty.base = .Measure m ∨ node.ty.base = .Range (.Measure m)) ∧ G = m.family := by
  have ht := h.typed hx node hn
  cases ho : x.analysis.outcome with
  | Veto r => rw [ho] at hv; simp [out] at hv
  | Value w =>
    rw [ho] at hv
    simp only [out, Out.value.injEq] at hv
    subst hv
    cases ht w ho with
    | item hl hi => exact ⟨hl, hi.hasFamily hG⟩
    | list => cases hG

/-! ## Two operands -/

theorem EvalAnswer.kind_family (h : EvalAnswer p limits request answer) {x : Entry}
    (hx : x ∈ answer.entries.val) {v : Val} (hv : out x.analysis.outcome = .value v) {G : Usize}
    (hG : HasFamily v G) {k : Rules.Kind} (hk : HasKind p x.place.term k) : False := by
  obtain ⟨node, hn, hk⟩ := hk
  obtain ⟨hl, m, hm, -⟩ := h.family_of hx hv hG hn
  rw [kindOfType, ite_eq_left hl] at hk
  rcases hm with hm | hm <;> rw [hm] at hk <;> simp [baseKind] at hk

theorem EvalAnswer.measure_family (h : EvalAnswer p limits request answer) {x : Entry}
    (hx : x ∈ answer.entries.val) {v : Val} (hv : out x.analysis.outcome = .value v) {G : Usize}
    (hG : HasFamily v G) {P : MeasureType → Prop} (hm : HasMeasure p x.place.term P) :
    ∃ m, P m ∧ G = m.family := by
  obtain ⟨node, m, hn, ⟨-, hb⟩, hP⟩ := hm
  obtain ⟨-, m', hm', hG⟩ := h.family_of hx hv hG hn
  rw [hb] at hm'
  simp only [Base.Measure.injEq, reduceCtorEq, or_false] at hm'
  subst hm'
  exact ⟨m, hP, hG⟩

theorem EvalAnswer.range_of (h : EvalAnswer p limits request answer) {x : Entry}
    (hx : x ∈ answer.entries.val) {v : Val} (hv : out x.analysis.outcome = .value v) {G : Usize}
    (hG : HasFamily v G) {P : EndType → Prop} (hr : HasRange p x.place.term P) :
    ∃ m, P (.Measure m) ∧ G = m.family := by
  obtain ⟨node, y, hn, ⟨-, hb⟩, hP⟩ := hr
  obtain ⟨-, m', hm', hG⟩ := h.family_of hx hv hG hn
  rw [hb] at hm'
  simp only [Base.Range.injEq, reduceCtorEq, false_or] at hm'
  subst hm'
  exact ⟨m', hP, hG⟩

/-! ## What the rules read -/

theorem primitive_reads {α : Analyses} {ps : List Place} {x : Place × Bool}
    (hx : x ∈ primitiveReads α ps) : x.1 ∈ ps := (List.of_mem_zip hx).1

/-- The operands of a primitive that takes measures of one family. -/
theorem primitive_family {op : Operator} {es : List Usize} {T : Ty}
    (ht : PrimitiveTyped p op es T) (ho : op ∈ [Operator.Add, .Subtract, .Less, .AtMost, .Greater,
      .AtLeast, .Is, .Round, .Floor, .Ceiling, .Range, .Member])
    (h : EvalAnswer p limits request answer) : ∃ F, ∀ x ∈ answer.entries.val, x.place.term ∈ es →
      ∀ v, out x.analysis.outcome = .value v → ∀ G, HasFamily v G → G = F := by
  have plain : (∃ ks k, List.Forall₂ (HasKind p) es ks ∧ Row op ks k ∧ kindOfType T = some k) ∨
      MeasuresTyped p op es T → ¬ Scaling op →
      ∃ F, ∀ x ∈ answer.entries.val, x.place.term ∈ es →
      ∀ v, out x.analysis.outcome = .value v → ∀ G, HasFamily v G → G = F := by
    rintro (⟨ks, k, hks, -⟩ | ⟨-, -, a, b, rfl, node, m, hn, hm, node', n, hn', hm', hmeet⟩ |
      ⟨hs, -, hk⟩) hc
    · refine ⟨0#usize, fun x hx hxe v hv G hG => ?_⟩
      obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxe
      have hl := hks.length_eq
      have := List.Forall₂.get hks (i := i) hi (by omega)
      simp only [List.get_eq_getElem, hxi] at this
      exact (h.kind_family hx hv hG this).elim
    · refine ⟨m.family, fun x hx hxe v hv G hG => ?_⟩
      rcases List.mem_cons.mp hxe with hxe | hxe
      · obtain ⟨m', rfl, hG⟩ := h.measure_family hx hv hG (P := fun a => a = m)
          ⟨node, m, hxe ▸ hn, hm, rfl⟩
        exact hG
      · obtain ⟨m', rfl, hG⟩ := h.measure_family hx hv hG (P := fun a => a = n)
          ⟨node', n, (List.mem_singleton.mp hxe) ▸ hn', hm', rfl⟩
        exact hG.trans hmeet.1.symm
    · exact absurd hs hc
  have hns : ¬ Scaling op := by
    intro hs
    simp only [Scaling, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 10 exact plain ht hns
  case _ =>
    obtain ⟨a, b, x, rfl, -, ha, hb⟩ := ht
    have key : ∀ e, HasType p e ⟨none, endBase x⟩ → ∀ y ∈ answer.entries.val, y.place.term = e →
        ∀ v, out y.analysis.outcome = .value v → ∀ G, HasFamily v G →
        ∃ m, x = .Measure m ∧ G = m.family := by
      rintro e ⟨node, hn, -, hbase⟩ y hy rfl v hv G hG
      obtain ⟨-, m, hm, rfl⟩ := h.family_of hy hv hG hn
      rcases hm with hm | hm <;> rw [hm] at hbase <;> cases x <;> cases hbase
      rename_i m' hf
      exact ⟨m', rfl, hf.1.1⟩
    cases x with
    | Measure m =>
      refine ⟨m.family, fun y hy hye v hv G hG => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hye
      rcases hye with hye | hye
      · obtain ⟨m', hm', rfl⟩ := key a ha y hy hye v hv G hG
        cases hm'; rfl
      · obtain ⟨m', hm', rfl⟩ := key b hb y hy hye v hv G hG
        cases hm'; rfl
    | _ =>
      refine ⟨0#usize, fun y hy hye v hv G hG => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hye
      rcases hye with hye | hye
      · obtain ⟨m', hm', -⟩ := key a ha y hy hye v hv G hG
        cases hm'
      · obtain ⟨m', hm', -⟩ := key b hb y hy hye v hv G hG
        cases hm'
  case _ =>
    obtain ⟨-, a, b, rfl, ⟨k, x, ha, -, hb⟩ | ⟨node, m, hn, hm, hr⟩⟩ := ht
    · refine ⟨0#usize, fun y hy hye v hv G hG => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hye
      rcases hye with rfl | rfl
      · exact (h.kind_family hy hv hG ha).elim
      · obtain ⟨m', ⟨rfl, hk⟩, -⟩ := h.range_of hy hv hG hb
        simp [endBase, baseKind] at hk
    · refine ⟨m.family, fun y hy hye v hv G hG => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hye
      rcases hye with rfl | rfl
      · obtain ⟨m', rfl, hG⟩ := h.measure_family hy hv hG (P := fun a => a = m)
          ⟨node, m, hn, hm, rfl⟩
        exact hG
      · obtain ⟨m', ⟨n, hn', hmeet⟩, hG⟩ := h.range_of hy hv hG hr
        cases hn'
        exact hG.trans hmeet.1.symm

/-- The operands of a primitive whose result is a measure, when it takes measures of one family. -/
theorem sized_family {op : Operator} {es : List Usize} {sizing : Sizing} {T : Ty}
    (ht : SizedTyped p op es sizing T)
    (ho : op ∈ [Operator.Add, .Subtract, .Round, .Floor, .Ceiling])
    (h : EvalAnswer p limits request answer) : ∃ F, ∀ x ∈ answer.entries.val, x.place.term ∈ es →
      ∀ v, out x.analysis.outcome = .value v → ∀ G, HasFamily v G → G = F := by
  obtain ⟨m, -, ht⟩ := ht
  have hns : ¬ Scaling op := by
    intro hs
    simp only [Scaling, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp at ho
  suffices hall : ∀ e ∈ es, HasMeasure p e fun a => a.family = m.family by
    refine ⟨m.family, fun x hx hxe v hv G hG => ?_⟩
    obtain ⟨a, ha, hG⟩ := h.measure_family hx hv hG (hall _ hxe)
    exact hG.trans ha
  cases sizing with
  | Keep j =>
    obtain ⟨-, -, ⟨-, -, hall⟩ | ⟨a, b, -, ⟨-, hs, -⟩ | ⟨-, rfl, -⟩⟩⟩ := ht
    · intro e he
      obtain ⟨node, a, hn, ha, hu, -⟩ := hall e he
      exact ⟨node, a, hn, ha, hu.1⟩
    · refine absurd ?_ hns
      simp only [Scaling, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
      rcases hs with hs | hs <;> simp [hs]
    · simp at ho
  | Fresh family owner =>
    obtain ⟨-, ht⟩ := ht
    have hf : FreshTyped p op es owner m := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact ht
    rcases hf with ⟨-, -, -, hall⟩ | ⟨hs, -⟩
    · intro e he
      obtain ⟨node, a, hn, ha, hu⟩ := hall e he
      exact ⟨node, a, hn, ha, hu.1⟩
    · exact absurd hs hns

/-- What the rule of a primitive whose result is a measure reads: an owner, and the operands. -/
theorem sized_reads {α : Analyses} {place : Place} {op : Operator} {es : List Usize}
    {sizing : Sizing} {a : Reading} {reads : List (Place × Bool)}
    (h : SizedRule α place op es sizing a reads) {x : Place × Bool} (hx : x ∈ reads) :
    x.1.term ∈ es ∨ ∃ family e, sizing = .Fresh family (some e) ∧ x.1 = ⟨place.frame, e⟩ := by
  have rest : ∀ x ∈ primitiveReads α (es.map (⟨place.frame, ·⟩)), x.1.term ∈ es := by
    intro x hx
    obtain ⟨e, he, hp⟩ := List.mem_map.mp (primitive_reads hx)
    rw [← hp]
    exact he
  unfold SizedRule at h
  split at h
  · rename_i family e
    simp only at h
    split at h
    · obtain ⟨-, rfl⟩ := h
      exact .inr ⟨family, e, rfl, by rw [List.mem_singleton.mp hx]⟩
    · simp only [headed, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr ⟨family, e, rfl, rfl⟩
      · exact .inl (rest x hx)
  · simp only [Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .inl (rest x hx)

/-- A term that is an instance has no family. -/
theorem EvalAnswer.owner_family (h : EvalAnswer p limits request answer) {x : Entry}
    (hx : x ∈ answer.entries.val) {v : Val} (hv : out x.analysis.outcome = .value v) {G : Usize}
    (hG : HasFamily v G) {path : Path} (ho : OwnerSpells p x.place.term path) : False := by
  obtain ⟨⟨node, hn, -, hb⟩, -⟩ := ho
  obtain ⟨-, m, hm, -⟩ := h.family_of hx hv hG hn
  rcases hm with hm | hm <;> rw [hm] at hb <;> cases hb

/-- What the rule of a list operator reads: the list, the bodies, and an owner. -/
theorem each_reads {frames : List Frame} {α : Analyses} {place : Place} {each : Each}
    {a : Reading} {reads : List (Place × Bool)} (h : EachRule frames α place each a reads)
    (ho : (∃ d, each.operator = .Sort d) ∨ ∃ total, each.operator = .Sum total)
    {x : Place × Bool} (hx : x ∈ reads) : x.1 = ⟨place.frame, each.list⟩ ∨ x.1.term = each.body ∨
      ∃ family e, each.operator = .Sum (.Owned family e) ∧ x.1 = ⟨place.frame, e⟩ := by
  have body : ∀ ks : List Usize, ∀ x ∈ primitiveReads α (ks.map (⟨·, each.body⟩)),
      x.1.term = each.body := by
    intro ks x hx
    obtain ⟨k, -, hp⟩ := List.mem_map.mp (primitive_reads hx)
    rw [← hp]
  unfold EachRule at h
  simp only at h
  split at h
  · obtain ⟨ks, -, -, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl rfl
    · refine .inr ?_
      rcases ho with ⟨d, ho⟩ | ⟨total, ho⟩ <;> rw [ho] at hx
      · exact .inl (body ks x hx)
      · simp only [eachOf, sumRule] at hx
        split at hx
        · rename_i family e
          split at hx
          · exact .inr ⟨family, e, ho, by rw [List.mem_singleton.mp hx]⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact .inr ⟨family, e, ho, rfl⟩
            · exact .inl (body ks x hx)
        · exact .inl (body ks x hx)
  · obtain ⟨-, rfl⟩ := h
    exact .inl (by rw [List.mem_singleton.mp hx])

/-- The term of the scale of a unit is a number. -/
theorem scale_number (hp : ∀ site, failing p site = none) {d family owner : Usize}
    {units : List Usize} {pl : Place} (h : pl ∈ scalePlaces p d family units owner) :
    HasKind p pl.term .Number := by
  unfold scalePlaces at h
  obtain ⟨u, -, hu⟩ := List.mem_filterMap.mp h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
  obtain ⟨unit, hunit, hu⟩ := hu
  split at hu
  · rename_i ds hds
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hu
    unfold unitOf at hunit
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hunit
    obtain ⟨f, hf, hunit⟩ := hunit
    obtain ⟨-, -, hty⟩ := premises_family hp hf
    have := hty unit (List.mem_of_getElem? hunit)
    rw [hds] at this
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ht
    exact this x (List.mem_of_find?_eq_some hx)
  · simp at hu

/-- What the rule of a magnitude reads: the measure, and scales. -/
theorem magnitude_reads (hp : ∀ site, failing p site = none) {frames : List Frame} {α : Analyses}
    {place : Place} {m : Magnitude} {a : Reading} {reads : List (Place × Bool)}
    (h : MagnitudeRule p frames α place m a reads) {x : Place × Bool} (hx : x ∈ reads) :
    x.1 = ⟨place.frame, m.measure⟩ ∨ HasKind p x.1.term .Number := by
  unfold MagnitudeRule at h
  simp only at h
  split at h
  · obtain ⟨d, -, h⟩ := h
    simp only [headed, scaled, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl rfl
    · exact .inr (scale_number hp (primitive_reads hx))
  · simp only [headed, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .inl (by rw [List.mem_singleton.mp hx])
  · obtain ⟨-, rfl⟩ := h
    exact .inl (by rw [List.mem_singleton.mp hx])

/-! ## The theorem -/

/-- 12, theorem 6: the measure values that the rule of an entry reads are of one family, for the
terms that take measures of one family; that of a magnitude is the family of its unit. -/
theorem EvalAnswer.one_family (h : EvalAnswer p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {node : Node} (hn : p.terms.val[e.place.term.val]? = some node)
    (ht : TakesOneFamily node.term) : ∃ F, ReadsFamily answer e F ∧
      ∀ m, node.term = .Magnitude m → F = m.family := by
  have hp := h.premises_hold
  obtain ⟨-, -, -, hty⟩ := premises_term hp hn
  obtain ⟨node', f, hn', -, -, reads, hreads, hrule⟩ := h.isAnswer.ruled e he
  obtain rfl := Option.some.inj (hn'.symm.trans hn)
  have hread : ∀ r ∈ e.reads.val, ∀ x, answer.entries.val[r.entry.val]? = some x →
      ∃ y ∈ reads, y.1 = x.place := by
    intro r hr x hx
    have hm : (some x.place, r.demanded) ∈ readPlaces answer.entries.val e.reads.val :=
      List.mem_map.mpr ⟨r, hr, by rw [hx]; rfl⟩
    rw [hreads] at hm
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact ⟨y, hy, Option.some.inj (Prod.mk.inj hyx).1⟩
  suffices hsuff : ∃ F, (∀ x ∈ answer.entries.val, (∃ y ∈ reads, y.1 = x.place) → ∀ v,
      out x.analysis.outcome = .value v → ∀ G, HasFamily v G → G = F) ∧
      ∀ m, node'.term = .Magnitude m → F = m.family by
    obtain ⟨F, hF, hm⟩ := hsuff
    exact ⟨F, fun r hr x v hx hv G hG =>
      hF x (List.mem_of_getElem? hx) (hread r hr x hx) v hv G hG, hm⟩
  cases hterm : node'.term with
  | Primitive op es =>
    rw [hterm] at ht hrule
    simp only [Typed, hterm] at hty
    obtain ⟨F, hF⟩ := primitive_family hty ht h
    refine ⟨F, ?_, by simp⟩
    rintro x hx ⟨y, hy, hyx⟩
    obtain ⟨-, rfl⟩ := hrule
    obtain ⟨t, ht, htp⟩ := List.mem_map.mp (primitive_reads hy)
    refine hF x hx ?_
    rw [← hyx, ← htp]
    exact ht
  | Sized op es sizing =>
    rw [hterm] at ht hrule
    simp only [Typed, hterm] at hty
    obtain ⟨F, hF⟩ := sized_family hty ht h
    refine ⟨F, ?_, by simp⟩
    rintro x hx ⟨y, hy, hyx⟩ v hv G hG
    rcases sized_reads hrule hy with hmem | ⟨family, o, rfl, ho⟩
    · rw [hyx] at hmem
      exact hF x hx hmem v hv G hG
    · exfalso
      obtain ⟨m, -, -, hmade⟩ := hty
      have horigin : OriginOf p (some o) m.owned := by
        have fresh : FreshTyped p op es.val (some o) m → OriginOf p (some o) m.owned := by
          rintro (⟨-, ho, -⟩ | ⟨-, -, ho⟩)
          · cases ho
          · exact ho
        cases op
        case SpanDuration => exact hmade.2.2
        case SpanCalendar => exact hmade.2.2
        all_goals exact fresh hmade
      obtain ⟨path, -, hs⟩ := horigin
      refine h.owner_family hx hv hG (path := path) ?_
      rw [← hyx, ho]
      exact hs
  | Magnitude m =>
    rw [hterm] at hrule
    simp only [Typed, hterm] at hty
    refine ⟨m.family, ?_, by simp⟩
    rintro x hx ⟨y, hy, hyx⟩ v hv G hG
    rcases magnitude_reads hp hrule hy with hy | hk
    · obtain ⟨a, ha, hG⟩ := h.measure_family hx hv hG
        (P := fun a => a.family = m.family ∧ UnitOfType p a m.unit) (by
          rw [← hyx, hy]
          exact hty.2)
      exact hG.trans ha.1
    · exact (h.kind_family hx hv hG (hyx ▸ hk)).elim
  | Each each =>
    rw [hterm] at ht hrule
    simp only [Typed, hterm] at hty
    obtain ⟨list, hl, hll, -, -, hop⟩ := hty
    simp only [TakesOneFamily] at ht
    have hlist : ∀ x ∈ answer.entries.val, x.place.term = each.list → ∀ v,
        out x.analysis.outcome = .value v → ∀ G, HasFamily v G → False := by
      intro x hx hxl v hv G hG
      exact hll (h.family_of hx hv hG (hxl ▸ hl)).1
    cases hopt : each.operator with
    | «Sort» d =>
      rw [hopt] at hop
      rcases hop.2 with ⟨k, -, hk⟩ | ⟨bn, m, hbn, hbm, -⟩
      · refine ⟨0#usize, ?_, by simp⟩
        rintro x hx ⟨y, hy, hyx⟩ v hv G hG
        rcases each_reads hrule (.inl ⟨d, hopt⟩) hy with hy | hy | ⟨_, _, hc, -⟩
        · exact (hlist x hx (by rw [← hyx, hy]) v hv G hG).elim
        · exact (h.kind_family hx hv hG (by rw [← hyx, hy]; exact hk)).elim
        · rw [hopt] at hc; cases hc
      · refine ⟨m.family, ?_, by simp⟩
        rintro x hx ⟨y, hy, hyx⟩ v hv G hG
        rcases each_reads hrule (.inl ⟨d, hopt⟩) hy with hy | hy | ⟨_, _, hc, -⟩
        · exact (hlist x hx (by rw [← hyx, hy]) v hv G hG).elim
        · obtain ⟨a, rfl, hG⟩ := h.measure_family hx hv hG (P := fun a => a = m)
            ⟨bn, m, by rw [← hyx, hy]; exact hbn, hbm, rfl⟩
          exact hG
        · rw [hopt] at hc; cases hc
    | Sum total =>
      rw [hopt] at hop
      have hfam : ∃ F, ∀ x ∈ answer.entries.val, x.place.term = each.body → ∀ v,
          out x.analysis.outcome = .value v → ∀ G, HasFamily v G → G = F := by
        cases total with
        | Amount kind =>
          exact ⟨0#usize, fun x hx hxb v hv G hG =>
            (h.kind_family hx hv hG (hxb ▸ hop.2)).elim⟩
        | Loose family =>
          obtain ⟨m, -, -, ⟨-, hb⟩ | ⟨-, hb⟩⟩ := hop <;>
            refine ⟨m.family, fun x hx hxb v hv G hG => ?_⟩ <;>
            obtain ⟨a, ha, hG⟩ := h.measure_family hx hv hG (hxb ▸ hb)
          · exact hG.trans ha.1
          · exact hG.trans ha.1.1
        | Owned family o =>
          obtain ⟨m, -, -, -, hb⟩ := hop
          refine ⟨m.family, fun x hx hxb v hv G hG => ?_⟩
          obtain ⟨a, ha, hG⟩ := h.measure_family hx hv hG (hxb ▸ hb)
          exact hG.trans ha.1.1
      obtain ⟨F, hF⟩ := hfam
      refine ⟨F, ?_, by simp⟩
      rintro x hx ⟨y, hy, hyx⟩ v hv G hG
      rcases each_reads hrule (.inr ⟨total, hopt⟩) hy with hy | hy | ⟨family, o, hc, hy⟩
      · exact (hlist x hx (by rw [← hyx, hy]) v hv G hG).elim
      · exact hF x hx (by rw [← hyx, hy]) v hv G hG
      · rw [hopt] at hc
        cases hc
        obtain ⟨m, -, -, ⟨path, -, hs⟩, -⟩ := hop
        exact (h.owner_family hx hv hG (path := path) (by rw [← hyx, hy]; exact hs)).elim
    | _ => rw [hopt] at ht; exact ht.elim
  | _ => rw [hterm] at ht; exact ht.elim

/-- 12, theorem 6: both ends of a range of measures, that an entry is or holds, are of one
family. -/
theorem EvalAnswer.range_family (h : EvalAnswer p limits request answer) {e : Entry}
    (he : e ∈ answer.entries.val) {v a b : Val} (hv : out e.analysis.outcome = .value v)
    (hr : IsOrHolds v (.range a b)) {F G : Usize} (hF : HasFamily a F) (hG : HasFamily b G) :
    F = G := by
  obtain ⟨node, -, hn, -⟩ := h.isAnswer.ruled e he
  have ht := h.typed he node hn
  have same : ∀ {i : Nat} {x : Item} {T : Base}, ItemIs p answer.frames.val i x T →
      item x = .range a b → F = G := by
    intro i x T hx hxr
    obtain ⟨m, hm, rfl⟩ := hx.hasFamily (G := F) (by rw [hxr]; exact .lower hF)
    obtain ⟨m', hm', rfl⟩ := hx.hasFamily (G := G) (by rw [hxr]; exact .upper hG)
    rcases hm with rfl | rfl <;> rcases hm' with hm' | hm' <;> cases hm' <;> rfl
  cases ho : e.analysis.outcome with
  | Veto r => rw [ho] at hv; simp [out] at hv
  | Value w =>
    rw [ho] at hv
    simp only [out, Out.value.injEq] at hv
    subst hv
    cases ht w ho with
    | item hl hi =>
      rcases hr with hr | ⟨es, hes, -⟩
      · exact same hi hr.symm
      · rename_i x
        cases x <;> simp [val, item, measureVal] at hes
    | list hl hlen hes =>
      rcases hr with hr | ⟨ts, hts, hmem⟩
      · simp [val] at hr
      · simp only [val, Val.list.injEq] at hts
        subst hts
        obtain ⟨x, hx, hxr⟩ := List.mem_map.mp hmem
        have hxe := hes x hx
        cases hxe with
        | ready hi =>
          simp only [element, Thunk.ready.injEq] at hxr
          exact same hi hxr
        | place => simp [element] at hxr

end

end Lemma.Proofs
