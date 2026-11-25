import Proofs.Trees

/-! Whatever is whole has a meaning. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs

open ir.program Specification

namespace TreesWhole

/-! ## Operators -/

theorem operator (op : Operator) : ∃ o, writtenOperator o = op := by
  cases op
  · exact ⟨.add, rfl⟩
  · exact ⟨.subtract, rfl⟩
  · exact ⟨.multiply, rfl⟩
  · exact ⟨.divide, rfl⟩
  · exact ⟨.modulo, rfl⟩
  · exact ⟨.absolute, rfl⟩
  · exact ⟨.round, rfl⟩
  · exact ⟨.floor, rfl⟩
  · exact ⟨.ceiling, rfl⟩
  · exact ⟨.less, rfl⟩
  · exact ⟨.atMost, rfl⟩
  · exact ⟨.greater, rfl⟩
  · exact ⟨.atLeast, rfl⟩
  · exact ⟨.is, rfl⟩
  · exact ⟨.not, rfl⟩
  · exact ⟨.toNumber, rfl⟩
  · exact ⟨.toRatio, rfl⟩
  · exact ⟨.append, rfl⟩
  · exact ⟨.top, rfl⟩
  · exact ⟨.entry, rfl⟩
  · exact ⟨.lookup, rfl⟩
  · exact ⟨.sqrt, rfl⟩
  · exact ⟨.sin, rfl⟩
  · exact ⟨.cos, rfl⟩
  · exact ⟨.tan, rfl⟩
  · exact ⟨.asin, rfl⟩
  · exact ⟨.acos, rfl⟩
  · exact ⟨.atan, rfl⟩
  · exact ⟨.log, rfl⟩
  · exact ⟨.exp, rfl⟩
  · exact ⟨.power, rfl⟩
  · exact ⟨.textLength, rfl⟩
  · exact ⟨.toTime, rfl⟩
  · exact ⟨.range, rfl⟩
  · exact ⟨.lower, rfl⟩
  · exact ⟨.upper, rfl⟩
  · exact ⟨.member, rfl⟩
  · exact ⟨.shiftDuration, rfl⟩
  · exact ⟨.shiftCalendar, rfl⟩
  · exact ⟨.spanDuration, rfl⟩
  · exact ⟨.spanCalendar, rfl⟩
  · exact ⟨.calendarYear, rfl⟩
  · exact ⟨.calendarMonth, rfl⟩
  · exact ⟨.calendarWeek, rfl⟩

theorem amount (k : Amount) : ∃ o, writtenAmount o = k := by
  cases k
  · exact ⟨.number, rfl⟩
  · exact ⟨.ratio, rfl⟩

theorem veto (k : VetoKind) : ∃ o, writtenVeto o = k := by
  cases k
  · exact ⟨.user, rfl⟩
  · exact ⟨.computation, rfl⟩

theorem list (op : ir.tree.ListOperator) : ∃ o, TreeList op o := by
  cases op with
  | Map => exact ⟨_, .map⟩
  | Filter => exact ⟨_, .filter⟩
  | «Sort» d => exact ⟨_, .sort⟩
  | Find => exact ⟨_, .find⟩
  | Junction b => exact ⟨_, .junction⟩
  | Sum k => obtain ⟨o, rfl⟩ := amount k; exact ⟨_, .sum⟩
  | Product k => obtain ⟨o, rfl⟩ := amount k; exact ⟨_, .product⟩
  | Unique => exact ⟨_, .unique⟩
  | Index => exact ⟨_, .index⟩

/-! ## Lists -/

theorem all {α β : Type*} {R : α → β → Prop} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, R a b) →
    ∃ l', List.Forall₂ R l l'
  | [], _ => ⟨[], .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨l', hl⟩ := all (l := l) fun x hx => h x (by simp [hx])
    exact ⟨b :: l', .cons hb hl⟩

theorem indexed {α β : Type*} : ∀ {l : List α} {R : Nat → α → β → Prop},
    (∀ (i : Nat) a, l[i]? = some a → ∃ b, R i a b) →
    ∃ l' : List β, l.length = l'.length ∧
      ∀ (i : Nat) a b, l[i]? = some a → l'[i]? = some b → R i a b
  | [], _, _ => ⟨[], rfl, by simp⟩
  | a :: l, R, h => by
    obtain ⟨b, hb⟩ := h 0 a rfl
    obtain ⟨l', hn, hl⟩ := indexed (l := l) (R := fun i => R (i + 1))
      fun i x hx => h (i + 1) x (by simpa using hx)
    refine ⟨b :: l', by simp [hn], fun i x y hx hy => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx hy
      exact hb
    | succ i =>
      simp only [List.getElem?_cons_succ] at hx hy
      exact hl i x y hx hy

theorem pairs {α : Type*} : ∀ (n : Nat) (l : List α), l.length = 2 * n →
    ∃ bs : List (α × α), n = bs.length ∧ l = bs.flatMap fun b => [b.1, b.2]
  | 0, l, h => ⟨[], rfl, by simpa using h⟩
  | n + 1, [], h => by simp at h
  | n + 1, [a], h => by simp at h
  | n + 1, a :: b :: l, h => by
    obtain ⟨bs, hn, rfl⟩ := pairs n l (by simp at h; omega)
    exact ⟨(a, b) :: bs, by simp [hn], by simp⟩

/-- The arguments of an application, of the parts and of what the literal arguments are. -/
theorem arguments {P : Usize → Meaning.Term → Prop} :
    ∀ (xs : List ir.tree.Argument) (ps : List Meaning.Term),
      (∀ x ∈ xs, ∀ k, x.literal = some k → ∃ T, P k T) →
      ps.length = xs.countP (·.literal.isNone) →
      ∃ args : List (Nat × Bool × Meaning.Term),
        xs.map (fun x => (x.parameter.val, x.literal.isSome)) =
          args.map (fun a => (a.1, a.2.1)) ∧
        (args.filter fun a => !a.2.1).map (·.2.2) = ps ∧
        ∀ (i : Nat) (x : ir.tree.Argument) (a : Nat × Bool × Meaning.Term) (k : Usize),
          xs[i]? = some x → args[i]? = some a → x.literal = some k → P k a.2.2
  | [], ps, _, hn => ⟨[], rfl, by
      have : ps = [] := by simpa using hn
      simp [this], by simp⟩
  | x :: xs, ps, hp, hn => by
    have hr : ∀ y ∈ xs, ∀ k, y.literal = some k → ∃ T, P k T :=
      fun y hy => hp y (by simp [hy])
    have build : ∀ (T : Meaning.Term) (qs : List Meaning.Term),
        qs.length = xs.countP (·.literal.isNone) →
        (∀ k, x.literal = some k → P k T) →
        ((if x.literal.isSome then qs else T :: qs) = ps) →
        ∃ args : List (Nat × Bool × Meaning.Term),
          (x :: xs).map (fun x => (x.parameter.val, x.literal.isSome)) =
            args.map (fun a => (a.1, a.2.1)) ∧
          (args.filter fun a => !a.2.1).map (·.2.2) = ps ∧
          ∀ (i : Nat) (y : ir.tree.Argument) (a : Nat × Bool × Meaning.Term) (k : Usize),
            (x :: xs)[i]? = some y → args[i]? = some a → y.literal = some k → P k a.2.2 := by
      intro T qs hq hT hps
      obtain ⟨args, h1, h2, h3⟩ := arguments xs qs hr hq
      refine ⟨(x.parameter.val, x.literal.isSome, T) :: args, by simp [h1], ?_, ?_⟩
      · rw [← hps, ← h2]
        cases x.literal <;> simp
      · intro i y a k hy ha hk
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hy ha
          subst hy ha
          exact hT k hk
        | succ i =>
          simp only [List.getElem?_cons_succ] at hy ha
          exact h3 i y a k hy ha hk
    cases hx : x.literal with
    | some k =>
      obtain ⟨T, hT⟩ := hp x (by simp) k hx
      refine build T ps (by simpa [List.countP_cons, hx] using hn) (fun j hj => ?_) (by simp [hx])
      rw [hx, Option.some.injEq] at hj
      exact hj ▸ hT
    | none =>
      cases ps with
      | nil => simp [hx] at hn
      | cons T qs =>
        exact build T qs (by simpa [List.countP_cons, hx] using hn)
          (by simp [hx]) (by simp [hx])

/-! ## Terms -/

variable {S : TreeSite} {bodies : Nat}

/-- The first bodies of a site have meanings. -/
def Bodies (S : TreeSite) (bodies : Nat) : Prop :=
  ∀ b < bodies, ∃ body T, S.bodies[b]? = some body ∧ TreeTerms S body.terms.val [T]

/-- The literal arguments of the first definitions of a site have meanings. -/
def Literals (S : TreeSite) : Prop :=
  ∀ (f k : Nat) (d : ir.tree.Definition) (l : ir.tree.Literal), f < S.before →
    S.definitions[f]? = some d → d.literals.val[k]? = some l →
    ∃ T, TreeTerms (siteOf S.definitions f d) l.terms.val [T]

theorem one {α : Type*} {l : List α} (h : l.length = 1) : ∃ a, l = [a] :=
  List.length_eq_one_iff.1 h

theorem none' {α : Type*} {l : List α} (h : l.length = 0) : l = [] :=
  List.length_eq_zero_iff.1 h

theorem application (hb : Literals S) (a : ir.tree.Application) (parts : List Meaning.Term)
    (hr : Refers S.definitions S.before bodies (.Apply a))
    (hl : parts.length = partCount (.Apply a)) : ∃ T, Composes S (.Apply a) parts T := by
  obtain ⟨f, n, xs, gs⟩ := a
  have hr' : ∀ x ∈ xs.val, ∀ k, x.literal = some k →
      LiteralAt S.definitions S.before f.val k.val := hr
  have hl' : parts.length = xs.val.countP (·.literal.isNone) + gs.val.length := hl
  obtain ⟨args, h1, h2, h3⟩ := arguments (P := fun k T => ∀ (d : ir.tree.Definition)
      (l : ir.tree.Literal), S.definitions[f.val]? = some d → d.literals.val[k.val]? = some l →
      TreeTerms (siteOf S.definitions f.val d) l.terms.val [T]) xs.val
    (parts.take (xs.val.countP (·.literal.isNone))) (fun x hx k hk => by
      obtain ⟨hf, d, hd, hk⟩ := hr' x hx k hk
      obtain ⟨T, hT⟩ := hb f.val k.val d _ hf hd (List.getElem?_eq_getElem hk)
      refine ⟨T, fun d' l' hd' hl' => ?_⟩
      rw [hd, Option.some.injEq] at hd'
      subst hd'
      rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hl'
      subst hl'
      exact hT) (by simp; omega)
  let rest := parts.drop (xs.val.countP (·.literal.isNone))
  have hn : (gs.val.map (·.val)).length = rest.length := by simp [rest]; omega
  have hp : parts = (args.filter fun a => !a.2.1).map (·.2.2) ++
      ((gs.val.map (·.val)).zip rest).map (·.2) := by
    rw [h2, show ((gs.val.map (·.val)).zip rest).map (·.2) = rest from
      List.map_snd_zip (Nat.le_of_eq hn.symm)]
    exact (List.take_append_drop _ _).symm
  rw [hp]
  exact ⟨_, .apply h1 (List.map_fst_zip (Nat.le_of_eq hn)).symm hr'
    fun i x a k d l hx ha hk hd hl => h3 i x a k hx ha hk d l hd hl⟩

theorem composed (hb : Bodies S bodies) (hs : Literals S) (form : ir.tree.Form)
    (parts : List Meaning.Term) (hr : Refers S.definitions S.before bodies form)
    (hl : parts.length = partCount form) : ∃ T, Composes S form parts T := by
  cases form with
  | Boolean b => obtain rfl := none' hl; exact ⟨_, .boolean⟩
  | Number r => obtain rfl := none' hl; exact ⟨_, .number⟩
  | Ratio r => obtain rfl := none' hl; exact ⟨_, .ratio⟩
  | Read l =>
    obtain rfl := none' hl
    by_cases h : l.val < S.count
    · exact ⟨_, .parameter h⟩
    · exact ⟨_, .result (r := l.val - S.count) (by omega)⟩
  | Binder k => obtain rfl := none' hl; exact ⟨_, .binder⟩
  | Primitive op n => obtain ⟨o, rfl⟩ := operator op; exact ⟨_, .primitive hl.symm⟩
  | Junction b n => exact ⟨_, .junction hl.symm⟩
  | Choose n =>
    cases parts with
    | nil => simp [partCount] at hl
    | cons d ps =>
      obtain ⟨bs, hn, rfl⟩ := pairs n.val ps (by simp [partCount] at hl; omega)
      exact ⟨_, .choose hn⟩
  | Veto k m => obtain rfl := none' hl; obtain ⟨o, rfl⟩ := veto k; exact ⟨_, .veto⟩
  | Probe => obtain ⟨e, rfl⟩ := one hl; exact ⟨_, .isVeto⟩
  | Own => obtain rfl := none' hl; exact ⟨_, .self⟩
  | Implicit g => obtain rfl := none' hl; exact ⟨_, .implicit⟩
  | Project label ds => obtain ⟨e, rfl⟩ := one hl; exact ⟨_, .project⟩
  | List n => exact ⟨_, .list hl.symm⟩
  | End last => obtain ⟨e, rfl⟩ := one hl; exact ⟨_, .end'⟩
  | Each op b =>
    obtain ⟨e, rfl⟩ := one hl
    obtain ⟨o, ho⟩ := list op
    obtain ⟨body, T, hbody, hT⟩ := hb b.val hr
    exact ⟨_, .each hbody ho hT⟩
  | Quantity q =>
    cases ho : q.owned with
    | false => obtain rfl := none' (by simpa [partCount, ho] using hl); exact ⟨_, .quantity ho⟩
    | true => obtain ⟨e, rfl⟩ := one (by simpa [partCount, ho] using hl); exact ⟨_, .owned ho⟩
  | Magnitude F u => obtain ⟨e, rfl⟩ := one hl; exact ⟨_, .magnitude⟩
  | Keep op n j => obtain ⟨o, rfl⟩ := operator op; exact ⟨_, .keep hl.symm⟩
  | Fresh f =>
    obtain ⟨o, hop⟩ := operator f.operator
    cases ho : f.owned with
    | false => exact ⟨_, .fresh hop.symm (by simp [partCount, ho] at hl; exact hl.symm) ho⟩
    | true =>
      cases parts with
      | nil => simp [partCount, ho] at hl
      | cons e es =>
        exact ⟨_, .freshOwned hop.symm (by simp [partCount, ho] at hl; exact hl.symm) ho⟩
  | Sum s =>
    obtain ⟨body, T, hbody, hT⟩ := hb s.body.val hr
    cases ho : s.owned with
    | false =>
      obtain ⟨e, rfl⟩ := one (by simpa [partCount, ho] using hl)
      exact ⟨_, .total ho hbody hT⟩
    | true =>
      obtain ⟨e, ω, rfl⟩ := List.length_eq_two.1 (by simpa [partCount, ho] using hl)
      exact ⟨_, .totalOwned ho hbody hT⟩
  | Apply a => exact application hs a parts hr hl
  | Text t => obtain rfl := none' hl; exact ⟨_, .text⟩
  | Date d => obtain rfl := none' hl; exact ⟨_, .date⟩
  | Time t => obtain rfl := none' hl; exact ⟨_, .time⟩
  | Instant => obtain rfl := none' hl; exact ⟨_, .instant⟩

theorem terms (hb : Bodies S bodies) (hs : Literals S) {ts : List ir.tree.Term} {n : Nat}
    (h : Trees S.definitions S.before bodies ts n) :
    ∃ Ts : List Meaning.Term, Ts.length = n ∧ TreeTerms S ts Ts := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | @term ts t k hr _ ih =>
    obtain ⟨Ts, hn, hT⟩ := ih
    have hp : (Ts.drop k).length = partCount t.form := by simp; omega
    obtain ⟨T, hc⟩ := composed hb hs t.form (Ts.drop k) hr hp
    rw [← List.take_append_drop k Ts] at hT
    exact ⟨Ts.take k ++ [T], by simp; omega, .term hT hc⟩

theorem tree (hb : Bodies S bodies) (hs : Literals S) {ts : List ir.tree.Term}
    (h : Trees S.definitions S.before bodies ts 1) : ∃ T, TreeTerm S ts T := by
  obtain ⟨Ts, hn, hT⟩ := terms hb hs h
  obtain ⟨T, rfl⟩ := one hn
  exact ⟨T, hT⟩

/-! ## Definitions -/

variable {ds : List ir.tree.Definition}

theorem bodies_mean {before : Nat} {d : ir.tree.Definition} (hw : DefinitionWhole ds before d)
    (hs : Literals (siteOf ds before d)) :
    Bodies (siteOf ds before d) d.bodies.val.length := fun b => by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb
    have h := hw.operators b _ (List.getElem?_eq_getElem hb)
    obtain ⟨T, hT⟩ := tree (S := siteOf ds before d) (bodies := b)
      (fun c hc => ih c hc (Nat.lt_trans hc hb)) hs h
    exact ⟨_, T, List.getElem?_eq_getElem hb, hT⟩

/-- A tree of a definition has a meaning. -/
theorem defined (hw : ∀ (i : Nat) d, ds[i]? = some d → DefinitionWhole ds i d) (before : Nat) :
    ∀ d, ds[before]? = some d → ∀ ts, Trees ds before d.bodies.val.length ts 1 →
      ∃ T, TreeTerm (siteOf ds before d) ts T := by
  induction before using Nat.strong_induction_on with
  | _ before ih =>
    intro d hd ts h
    have hs : Literals (siteOf ds before d) := fun f k d' l hf hd' hl =>
      ih f hf d' hd' _ ((hw f d' hd').literals l (List.mem_of_getElem? hl))
    exact tree (S := siteOf ds before d) (bodies_mean (hw before d hd) hs) hs h

theorem optional {S : TreeSite} (x : Option (alloc.vec.Vec ir.tree.Term)) :
    (∀ e, x = some e → ∃ T, TreeTerm S e.val T) → ∃ y : Option Meaning.Term, match x, y with
      | none, none => True
      | some e, some t => TreeTerm S e.val t
      | _, _ => False := by
  intro h
  cases x with
  | none => exact ⟨none, trivial⟩
  | some e =>
    obtain ⟨T, hT⟩ := h e rfl
    exact ⟨some T, hT⟩

theorem parameter {before : Nat} {d : ir.tree.Definition} (hw : DefinitionWhole ds before d)
    (hm : ∀ ts, Trees ds before d.bodies.val.length ts 1 →
      ∃ T, TreeTerm (siteOf ds before d) ts T)
    (x : ir.tree.Parameter) (hx : x ∈ d.parameters.val) :
    ∃ q, TreeParameter (siteOf ds before d) x q := by
  obtain ⟨u, hu⟩ := optional (S := siteOf ds before d) x.default
    fun e he => hm _ (hw.defaults x hx e he)
  obtain ⟨ω, hω⟩ := optional (S := siteOf ds before d) x.owner
    fun e he => hm _ (hw.owners x hx e he)
  obtain ⟨cs, hc⟩ := all (l := x.predicates.val)
    (R := fun c (r : Meaning.Predicate) => c.message.val = r.message ∧
      TreeTerm (siteOf ds before d) c.condition.val r.condition) fun c hc => by
      obtain ⟨T, hT⟩ := hm _ (hw.predicates x hx c hc)
      exact ⟨⟨T, c.message.val⟩, rfl, hT⟩
  cases hd : measureOf x.declared with
  | none =>
    exact ⟨⟨x.label.val, x.declared.list.isSome, (rowDefinition x.declared).map (·.val), none, u,
      cs⟩, rfl, by simp [hd], rfl, rfl, hu, hc⟩
  | some m =>
    exact ⟨⟨x.label.val, x.declared.list.isSome, (rowDefinition x.declared).map (·.val),
      some (m.family.val, ω), u, cs⟩, rfl, by rw [hd]; exact ⟨rfl, hω⟩, rfl, rfl, hu, hc⟩

theorem definition {before : Nat} {d : ir.tree.Definition} (hw : DefinitionWhole ds before d)
    (hm : ∀ ts, Trees ds before d.bodies.val.length ts 1 →
      ∃ T, TreeTerm (siteOf ds before d) ts T) : ∃ D, TreeDefinition ds before d D := by
  obtain ⟨qs, hq⟩ := all (parameter hw hm)
  obtain ⟨rs, hr⟩ := all (l := d.outlets.val)
    (R := fun o (r : Meaning.Result) => o.label.val = r.label ∧
      TreeTerm (siteOf ds before d) o.body.val r.body) fun o ho => by
      obtain ⟨T, hT⟩ := hm _ (hw.bodies o ho)
      exact ⟨⟨o.label.val, T⟩, rfl, hT⟩
  obtain ⟨bs, hb⟩ := all (l := d.providers.val)
    (R := fun b (x : Nat × Meaning.Term) => b.implicit.val = x.1 ∧
      TreeTerm (siteOf ds before d) b.term.val x.2) fun b hb => by
      obtain ⟨T, hT⟩ := hm _ (hw.providers b hb)
      exact ⟨(b.implicit.val, T), rfl, hT⟩
  exact ⟨⟨qs, rs, bs⟩, hw.operators, hq, hr, hb⟩

theorem scale (hw : ∀ (i : Nat) d, ds[i]? = some d → DefinitionWhole ds i d) (F u : Nat)
    (s : ir.tree.Scale) : ∃ s', TreeScale ds F u s s' := by
  cases s with
  | Literal q => exact ⟨_, .literal⟩
  | Dynamic =>
    obtain ⟨xs, hx⟩ := all
      (l := (scalesOf ds).filter fun a => a.2.2.family.val = F ∧ a.2.2.unit.val = u)
      (R := fun a (x : Nat × Meaning.Term) => a.1 = x.1 ∧
        TreeTerm (siteOf ds a.1 a.2.1) a.2.2.term.val x.2) fun a ha => by
        have ha := List.mem_of_mem_filter ha
        simp only [scalesOf, List.mem_flatMap, List.mem_map] at ha
        obtain ⟨⟨d, i⟩, hd, s, hs, rfl⟩ := ha
        have hd : ds[i]? = some d := List.mem_zipIdx_iff_getElem?.1 hd
        obtain ⟨T, hT⟩ := defined hw i d hd _ ((hw i d hd).scales s hs)
        exact ⟨(i, T), rfl, hT⟩
    exact ⟨_, .dynamic hx⟩

end TreesWhole

open TreesWhole in
/-- Whatever is whole has a meaning. -/
theorem whole_means : WholeMeans := fun t h => by
  have hm := defined h.definitions
  obtain ⟨Ds, hn, hD⟩ := indexed (l := t.definitions.val)
    (R := fun i d D => TreeDefinition t.definitions.val i d D)
    fun i d hd => definition (h.definitions i d hd) (hm i d hd)
  obtain ⟨Fs, hf, hF⟩ := indexed (l := t.families.val)
    (R := fun F f (scales : List Meaning.Scale) => f.units.val.length = scales.length ∧
      ∀ (u : Nat) s s', f.units.val[u]? = some s → scales[u]? = some s' →
        TreeScale t.definitions.val F u s s')
    fun F f _ => indexed (l := f.units.val) (R := fun u => TreeScale t.definitions.val F u)
      fun u s _ => scale h.definitions F u s
  obtain ⟨es, he⟩ := all (l := t.implicits.val)
    (R := fun i e =>
      TreeTerm ⟨t.definitions.val, t.definitions.val.length, [], 0⟩ i.root.val e)
    fun i hi => tree (S := ⟨t.definitions.val, t.definitions.val.length, [], 0⟩) (bodies := 0)
      (fun b hb => absurd hb (Nat.not_lt_zero b))
      (fun f k d l _ hd hl =>
        hm f d hd _ ((h.definitions f d hd).literals l (List.mem_of_getElem? hl)))
      (h.implicits i hi)
  exact ⟨⟨Ds, Fs, es, t.root.val, precision⟩, rfl, rfl,
    fun i d hd => ⟨(h.definitions i d hd).owners, (h.definitions i d hd).scales,
      (h.definitions i d hd).literals⟩, h.toUsed, ⟨hf, hF⟩, he, hn, hD⟩

end Lemma.Proofs
