import Proofs.MeaningTypes
import Proofs.ValidAnnotateSpots

/-! Part 2c of `TreesValid`: what is known of the spots of a tree, all together. -/

open Aeneas Aeneas.Std Result

namespace Lemma.Proofs.ValidAnnotate

open Specification Arranging ir.program Valid

/-! ## Choices that rest on others -/

/-- Choices that each rest on choices before can be made. -/
theorem build {α β : Type} (x0 : β) {r : α → α → Prop} (hw : WellFounded r)
    (tr : ∀ {a b c}, r a b → r b c → r a c) (Ok : (α → β) → α → Prop)
    (ext : ∀ A A' a, (∀ b, b = a ∨ r b a → A b = A' b) → Ok A a → Ok A' a)
    (step : ∀ A a, (∀ b, r b a → Ok A b) → ∃ A', (∀ b, b ≠ a → A' b = A b) ∧ Ok A' a) :
    ∃ A, ∀ a, Ok A a := by
  classical
  let F : (a : α) → ((b : α) → r b a → β) → β := fun a before =>
    let A0 : α → β := fun b => if h : r b a then before b h else x0
    if h : ∃ x, Ok (fun b => if b = a then x else A0 b) a then h.choose else x0
  let A := hw.fix F
  refine ⟨A, fun a => ?_⟩
  induction a using hw.induction with
  | _ a ih =>
    let A0 : α → β := fun b => if r b a then A b else x0
    have h0 : ∀ b, r b a → Ok A0 b := fun b hb => ext A A0 b (by
      rintro c (rfl | hc)
      · simp only [A0, ite_eq_left hb]
      · simp only [A0, ite_eq_left (tr hc hb)]) (ih b hb)
    obtain ⟨A', h1, h2⟩ := step A0 a h0
    have h : ∃ x, Ok (fun b => if b = a then x else A0 b) a := by
      refine ⟨A' a, ext A' _ a ?_ h2⟩
      intro b _
      by_cases hb : b = a
      · subst hb
        simp
      · simp [hb, h1 b hb]
    have he : A a = h.choose := by
      have : A a = F a fun b _ => A b := hw.fix_eq F a
      rw [this]
      exact dite_eq_left h
    refine ext _ A a ?_ h.choose_spec
    rintro b (rfl | hb)
    · simp [he]
    · by_cases hne : b = a
      · subst hne
        simp [he]
      · simp [hne, A0, hb]

/-! ## The order of spots -/

/-- The place of a spot in the order: bodies are after all other spots, from the last definition to the
first, and in a definition from the last to the first. -/
def keyOf (t : ir.tree.Program) : Spot → Nat × Nat
  | .body f b => (t.definitions.val.length - f + 1,
      ((t.definitions.val[f]?.map (·.bodies.val.length)).getD 0) - b)
  | _ => (0, 0)

def Earlier (t : ir.tree.Program) (s s' : Spot) : Prop :=
  Prod.Lex (· < ·) (· < ·) (keyOf t s) (keyOf t s')

theorem earlier_wf (t : ir.tree.Program) : WellFounded (Earlier t) :=
  InvImage.wf (keyOf t) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

theorem earlier_iff {t : ir.tree.Program} {s s' : Spot} : Earlier t s s' ↔
    (keyOf t s).1 < (keyOf t s').1 ∨
      ((keyOf t s).1 = (keyOf t s').1 ∧ (keyOf t s).2 < (keyOf t s').2) := Prod.lex_def

theorem earlier_trans {t : ir.tree.Program} {a b c : Spot} (h : Earlier t a b)
    (h' : Earlier t b c) : Earlier t a c := by
  rw [earlier_iff] at *
  omega

variable {P : Meaning.Program} {S : Meaning.Signature} {R : Meaning.Ranking} {K W : Nat}
  {t : ir.tree.Program}

theorem body_spot {f b : Nat} {ts : List ir.tree.Term} (h : (Spot.body f b).terms t = some ts) :
    ∃ d y, t.definitions.val[f]? = some d ∧ d.bodies.val[b]? = some y ∧ ts = y.terms.val := by
  simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, y, hy, h⟩ := h
  exact ⟨d, y, hd, hy, (Option.some.inj h).symm⟩

/-- The spots of later definitions are earlier in the order. -/
theorem later_earlier {f b : Nat} {us : List ir.tree.Term}
    (h : (Spot.body f b).terms t = some us) {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) (hd : ∀ g, s.definition = some g → f < g) :
    Earlier t s (.body f b) := by
  obtain ⟨d, y, hf, -, -⟩ := body_spot h
  have := (List.getElem?_eq_some_iff.mp hf).1
  rw [earlier_iff]
  cases s with
  | body g c =>
    have := hd g rfl
    simp only [keyOf]
    omega
  | _ => simp [keyOf]

/-- The operator of a body is in an earlier spot. -/
theorem operator_earlier (hP : TreeProgram t P) {f b : Nat} {s : Spot} {ts : List ir.tree.Term}
    (hs : s.terms t = some ts) (hd : s.definition = some f) {x : ir.tree.Term} (hx : x ∈ ts)
    (hb : bodyOf x.form = some b) : Earlier t s (.body f b) := by
  rw [earlier_iff]
  cases s with
  | body g c =>
    cases hd
    have := body_later hP hs hx hb
    obtain ⟨d, y, hf, hy, -⟩ := body_spot hs
    have := (List.getElem?_eq_some_iff.mp hy).1
    refine .inr ⟨rfl, ?_⟩
    simp only [keyOf, hf, Option.map_some, Option.getD_some]
    omega
  | _ => simp [keyOf]

/-! ## Notes -/

/-- What is chosen for a spot: its terms, its scope before it is capped, how high its variables are, the
layer that its terms are above, what is known of its terms, and the types of its variables. -/
structure Note where
  terms : List ir.tree.Term
  scope : Meaning.Scope
  heights : List Height
  start : Nat
  infos : List Info
  types : List Ty

noncomputable def Note.info (a : Note) : SpotInfo := ⟨capScope a.scope, a.heights, a.infos⟩

/-- The number of variables that a spot may have. -/
def roomOf (t : ir.tree.Program) : Spot → Nat
  | .body f b => ((t.definitions.val[f]?.map (·.bodies.val.length)).getD 0) - b + 1
  | _ => 1

/-- A spot that is annotated. -/
structure Noted (t : ir.tree.Program) (P : Meaning.Program) (S : Meaning.Signature)
    (R : Meaning.Ranking) (K W : Nat) (s : Spot) (ts : List ir.tree.Term) (a : Note) : Prop where
  same : SameList ts a.terms
  typed : SpotTyped P S (s.site t) a.terms a.info
  definition : a.scope.definition = s.definition
  body : a.scope.body = s.isBody
  reader : ∃ r, a.scope.reader = some r ∧ r.ranking = R ∧
    (s.isBody = false → r.provider = s.isProvider)
  types : (capScope a.scope).binders = a.types.map (writtenType (s.site t).count)
  fine : ScopeFine P K W a.scope
  few : a.scope.binders.length ≤ roomOf t s
  heights : HeightsOk a.scope a.heights a.start
  above : ∀ y ∈ a.infos, a.start < y.layer
  levels : a.scope.body = true → ∀ r, a.scope.reader = some r → ∀ y ∈ a.infos, y.level = r.level
  owes : ∀ (i : Nat) x info, a.terms[i]? = some x → a.infos[i]? = some info →
    Owes P S K (s.site t) a.scope x info (partInfos a.terms a.infos i)

/-- A body is as its operator asks. -/
def BodyOk (t : ir.tree.Program) (A : Spot → Note) (f b : Nat) : Prop :=
  ∀ (s : Spot) us (i : Nat) x info, s.definition = some f → s.isLiteral = false →
    s.terms t = some us → us[i]? = some x → bodyOf x.form = some b →
    (A s).infos[i]? = some info →
    Valid.BodyTyped t (fun s => (A s).info) s (partInfos (A s).terms (A s).infos i) info (.body f b)
      (A (.body f b)).terms

/-- A spot that is no literal argument is annotated. -/
def Ok (t : ir.tree.Program) (P : Meaning.Program) (S : Meaning.Signature) (R : Meaning.Ranking)
    (K W : Nat) (A : Spot → Note) (s : Spot) : Prop :=
  s.isLiteral = false → ∀ ts, s.terms t = some ts → Noted t P S R K W s ts (A s) ∧
    (s.isBody = false → (A s).heights = s.heights R ∧ (A s).types = s.binderTypes t ∧
      ∃ h, Demand t P S R s h ∧ Meets (s.site t).count (A s).terms (A s).info h) ∧
    ∀ f b, s = .body f b → BodyOk t A f b

/-- What `BodyTyped` says is of two spots only, and of the number of parameters. -/
theorem body_typed {t t' : ir.tree.Program} {A A' : Spot → SpotInfo} {s sb : Spot}
    {parts : List (Info × Ty)} {info : Info} {ts : List ir.tree.Term}
    (h : Valid.BodyTyped t A s parts info sb ts) (h1 : A' s = A s) (h2 : A' sb = A sb)
    (hc : (s.site t').count = (s.site t).count) : Valid.BodyTyped t' A' s parts info sb ts := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc, h2]
    exact h.asked
  · rw [h2]
    exact h.levels
  · rw [h1, h2]
    exact h.heights
  · rw [h2]
    exact h.layers

theorem ok_ext (hP : TreeProgram t P) (A A' : Spot → Note) (s : Spot)
    (h : ∀ b, b = s ∨ Earlier t b s → A b = A' b) (ho : Ok t P S R K W A s) :
    Ok t P S R K W A' s := by
  intro hl ts hs
  obtain ⟨h1, h2, h3⟩ := ho hl ts hs
  have e := h s (.inl rfl)
  refine ⟨e ▸ h1, fun hb => e ▸ h2 hb, ?_⟩
  rintro f b rfl s' us i x info hd hl' hs' hx hb hi
  have e' := h s' (.inr (operator_earlier hP hs' hd (List.mem_of_getElem? hx) hb))
  rw [← e'] at hi
  have := h3 f b rfl s' us i x info hd hl' hs' hx hb hi
  rw [← e', ← e]
  exact body_typed this (by simp only [e']) (by simp only [e]) rfl

/-! ## Forms that are the same -/

theorem same_apply {f g : ir.tree.Form} (h : SameForm f g) {a : ir.tree.Application} :
    f = .Apply a ↔ g = .Apply a := by
  cases h <;> simp

theorem same_body {f g : ir.tree.Form} (h : SameForm f g) : bodyOf f = bodyOf g := by
  cases h <;> rfl

theorem info_at {site : TreeSite} {ts : List ir.tree.Term} {I : SpotInfo}
    (h : SpotTyped P S site ts I) {i : Nat} {x : ir.tree.Term} (hx : ts[i]? = some x) :
    ∃ info, I.infos[i]? = some info ∧
      NodeTyped P S site I.scope I.heights x info (partInfos ts I.infos i) := by
  have hi := (List.getElem?_eq_some_iff.mp hx).1
  rw [← h.length] at hi
  exact ⟨_, List.getElem?_eq_getElem hi, h.node i _ _ hx (List.getElem?_eq_getElem hi)⟩

theorem site_definitions (s : Spot) : (s.site t).definitions = t.definitions.val := by
  cases h : s.definition with
  | none => rw [site_root h]
  | some f =>
    cases hd : t.definitions.val[f]? with
    | none => simp [Spot.site, h, hd]
    | some d => rw [site_of h hd]; rfl

theorem site_eq {s s' : Spot} (h : s.definition = s'.definition) : s.site t = s'.site t := by
  simp [Spot.site, h]

/-! ## Literal arguments -/

/-- A use of a literal argument. -/
structure UseOf (t : ir.tree.Program) (P : Meaning.Program) (S : Meaning.Signature)
    (R : Meaning.Ranking) (f k : Nat) (us : List ir.tree.Term) (u : LiteralUse) : Prop where
  scope : u.hyp.scope = literalScope f R u.level
  literal : Meaning.IsLiteralArgument u.hyp.term
  deriv : Deriv P S u.hyp
  tree : TreeTerms ((Spot.literal f k).site t) us [u.hyp.term]

theorem literal_spot {f k : Nat} {d : ir.tree.Definition} (hd : t.definitions.val[f]? = some d)
    (hk : k < d.literals.val.length) :
    (Spot.literal f k).terms t = some d.literals.val[k].terms.val := by
  simp [Spot.terms, hd, hk]

theorem list_at {α β : Type} {xs : List α} {ys : List β} {γ : Type} {f : α → γ} {g : β → γ}
    (h : xs.map f = ys.map g) {i : Nat} {x : α} (hx : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ f x = g y := by
  have := congrArg (·[i]?) h
  simp only [List.getElem?_map, hx, Option.map_some] at this
  cases hy : ys[i]? with
  | none => simp [hy] at this
  | some y =>
    rw [hy] at this
    exact ⟨y, rfl, by simpa using this⟩

/-- A literal argument of an application of a spot that is annotated is asked by its rule. -/
theorem literal_use {s : Spot} {ts : List ir.tree.Term} {a : Note}
    (h : Noted t P S R K W s ts a) {i : Nat} {x : ir.tree.Term} {info : Info}
    (hx : a.terms[i]? = some x) (hi : a.infos[i]? = some info) {ap : ir.tree.Application}
    (hf : x.form = .Apply ap) {y : ir.tree.Argument} (hy : y ∈ ap.arguments.val) {k : Usize}
    (hk : y.literal = some k) : ∃ u ∈ info.literals, u.parameter = y.parameter.val ∧
      ∃ us, (Spot.literal ap.definition.val k.val).terms t = some us ∧
        UseOf t P S R ap.definition.val k.val us u := by
  have hn := h.typed.node i x info hx hi
  have ho := (h.owes i x info hx hi).literals
  have hc := hn.composes
  have hr := hn.rule
  obtain ⟨r, hrr, hR, -⟩ := h.reader
  have hreader : ((a.info.scope.at info.level).reader.map (·.ranking)) = some R := by
    simp [Note.info, capScope, Meaning.Scope.at, hrr, hR]
  generalize a.info.scope.at info.level = Γ at hr hreader
  rw [hf] at hc
  generalize (partInfos a.terms a.info.infos i).map (·.1.term) = ps at hc
  generalize info.term = T at hc hr
  generalize info.parts = parts at hr
  generalize info.body = body at hr
  generalize info.literals = literals at hr ho ⊢
  generalize writtenType (s.site t).count x.ty = τ at hr
  cases hc with
  | @apply _ f n xs gs args providers hm hg hrefs hl =>
    cases hr with
    | apply ls ms hD hb hlt hn1 hn2 h1 h2 h3 h4 h5 h6 =>
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
      obtain ⟨α, hα, he⟩ := list_at hm hj
      simp only [Prod.mk.injEq, hk, Option.isSome_some] at he
      obtain ⟨-, d, hd, hkd⟩ := hrefs y hy k hk
      have ht := hl j y α k d _ hj hα hk hd (List.getElem?_eq_getElem hkd)
      rw [site_definitions] at hd ht
      have hmem : α ∈ args.filter fun a => a.2.1 :=
        List.mem_filter.mpr ⟨List.mem_of_getElem? hα, by rw [← he.2]⟩
      have hu : (⟨α.1, ls α.1, ⟨Γ.literal f.val (ls α.1), α.2.2, S.parameter f.val α.1⟩⟩ :
          LiteralUse) ∈ applyLiterals S Γ f.val ls args := List.mem_map.mpr ⟨α, hmem, rfl⟩
      refine ⟨_, hu, he.1.symm, _, literal_spot hd hkd, ?_, ?_, ho _ hu, ?_⟩
      · simp only [Meaning.Scope.literal, hreader]
        rfl
      · refine h3 α.1 α.2.2 ?_
        rw [he.2]
        exact List.mem_of_getElem? hα
      · rw [site_of rfl hd]
        exact ht

/-- A literal argument has a use, when the spots of later definitions are annotated. -/
theorem literal_used (hP : TreeProgram t P) (A : Spot → Note) : ∀ (n f : Nat),
    t.definitions.val.length - f ≤ n →
    (∀ s : Spot, s.isLiteral = false → (∀ g, s.definition = some g → f < g) →
      ∀ ts, s.terms t = some ts → Noted t P S R K W s ts (A s)) →
    ∀ k us, (Spot.literal f k).terms t = some us → ∃ u, UseOf t P S R f k us u := by
  intro n
  induction n with
  | zero =>
    intro f hf _ k us hs
    obtain ⟨d, hd⟩ := spot_def hs (f := f) rfl
    have := (List.getElem?_eq_some_iff.mp hd).1
    omega
  | succ n ih =>
    intro f hf hA k us hs
    obtain ⟨d, hd⟩ := spot_def hs (f := f) rfl
    have hlt := (List.getElem?_eq_some_iff.mp hd).1
    have hk : k < d.literals.val.length := by
      by_contra hn
      simp [Spot.terms, hd, List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hs
    obtain ⟨x, hx, ap, hform, hdef, y, hy, m, hm, hmk⟩ := hP.used.literals f d k hd hk
    obtain ⟨s, ts, i, hts, hi⟩ := term_spot hx
    have hlater : ∀ g, s.definition = some g → f < g := by
      intro g hg
      obtain ⟨before, b, htr, h1, -⟩ := spot_trees hP hts
      obtain ⟨rfl, -⟩ := h1 g hg
      have := TreesAccepted.trees_refer htr x (List.mem_of_getElem? hi)
      rw [hform] at this
      have := (this y hy m hm).1
      omega
    cases hl : s.isLiteral with
    | true =>
      exfalso
      cases s with
      | literal g j =>
        have hg := hlater g rfl
        have hgt := (List.getElem?_eq_some_iff.mp (spot_def hts (f := g) rfl).choose_spec).1
        obtain ⟨u, hu⟩ := ih g (by omega) (fun s hs hd => hA s hs fun e he => by
          have := hd e he
          omega) j ts hts
        exact (literal_plain hu.tree (deriv_literal hu.deriv hu.literal) x
          (List.mem_of_getElem? hi)).1 ap hform
      | _ => cases hl
    | false =>
      have hN := hA s hl hlater ts hts
      obtain ⟨x', hx', hsame⟩ := pair_left hN.same hi
      obtain ⟨info, hinfo, -⟩ := info_at hN.typed hx'
      obtain ⟨u, -, -, us', hus, hu⟩ :=
        literal_use hN hx' hinfo ((same_apply hsame).mp hform) hy hm
      rw [hdef, hmk] at hus hu
      rw [hs] at hus
      obtain rfl := Option.some.inj hus
      exact ⟨u, hu⟩

/-! ## The spots that are no bodies -/

theorem step_outer (hP : TreeProgram t P) (hS : TreeSignature t S)
    (hT : Meaning.TypedWith P S (some R)) (hf : Fine P S K W)
    (hw : (programTerms t).length ≤ W) (A : Spot → Note) (s : Spot) (hb : s.isBody = false)
    (hl : s.isLiteral = false) {ts : List ir.tree.Term} (hs : s.terms t = some ts) :
    ∃ A', (∀ b, b ≠ s → A' b = A b) ∧ Ok t P S R K W A' s := by
  obtain ⟨h, hd, htree, hder⟩ := demanded hP hS hT hs hb hl
  obtain ⟨hscope, hfine, hcap, hheights, hty⟩ := demand_scope hP hS hT hf hs hd
  have hlen : ts.length ≤ W := (spot_length hs).1.trans hw
  have hpos : 1 ≤ ts.length := List.length_pos_iff.mpr (spot_some hP hs)
  obtain ⟨us, infos, hsame, htyped, ⟨x, info, hx, hi, hask⟩, hlay, hlev, howes⟩ :=
    annotated_site hf (s.site t) htree hder hlen hfine
      (fun d D hd hD => spot_count hP s d D (hscope.definition ▸ hd) hD) hheights
  refine ⟨Function.update A s ⟨us, h.scope, s.heights R, 0, infos, s.binderTypes t⟩,
    fun b hb => Function.update_of_ne hb _ _, ?_⟩
  intro _ ts' hs'
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  rw [Function.update_self]
  refine ⟨⟨hsame, htyped, hscope.definition, hscope.body, hscope.reader, ?_, hfine, ?_, hheights,
    fun y hy => (hlay y hy).1, hlev, howes⟩, fun _ => ⟨rfl, rfl, h, hd, x, info, hx, hi, ?_⟩, ?_⟩
  · simp only [hcap]
    exact hscope.binders
  · simp only [hscope.binders, List.length_map]
    cases s with
    | body => cases hb
    | predicate f x c =>
      simp only [Spot.binderTypes, roomOf, List.length_map]
      cases Spot.parameterAt t f x <;> simp
    | _ => simp [Spot.binderTypes]
  · rw [hty _ hpos hlen, hcap] at hask
    simpa only [Note.info, hcap] using hask
  · rintro f b rfl
    cases hb

/-! ## Bodies -/

theorem fine_cap {Γ : Meaning.Scope} (h : ScopeFine P K W Γ) : ScopeFine P K W (capScope Γ) := by
  refine ⟨h.definition, by simpa [capScope] using h.count, fun T hT => ?_⟩
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT
  rcases h.binders U hU with ⟨E, rfl⟩ | hd
  · exact .inl ⟨_, rfl⟩
  · rw [declared_variable hd]
    exact .inr hd

theorem bind_at (Γ : Meaning.Scope) (L : Meaning.Level) (E : Meaning.Base) :
    (capScope ((Γ.at L).bind E)).at L = capScope ((Γ.at L).bind E) := by
  obtain ⟨d, bs, b, r⟩ := Γ
  cases r <;> rfl

theorem step_body (hP : TreeProgram t P) (hf : Fine P S K W)
    (hw : (programTerms t).length ≤ W) (A : Spot → Note) (f b : Nat)
    (hA : ∀ s, Earlier t s (.body f b) → Ok t P S R K W A s) {ts : List ir.tree.Term}
    (hs : (Spot.body f b).terms t = some ts) :
    ∃ A', (∀ s, s ≠ .body f b → A' s = A s) ∧ Ok t P S R K W A' (.body f b) := by
  obtain ⟨d, y, hd, hy, rfl⟩ := body_spot hs
  have hbl := (List.getElem?_eq_some_iff.mp hy).1
  obtain ⟨s, ss, i, x, hsd, hss, hx, hb⟩ := operator_spot hP hs
  have hxm := List.mem_of_getElem? hx
  have hearly := operator_earlier hP hss hsd hxm hb
  -- The operator is in no literal argument.
  have hl : s.isLiteral = false := by
    cases hl : s.isLiteral with
    | false => rfl
    | true =>
      exfalso
      cases s with
      | literal g k =>
        cases hsd
        obtain ⟨u, hu⟩ := literal_used (S := S) (R := R) (K := K) (W := W) hP A _ f le_rfl
          (fun s' hl' hd' ts' hs' => (hA s' (later_earlier hs hs' hd') hl' ts' hs').1) k ss hss
        have := (literal_plain hu.tree (deriv_literal hu.deriv hu.literal) x hxm).2
        rw [hb] at this
        cases this
      | _ => cases hl
  have hne : s ≠ .body f b := by
    rintro rfl
    have := body_later hP hss hxm hb
    omega
  obtain ⟨hN, -, -⟩ := hA s hearly hl ss hss
  obtain ⟨x', hx', hsame⟩ := pair_left hN.same hx
  obtain ⟨info, hinfo, -⟩ := info_at hN.typed hx'
  obtain ⟨h, h', y', c, E, E', hy', htree, hder, hscope, hty, hbody, hcap, hhead, hlevel, hlayer,
    hfineE, hformE⟩ := (hN.owes i x' info hx' hinfo).body b ((same_body hsame).symm.trans hb)
  obtain ⟨r, hr, hrank, -⟩ := hN.reader
  have hsite : (Spot.body f b).site t = s.site t := site_eq hsd.symm
  obtain rfl : y' = y := by
    rw [site_of hsd hd] at hy'
    simp only [siteOf] at hy'
    rw [hy] at hy'
    exact (Option.some.inj hy').symm
  -- The list is above what the variables of the spot are bound to.
  have hstart : (A s).start < c.1.layer := by
    have hc : c ∈ partInfos (A s).terms (A s).infos i := List.mem_of_mem_head? hhead
    obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hc
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hj
    obtain ⟨z, -, w, hw', hj⟩ := hj
    obtain rfl := Option.some.inj hj
    exact hN.above w (List.mem_of_getElem? hw')
  have hmem : info ∈ (A s).infos := List.mem_of_getElem? hinfo
  -- There are fewer variables than terms.
  have hroom : roomOf t s + 1 ≤ roomOf t (.body f b) := by
    have : roomOf t (.body f b) = d.bodies.val.length - b + 1 := by
      simp [roomOf, hd]
    rw [this]
    cases s with
    | body g c' =>
      cases hsd
      have := body_later hP hss hxm hb
      obtain ⟨d', y', hd', hy', -⟩ := body_spot hss
      rw [hd] at hd'
      obtain rfl := Option.some.inj hd'
      have := (List.getElem?_eq_some_iff.mp hy').1
      simp only [roomOf, hd, Option.map_some, Option.getD_some]
      omega
    | _ => simp only [roomOf]; omega
  have hmax : roomOf t (.body f b) ≤ Usize.max := by
    have h1 := bodies_few hP hd hbl
    have h2 := hf.weight
    have : roomOf t (.body f b) = d.bodies.val.length - b + 1 := by
      simp [roomOf, hd]
    omega
  have hfew : h.scope.binders.length ≤ roomOf t (.body f b) := by
    rw [hscope]
    have := hN.few
    simp only [Meaning.Scope.bind, Meaning.Scope.at, List.length_append, List.length_singleton]
    omega
  have hfine : ScopeFine P K W h.scope := by
    refine ⟨?_, hfew.trans hmax, ?_⟩
    · rw [hscope]
      exact hN.fine.definition
    · intro T hT
      rw [hscope] at hT
      simp only [Meaning.Scope.bind, Meaning.Scope.at, List.mem_append, List.mem_singleton] at hT
      rcases hT with hT | rfl
      · exact hN.fine.binders T hT
      · exact .inl ⟨E, rfl⟩
  have hdef : h.scope.definition = s.definition := by
    rw [hscope]
    exact hN.definition
  have hbod : h.scope.body = true := by rw [hscope]; rfl
  have hread : h.scope.reader =
      some { r with level := info.level, bound := r.bound ++ [info.level.rank] } := by
    rw [hscope]
    simp [Meaning.Scope.bind, Meaning.Scope.at, hr]
  have hheights : HeightsOk h.scope ((A s).heights ++ [c.1.height]) c.1.layer := by
    obtain ⟨r', hr', hbound, hall⟩ := hN.heights.reader
    rw [hr] at hr'
    obtain rfl := Option.some.inj hr'
    refine ⟨_, hread, ?_, ?_⟩
    · simp [hbound, Info.height, hlevel]
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · rcases hall z hz with hz | ⟨h1, h2, h3, h4⟩
        · exact .inl hz
        · have := hN.levels h1 r hr info hmem
          exact .inr ⟨hbod, by rw [h2, ← this], by rw [h3, ← this], by omega⟩
      · rw [List.mem_singleton.mp hz]
        exact .inr ⟨hbod, by simp [Info.height, hlevel], by simp [Info.height, hlevel], le_rfl⟩
  have hlen : y'.terms.val.length ≤ W := (spot_length hs).1.trans hw
  obtain ⟨us, infos, husame, htyped, ⟨z, zinfo, hz, hzi, hask⟩, hlay, hlev, howes⟩ :=
    annotated_site hf (s.site t) htree hder hlen hfine
      (fun e D he hD => spot_count hP s e D (hdef ▸ he) hD) hheights
  obtain ⟨ty, hwritten, -⟩ := written_of hf (fine_cap hN.fine)
    (fun e D he hD => spot_count hP s e D (hN.definition ▸ he) hD)
    (T := .item (capBase E)) ⟨hfineE, fun _ _ he => (nomatch he)⟩ hformE
  refine ⟨Function.update A (.body f b)
    ⟨us, h.scope, (A s).heights ++ [c.1.height], c.1.layer, infos, (A s).types ++ [ty]⟩,
    fun b hb => Function.update_of_ne hb _ _, ?_⟩
  intro _ ts' hs'
  rw [hs] at hs'
  obtain rfl := Option.some.inj hs'
  refine ⟨?_, fun hb => (nomatch hb), ?_⟩
  · rw [Function.update_self]
    refine ⟨husame, hsite ▸ htyped, hdef.trans hsd, hbod,
      ⟨_, hread, hrank, fun hb => (nomatch hb)⟩, ?_, hfine, hfew, hheights,
      fun y hy => (hlay y hy).1, hlev, hsite ▸ howes⟩
    have := hN.types
    rw [hsite, List.map_append, ← this, hscope]
    simp [capScope, Meaning.Scope.bind, Meaning.Scope.at, capVariable, hwritten]
  · rintro f' b' he s' us' i' x'' info' hsd' hl' hs' hx'' hb' hi'
    cases he
    obtain ⟨rfl, rfl⟩ := operator_once hP hsd hsd' hss hs' hx hx'' hb hb'
    rw [Function.update_of_ne hne] at hi' ⊢
    rw [show (A s).infos[i]? = some info from hinfo] at hi'
    obtain rfl := Option.some.inj hi'
    rw [Function.update_self]
    refine ⟨⟨h', hbody, ⟨z, zinfo, hz, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · simp only [Function.update_self]
      exact hzi
    · simp only [Function.update_self, Note.info]
      refine ⟨hcap.scope.trans hask.scope, hcap.term.trans hask.term, ?_⟩
      refine Meaning.MeaningTypes.fits_trans hask.fits ?_
      have := hcap.fits
      rw [hty] at this ⊢
      exact this
    · simp only [Function.update_self, Note.info]
      rw [hcap.scope, hscope, bind_at]
    · simp only [Function.update_self, Note.info]
      intro w hw'
      exact hlev hbod _ hread w hw'
    · simp only [Function.update_self, Function.update_of_ne hne, Note.info]
      exact ⟨c, hhead, rfl⟩
    · simp only [Function.update_self, Note.info]
      intro c' hc' w hw'
      rw [hhead] at hc'
      obtain rfl := Option.some.inj hc'
      have := hlay w hw'
      omega

/-- All spots but literal arguments are annotated together. -/
theorem all_noted (hP : TreeProgram t P) (hS : TreeSignature t S)
    (hT : Meaning.TypedWith P S (some R)) (hf : Fine P S K W)
    (hw : (programTerms t).length ≤ W) : ∃ A, ∀ s, Ok t P S R K W A s := by
  refine build ⟨[], .root, [], 0, [], []⟩ (earlier_wf t) earlier_trans _
    (fun A A' s => ok_ext hP A A' s) fun A s hA => ?_
  cases hl : s.isLiteral with
  | true => exact ⟨A, fun _ _ => rfl, fun h => by rw [hl] at h; cases h⟩
  | false =>
    cases hs : s.terms t with
    | none => exact ⟨A, fun _ _ => rfl, fun _ ts h => by rw [hs] at h; cases h⟩
    | some ts =>
      cases hb : s.isBody with
      | false => exact step_outer hP hS hT hf hw A s hb hl hs
      | true =>
        cases s with
        | body f b => exact step_body hP hf hw A f b hA hs
        | _ => cases hb

/-! ## Literal arguments, for all their uses -/

/-- What is chosen for a literal argument. -/
structure LiteralNoted (t : ir.tree.Program) (P : Meaning.Program) (S : Meaning.Signature)
    (R : Meaning.Ranking) (f k : Nat) (us : List ir.tree.Term) (a : Note) : Prop where
  same : SameList us a.terms
  plain : ∀ x ∈ us, (∀ a, x.form ≠ .Apply a) ∧ bodyOf x.form = none
  typed : SpotTyped P S ((Spot.literal f k).site t) a.terms a.info
  scope : ∃ L, a.scope = literalScope f R L
  heights : a.heights = []
  types : a.types = []
  fits : ∃ x info, a.terms.getLast? = some x ∧ a.infos.getLast? = some info ∧
    ∀ u, UseOf t P S R f k us u → info.term = u.hyp.term ∧ info.level.rank ≤ u.level.rank ∧
      (writtenType ((Spot.literal f k).site t).count x.ty).Fits u.hyp.ty

theorem literal_cap (f : Nat) (R : Meaning.Ranking) (L : Meaning.Level) :
    capScope (literalScope f R L) = literalScope f R L := rfl

theorem literal_noted (hP : TreeProgram t P) (hT : Meaning.TypedWith P S (some R))
    (hf : Fine P S K W) (hw : (programTerms t).length ≤ W) {A : Spot → Note}
    (hA : ∀ s, Ok t P S R K W A s) {f k : Nat} {us : List ir.tree.Term}
    (hs : (Spot.literal f k).terms t = some us) : ∃ a, LiteralNoted t P S R f k us a := by
  obtain ⟨u, hu⟩ := literal_used (S := S) (R := R) (K := K) (W := W) hP A _ f le_rfl
    (fun s hl _ ts hs => (hA s hl ts hs).1) k us hs
  obtain ⟨d, hd⟩ := spot_def hs (f := f) rfl
  obtain ⟨D, hD, -⟩ := def_tree hP hd
  obtain ⟨vs, infos, L, h1, h2, x, info, hx, hi, hterm, hall⟩ :=
    annotated_literal hT hf ((Spot.literal f k).site t) hD
      (spot_count hP (Spot.literal f k) f D rfl hD) hu.tree ((spot_length hs).1.trans hw) hu.literal
      (UseOf t P S R f k us) ⟨u, hu⟩ fun v hv => ⟨hv.scope, by
        have := trees_of_one _ _ _ _ hv.tree hu.tree
        simpa using this, hv.deriv⟩
  refine ⟨⟨vs, literalScope f R L, [], 0, infos, []⟩, h1,
    literal_plain hu.tree (deriv_literal hu.deriv hu.literal), h2, ⟨L, rfl⟩, rfl, rfl, x, info, hx,
    hi, fun v hv => ⟨?_, hall v hv⟩⟩
  have := trees_of_one _ _ _ _ hv.tree hu.tree
  rw [hterm]
  simpa using this.symm

/-- What is chosen for all spots. -/
structure AllNoted (t : ir.tree.Program) (P : Meaning.Program) (S : Meaning.Signature)
    (R : Meaning.Ranking) (K W : Nat) (A : Spot → Note) : Prop where
  ok : ∀ s, Ok t P S R K W A s
  literal : ∀ f k us, (Spot.literal f k).terms t = some us →
    LiteralNoted t P S R f k us (A (.literal f k))

theorem every_noted (hP : TreeProgram t P) (hS : TreeSignature t S)
    (hT : Meaning.TypedWith P S (some R)) (hf : Fine P S K W)
    (hw : (programTerms t).length ≤ W) : ∃ A, AllNoted t P S R K W A := by
  classical
  obtain ⟨A, hA⟩ := all_noted hP hS hT hf hw
  have hB : ∀ s : Spot, ∃ a : Note, (s.isLiteral = false → a = A s) ∧
      ∀ f k us, s = .literal f k → s.terms t = some us → LiteralNoted t P S R f k us a := by
    intro s
    cases hl : s.isLiteral with
    | false => exact ⟨A s, fun _ => rfl, fun f k us h => by rw [h] at hl; cases hl⟩
    | true =>
      cases hs : s.terms t with
      | none => exact ⟨A s, fun h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
      | some ts =>
        cases s with
        | literal f k =>
          obtain ⟨a, ha⟩ := literal_noted hP hT hf hw hA hs
          refine ⟨a, fun h => (nomatch h), fun f' k' us h h' => ?_⟩
          cases h
          cases h'
          exact ha
        | _ => cases hl
  choose B hB1 hB2 using hB
  refine ⟨B, fun s hl ts hs => ?_, fun f k us hs => hB2 _ f k us rfl hs⟩
  obtain ⟨h1, h2, h3⟩ := hA s hl ts hs
  rw [hB1 s hl]
  refine ⟨h1, h2, ?_⟩
  rintro f b rfl s' us i x info hd hl' hs' hx hb hi
  rw [hB1 s' hl'] at hi ⊢
  rw [hB1 (.body f b) rfl]
  exact body_typed (A' := fun s => (B s).info) (h3 f b rfl s' us i x info hd hl' hs' hx hb hi)
    (by simp only [hB1 s' hl']) (by simp only [hB1 (.body f b) rfl]) rfl

/-! ## The tree -/

/-- A list as a vector, when it is not too long. -/
noncomputable def fit {α : Type} (l : List α) (v : alloc.vec.Vec α) : alloc.vec.Vec α :=
  if h : l.length ≤ Usize.max then alloc.vec.Vec.from l h else v

theorem fit_val {α : Type} {l : List α} {v : alloc.vec.Vec α} (h : l.length ≤ Usize.max) :
    (fit l v).val = l := by
  unfold fit
  rw [dite_eq_left h]
  exact alloc.vec.Vec.from_val l h

/-- A vector with every member changed. -/
def each {α : Type} (v : alloc.vec.Vec α) (g : Nat → α → α) : alloc.vec.Vec α :=
  alloc.vec.Vec.from (v.val.mapIdx g) (by rw [List.length_mapIdx]; exact v.property)

theorem each_val {α : Type} (v : alloc.vec.Vec α) (g : Nat → α → α) :
    (each v g).val = v.val.mapIdx g :=
  alloc.vec.Vec.from_val _ _

theorem each_get {α : Type} {v : alloc.vec.Vec α} {g : Nat → α → α} {i : Nat} {a : α}
    (h : v.val[i]? = some a) : (each v g).val[i]? = some (g i a) := by
  rw [each_val, List.getElem?_mapIdx, h]
  rfl

theorem index_pairs {α : Type} {r : α → α → Prop} : ∀ {l : List α} {g : Nat → α → α},
    (∀ (i : Nat) a, l[i]? = some a → r a (g i a)) → List.Forall₂ r l (l.mapIdx g)
  | [], _, _ => .nil
  | a :: l, g, h => by
    rw [List.mapIdx_cons]
    exact .cons (h 0 a rfl) (index_pairs fun i b hb => h (i + 1) b hb)

theorem each_pairs {α : Type} {r : α → α → Prop} {v : alloc.vec.Vec α} {g : Nat → α → α}
    (h : ∀ (i : Nat) a, v.val[i]? = some a → r a (g i a)) :
    List.Forall₂ r v.val (each v g).val := by
  rw [each_val]
  exact index_pairs h

section
variable (A : Spot → Note)

noncomputable def newTerms (s : Spot) (v : alloc.vec.Vec ir.tree.Term) :
    alloc.vec.Vec ir.tree.Term := fit (A s).terms v

noncomputable def newBody (f b : Nat) (x : ir.tree.Body) : ir.tree.Body :=
  ⟨fit (A (.body f b)).types x.variables, newTerms A (.body f b) x.terms⟩

noncomputable def newPredicate (f x c : Nat) (q : ir.tree.Predicate) : ir.tree.Predicate :=
  { q with condition := newTerms A (.predicate f x c) q.condition }

noncomputable def newParameter (f x : Nat) (q : ir.tree.Parameter) : ir.tree.Parameter :=
  { q with
    default := q.default.map (newTerms A (.default f x))
    owner := q.owner.map (newTerms A (.owner f x))
    predicates := each q.predicates (newPredicate A f x) }

noncomputable def newOutlet (f r : Nat) (o : ir.tree.Outlet) : ir.tree.Outlet :=
  { o with body := newTerms A (.result f r) o.body }

noncomputable def newProvider (f i : Nat) (b : ir.tree.Provider) : ir.tree.Provider :=
  { b with term := newTerms A (.provider f i) b.term }

noncomputable def newScale (f i : Nat) (s : ir.tree.DefinedScale) : ir.tree.DefinedScale :=
  { s with term := newTerms A (.scale f i) s.term }

noncomputable def newLiteral (f k : Nat) (l : ir.tree.Literal) : ir.tree.Literal :=
  ⟨newTerms A (.literal f k) l.terms⟩

noncomputable def newDefinition (f : Nat) (d : ir.tree.Definition) : ir.tree.Definition :=
  ⟨each d.bodies (newBody A f), each d.parameters (newParameter A f),
    each d.outlets (newOutlet A f), each d.providers (newProvider A f),
    each d.scales (newScale A f), each d.literals (newLiteral A f)⟩

noncomputable def newImplicit (g : Nat) (i : ir.tree.Implicit) : ir.tree.Implicit :=
  { i with root := newTerms A (.root g) i.root }

noncomputable def newTree (t : ir.tree.Program) : ir.tree.Program :=
  { t with
    implicits := each t.implicits (newImplicit A)
    definitions := each t.definitions (newDefinition A) }

end

/-- The terms that are chosen are the same. -/
def Chosen (t : ir.tree.Program) (A : Spot → Note) : Prop :=
  ∀ (s : Spot) ts, s.terms t = some ts → SameList ts (A s).terms

variable {A : Spot → Note}

theorem new_val (hA : Chosen t A) {s : Spot} {v : alloc.vec.Vec ir.tree.Term}
    (h : s.terms t = some v.val) : (newTerms A s v).val = (A s).terms :=
  fit_val ((hA s _ h).length_eq ▸ v.property)

theorem new_same (hA : Chosen t A) {s : Spot} {v : alloc.vec.Vec ir.tree.Term}
    (h : s.terms t = some v.val) : SameTerms v (newTerms A s v) := by
  unfold SameTerms
  rw [new_val hA h]
  exact hA s _ h

theorem new_option (hA : Chosen t A) {s : Spot} {o : Option (alloc.vec.Vec ir.tree.Term)}
    (h : ∀ v, o = some v → s.terms t = some v.val) :
    Option.Rel SameTerms o (o.map (newTerms A s)) := by
  cases o with
  | none => exact .none
  | some v => exact .some (new_same hA (h v rfl))

theorem new_parameter (hA : Chosen t A) {f x : Nat} {q : ir.tree.Parameter}
    (h : Spot.parameterAt t f x = some q) : SameParameter q (newParameter A f x q) := by
  refine ⟨rfl, rfl, new_option hA fun v hv => ?_, new_option hA fun v hv => ?_,
    each_pairs fun c y hy => ⟨rfl, new_same hA ?_⟩⟩
  · simp [Spot.terms, h, hv]
  · simp [Spot.terms, h, hv]
  · simp [Spot.terms, h, hy]

theorem new_definition (hA : Chosen t A) {f : Nat} {d : ir.tree.Definition}
    (hd : t.definitions.val[f]? = some d) : SameDefinition d (newDefinition A f d) := by
  refine ⟨each_pairs fun i y hy => new_same hA ?_, each_pairs fun i y hy => new_parameter hA ?_,
    each_pairs fun i y hy => ⟨rfl, rfl, new_same hA ?_⟩,
    each_pairs fun i y hy => ⟨rfl, new_same hA ?_⟩,
    each_pairs fun i y hy => ⟨rfl, rfl, new_same hA ?_⟩, each_pairs fun i y hy => new_same hA ?_⟩
  · simp [Spot.terms, hd, hy]
  · simp [Spot.parameterAt, hd, hy]
  · simp [Spot.terms, hd, hy]
  · simp [Spot.terms, hd, hy]
  · simp [Spot.terms, hd, hy]
  · simp [Spot.terms, hd, hy]

theorem new_tree (hA : Chosen t A) : SameTree t (newTree A t) := by
  refine ⟨rfl, rfl, each_pairs fun g i hi => ⟨rfl, rfl, new_same hA ?_⟩,
    each_pairs fun f d hd => new_definition hA hd⟩
  simp [Spot.terms, hi]

theorem new_def {f : Nat} {d : ir.tree.Definition} (hd : t.definitions.val[f]? = some d) :
    (newTree A t).definitions.val[f]? = some (newDefinition A f d) := each_get hd

theorem new_parameter_at {f x : Nat} {q : ir.tree.Parameter}
    (h : Spot.parameterAt t f x = some q) :
    Spot.parameterAt (newTree A t) f x = some (newParameter A f x q) := by
  obtain ⟨d, hd, hx⟩ := parameter_at h
  have h2 : (newDefinition A f d).parameters.val[x]? = some (newParameter A f x q) := each_get hx
  simp [Spot.parameterAt, new_def hd, h2]

theorem new_terms (hA : Chosen t A) {s : Spot} {ts : List ir.tree.Term}
    (h : s.terms t = some ts) : s.terms (newTree A t) = some (A s).terms := by
  have h0 := h
  cases s with
  | body f b =>
    obtain ⟨d, y, hd, hy, rfl⟩ := body_spot h
    have h2 : (newDefinition A f d).bodies.val[b]? = some (newBody A f b y) := each_get hy
    simp only [Spot.terms, new_def hd, h2, Option.bind_eq_bind, Option.bind_some]
    exact congrArg some (new_val hA h0)
  | default f x =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, e, he, h⟩ := h
    obtain rfl := Option.some.inj h
    have h2 : (newParameter A f x q).default = some (newTerms A (.default f x) e) := by
      simp [newParameter, he]
    simp only [Spot.terms, new_parameter_at hq, h2, Option.bind_eq_bind, Option.bind_some]
    exact congrArg some (new_val hA h0)
  | owner f x =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, e, he, h⟩ := h
    obtain rfl := Option.some.inj h
    have h2 : (newParameter A f x q).owner = some (newTerms A (.owner f x) e) := by
      simp [newParameter, he]
    simp only [Spot.terms, new_parameter_at hq, h2, Option.bind_eq_bind, Option.bind_some]
    exact congrArg some (new_val hA h0)
  | predicate f x c =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, e, he, h⟩ := h
    obtain rfl := Option.some.inj h
    have h2 : (newParameter A f x q).predicates.val[c]? = some (newPredicate A f x c e) :=
      each_get he
    simp only [Spot.terms, new_parameter_at hq, h2, Option.bind_eq_bind, Option.bind_some]
    exact congrArg some (new_val hA h0)
  | result f r =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, y, hy, h⟩ := h
    obtain rfl := Option.some.inj h
    have h2 : (newDefinition A f d).outlets.val[r]? = some (newOutlet A f r y) := each_get hy
    simp only [Spot.terms, new_def hd, h2, Option.bind_eq_bind, Option.bind_some]
    exact congrArg some (new_val hA h0)
  | provider f r =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, y, hy, h⟩ := h
    obtain rfl := Option.some.inj h
    have h2 : (newDefinition A f d).providers.val[r]? = some (newProvider A f r y) := each_get hy
    simp only [Spot.terms, new_def hd, h2, Option.bind_eq_bind, Option.bind_some]
    exact congrArg some (new_val hA h0)
  | scale f r =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, y, hy, h⟩ := h
    obtain rfl := Option.some.inj h
    have h2 : (newDefinition A f d).scales.val[r]? = some (newScale A f r y) := each_get hy
    simp only [Spot.terms, new_def hd, h2, Option.bind_eq_bind, Option.bind_some]
    exact congrArg some (new_val hA h0)
  | literal f r =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, y, hy, h⟩ := h
    obtain rfl := Option.some.inj h
    have h2 : (newDefinition A f d).literals.val[r]? = some (newLiteral A f r y) := each_get hy
    simp only [Spot.terms, new_def hd, h2, Option.bind_eq_bind, Option.bind_some]
    exact congrArg some (new_val hA h0)
  | root g =>
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, h⟩ := h
    obtain rfl := Option.some.inj h
    have h2 : (newTree A t).implicits.val[g]? = some (newImplicit A g y) := each_get hy
    simp only [Spot.terms, h2, Option.bind_eq_bind, Option.bind_some]
    exact congrArg some (new_val hA h0)

theorem old_terms (hA : Chosen t A) {s : Spot} {us : List ir.tree.Term}
    (h : s.terms (newTree A t) = some us) : ∃ ts, s.terms t = some ts ∧ us = (A s).terms := by
  have hr := same_spots (new_tree hA) s
  rw [h] at hr
  cases hs : s.terms t with
  | none => rw [hs] at hr; cases hr
  | some ts =>
    rw [new_terms hA hs] at h
    exact ⟨ts, rfl, (Option.some.inj h).symm⟩

theorem new_count (s : Spot) : (s.site (newTree A t)).count = (s.site t).count := by
  cases h : s.definition with
  | none => rw [site_root h, site_root h]
  | some f =>
    cases hd : t.definitions.val[f]? with
    | none =>
      have : (newTree A t).definitions.val[f]? = none := by
        simp [newTree, each_val, hd]
      simp [Spot.site, h, hd, this]
    | some d =>
      rw [site_of h hd, site_of h (new_def hd)]
      simp [siteOf, newDefinition, each_val]

/-- The variables of a spot of the tree. -/
theorem new_binders {s : Spot} {ts : List ir.tree.Term} (h : s.terms t = some ts)
    (hb : s.isBody = false → (A s).types = s.binderTypes t)
    (hm : s.isBody = true → (A s).types.length ≤ Usize.max) :
    s.binderTypes (newTree A t) = (A s).types := by
  cases s with
  | body f b =>
    obtain ⟨d, y, hd, hy, rfl⟩ := body_spot h
    have h2 : (newDefinition A f d).bodies.val[b]? = some (newBody A f b y) := each_get hy
    simp only [Spot.binderTypes, new_def hd, h2, Option.bind_eq_bind, Option.bind_some,
      Option.getD_some]
    exact fit_val (hm rfl)
  | predicate f x c =>
    rw [hb rfl]
    simp only [Spot.terms, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, -⟩ := h
    simp [Spot.binderTypes, new_parameter_at hq, hq, newParameter]
  | _ => rw [hb rfl]; rfl

/-! ## The tree is typed -/

theorem spot_moved {site site' : TreeSite} {ts : List ir.tree.Term} {I : SpotInfo}
    (h : SpotTyped P S site ts I) (hc : site'.count = site.count)
    (hm : ∀ f parts T, Composes site f parts T → Composes site' f parts T) :
    SpotTyped P S site' ts I := by
  refine ⟨h.length, fun i x info hx hi => ?_⟩
  have hn := h.node i x info hx hi
  refine ⟨hm _ _ _ hn.composes, ?_, ?_, hn.arranged, ?_, hn.askedFormed, hn.bodyFormed,
    hn.project, hn.layers, hn.binder⟩
  · rw [hc]
    exact hn.rule
  · rw [hc]
    exact hn.formed
  · rw [hc]
    exact hn.asked

theorem demand_moved {s : Spot} {h : Hyp} (hd : Demand t P S R s h) :
    Demand (newTree A t) P S R s h := by
  cases hd with
  | default h1 h2 h3 h4 => exact .default h1 h2 h3 h4
  | owner h1 h2 h3 h4 h5 h6 h7 h8 => exact .owner h1 h2 h3 h4 h5 h6 h7 h8
  | predicate h1 h2 h3 => exact .predicate h1 h2 h3
  | result h1 h2 => exact .result h1 h2
  | provider h1 h2 h3 => exact .provider h1 h2 h3
  | @scale f i d s xs e L h1 h2 h3 h4 h5 =>
    exact .scale (d := newDefinition A f d) (s := newScale A f i s) (new_def h1) (each_get h2) h3 h4
      h5
  | root h1 h2 => exact .root h1 h2

theorem typed_tree (hA : AllNoted t P S R K W A) :
    SameTree t (newTree A t) ∧ TypedTree (newTree A t) P S R fun s => (A s).info := by
  have hc : Chosen t A := by
    intro s ts hs
    cases hl : s.isLiteral with
    | false => exact (hA.ok s hl ts hs).1.same
    | true =>
      cases s with
      | literal f k => exact (hA.literal f k ts hs).same
      | _ => cases hl
  have hsame := new_tree hc
  -- No application and no operator is in a literal argument.
  have plain : ∀ {s : Spot} {ts : List ir.tree.Term} {i : Nat} {x : ir.tree.Term},
      s.isLiteral = true → s.terms t = some ts → (A s).terms[i]? = some x →
      (∀ a, x.form ≠ .Apply a) ∧ bodyOf x.form = none := by
    intro s ts i x hl hs hx
    cases s with
    | literal f k =>
      have h := hA.literal f k ts hs
      obtain ⟨y, hy, hyx⟩ := pair_right h.same hx
      obtain ⟨h1, h2⟩ := h.plain y (List.mem_of_getElem? hy)
      exact ⟨fun a ha => h1 a ((same_apply hyx).mpr ha), by rw [← same_body hyx]; exact h2⟩
    | _ => cases hl
  refine ⟨hsame, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s us hs
    obtain ⟨ts, hts, rfl⟩ := old_terms hc hs
    refine spot_moved ?_ (new_count s) fun f parts T h => same_composes hsame s .same h
    cases hl : s.isLiteral with
    | false => exact (hA.ok s hl ts hts).1.typed
    | true =>
      cases s with
      | literal f k => exact (hA.literal f k ts hts).typed
      | _ => cases hl
  · intro s us hs
    obtain ⟨ts, hts, rfl⟩ := old_terms hc hs
    cases hl : s.isLiteral with
    | false =>
      obtain ⟨hN, hout, -⟩ := hA.ok s hl ts hts
      refine ⟨hN.definition, hN.body, ?_, hN.reader⟩
      rw [new_count, new_binders hts (fun hb => (hout hb).2.1) fun _ => ?_]
      · exact hN.types
      · have := congrArg List.length hN.types
        simp only [capScope, List.length_map] at this
        rw [← this]
        exact hN.fine.count
    | true =>
      cases s with
      | literal f k =>
        have h := hA.literal f k ts hts
        obtain ⟨L, hL⟩ := h.scope
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [Note.info, hL]; rfl
        · simp only [Note.info, hL]; rfl
        · simp only [Note.info, hL]; rfl
        · simp only [Note.info, hL]
          exact ⟨_, rfl, rfl, fun _ => rfl⟩
      | _ => cases hl
  · intro s us hs hb
    obtain ⟨ts, hts, rfl⟩ := old_terms hc hs
    cases hl : s.isLiteral with
    | false => exact ((hA.ok s hl ts hts).2.1 hb).1
    | true =>
      cases s with
      | literal f k => exact (hA.literal f k ts hts).heights
      | _ => cases hl
  · intro s us hs hb hl
    obtain ⟨ts, hts, rfl⟩ := old_terms hc hs
    obtain ⟨-, -, h, hd, hm⟩ := (hA.ok s hl ts hts).2.1 hb
    refine ⟨h, demand_moved hd, ?_⟩
    rw [new_count]
    exact hm
  · intro s us i x info f b vs hs hx hi hd hb hv
    obtain ⟨ts, hts, rfl⟩ := old_terms hc hs
    obtain ⟨ws, hws, rfl⟩ := old_terms hc hv
    cases hl : s.isLiteral with
    | true =>
      have := (plain hl hts hx).2
      rw [hb] at this
      cases this
    | false =>
      obtain ⟨y, hy, hyx⟩ := pair_right (hc s ts hts) hx
      obtain ⟨-, -, h⟩ := hA.ok (.body f b) rfl ws hws
      exact body_typed (h f b rfl s ts i y info hd hl hts hy ((same_body hyx).trans hb) hi) rfl rfl
        (new_count s)
  · intro s us i x info hs hx hi a ha y hy k hk
    obtain ⟨ts, hts, rfl⟩ := old_terms hc hs
    cases hl : s.isLiteral with
    | true => exact absurd ha ((plain hl hts hx).1 a)
    | false =>
      obtain ⟨hN, -, -⟩ := hA.ok s hl ts hts
      obtain ⟨u, hu, hp, vs, hvs, huse⟩ := literal_use hN hx hi ha hy hk
      obtain ⟨z, l, hz, hl', hall⟩ := (hA.literal _ _ vs hvs).fits
      obtain ⟨h1, h2, h3⟩ := hall u huse
      refine ⟨u, hu, hp, _, z, l, new_terms hc hvs, hz, hl', h1, h2, ?_⟩
      rw [new_count]
      exact h3

theorem annotated (hP : TreeProgram t P) (hS : TreeSignature t S)
    (hT : Meaning.TypedWith P S (some R)) (hf : Fine P S K W)
    (hw : (programTerms t).length ≤ W) : ∃ t' A, SameTree t t' ∧ TypedTree t' P S R A := by
  obtain ⟨A, hA⟩ := every_noted hP hS hT hf hw
  exact ⟨_, _, typed_tree hA⟩

end Lemma.Proofs.ValidAnnotate
