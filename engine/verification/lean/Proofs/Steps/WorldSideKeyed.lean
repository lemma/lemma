module
public import Proofs.Steps.WorldSide
public import Proofs.Steps.PinnedKeyed

/-! For a memo of typed values
(`MemoTyW`, which the memos of witnesses have, `memoTyW_witnesses`).

- `side_lookupDistinct`: the table of a well-typed `lookup` is typed at a table type, so a table
  that a typed memo holds there has distinct rows (`ValTyW.keyed`); a key place is typed at a type of
  an element, so a typed memo holds no table there.
- `side_keyedRangeLast`: the elements of the list of a well-typed `unique` or `index` are instances
  of definitions with the same key parts, so in a typed memo the values of their key places are of
  these parts, of which only the last may be a range.
- `total_keyed`: over a typed memo with an outcome at every place, `unique` and `index` have a
  step. -/

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open Classical Lemma.Link

variable {w : World} {A : Annotations}

/-- A table is of no type of an element. -/
theorem keyed_not_elem {P : Program} {Φ : Frame} {rows : List (Instance × List Value)} {E : Elem}
    (h : ValTyW P A Φ (.keyed rows) (.elem E)) : False := by
  cases h with
  | scalar h => cases E <;> simp [Value.OfElem] at h

/-- **`StepSide.lookupDistinct`** for a typed memo: the tables that the rule of a well-typed
`lookup` reads have distinct rows. -/
theorem side_lookupDistinct (H : Hyp w A) {M : Memo} (hM : MemoTyW w.ctx.prog A M) {Φ : Frame}
    {xt : Expr} {xks : List Expr} {d : Nat} {Γ : Scope} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, .lookup xt xks⟩ d Γ a) :
    ∀ π' ∈ (⟨Φ, xt⟩ :: xks.map fun e => (⟨Φ, e⟩ : Place)), ∀ rows,
      M π' = some (.val (.keyed rows)) → Distinct rows := by
  intro π' hπ' rows hm
  obtain ⟨T0, hT0⟩ := typedP_of H hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | @lookup _ _ s ps ht hl hk _ =>
  rcases List.mem_cons.mp hπ' with rfl | hπ'
  · have hv := part_valTyW H hM hP rfl (by simp [Expr.IsGiven])
      (by simp [Expr.parts]) hm ht
    cases hv with
    | keyed hd => exact hd
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hπ'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hip : i < ps.length := by omega
    have hz : (xks[i], ps[i]) ∈ xks.zip ps := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp; omega, by simp⟩
    have hv := part_valTyW H hM hP rfl (by simp [Expr.IsGiven])
      (by simp [Expr.parts]) hm (hk _ hz)
    exact (keyed_not_elem hv).elim

/-- What an element of a list of a type is forced to in a typed memo has the type. -/
theorem forces_valTyW {M : Memo} (hM : MemoTyW w.ctx.prog A M) {Φ : Frame} {t : Thunk} {E : Elem}
    {rt : List Place} {v : Value} (hf : Forces M t rt (.val v))
    (ht : ThunkTyW w.ctx.prog A Φ t (.elem E)) : ValTyW w.ctx.prog A Φ v (.elem E) := by
  cases hf with
  | ready => cases ht with | ready h => exact h
  | pending h =>
    obtain ⟨d', Γ', a', T', hP, hT, htr⟩ := pending_inv ht
    exact valTyW_transport (hM _ _ h d' Γ' a' hP T' hT) htr

/-- The values that the places of a key read are of the parts of the key. -/
theorem gets_partOk {M : Memo} {pl : List Place} {oks : List Outcome} (hg : Gets M pl oks) :
    ∀ {ps : List KeyPart} {ks : List Value},
      List.Forall₂ (fun p kp => ∀ x, M p = some (.val x) → KeyPartOk x kp) pl ps →
      oks.mapM Outcome.value? = some ks → List.Forall₂ KeyPartOk ks ps := by
  induction hg with
  | nil =>
    intro ps ks hF hm
    cases hF
    simp at hm
    subst hm
    exact .nil
  | @cons p pl o os h hr ih =>
    intro ps ks hF hm
    cases hF with
    | cons h1 h2 =>
      cases o with
      | violation => simp [Outcome.value?] at hm
      | val v =>
        simp only [List.mapM_cons, Outcome.value?] at hm
        cases hB : os.mapM Outcome.value? with
        | none => rw [hB] at hm; simp at hm
        | some ks' =>
          rw [hB] at hm
          simp at hm
          subst hm
          exact .cons (h1 v h) (ih h2 hB)

/-- The values that the keys of well-typed elements read in a typed memo, when all are values, are
the flat rows of keys of the parts of their definitions. -/
theorem keys_partsW (H : Hyp w A) {M : Memo} (hM : MemoTyW w.ctx.prog A M) {Φ : Frame} {E : Elem}
    {s : Finset Nat} {ps : List KeyPart} (hs : E.instDefs = some s)
    (hk : KeyParts w.ctx.prog s ps) {ts : List Thunk} {rs : List Place} {os : List Outcome}
    (hts : ∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem E)) (h : Keys w.ctx M ts rs os) :
    ∀ vs, os.mapM Outcome.value? = some vs → ∃ rows : List (Instance × List Value),
        vs = FKeyed.flat rows ∧ ∀ r ∈ rows, r.1.definition ∈ s ∧ List.Forall₂ KeyPartOk r.2 ps ∧
          w.ctx.prog.keyLen r.1.definition = some r.2.length := by
  induction h with
  | nil =>
    intro vs hm
    simp at hm
    subst hm
    exact ⟨[], rfl, by simp⟩
  | @cons t rest j pl rt rr oks os hf hp hkp hr ih =>
    have ih2 := ih fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')
    obtain ⟨hj, hds⟩ := inst_fact (forces_valTyW hM hf (hts t (by simp)))
    have hjs := hds s hs
    obtain ⟨D, hD, -, hkpD⟩ := hk.2 _ hjs
    have hF := FKeyed.keyPlaces_forall₂ hD (fun p kp => ∀ x, M p = some (.val x) → KeyPartOk x kp)
      (fun _ _ _ _ hm hty hkp x hx => keyMember_partOk H hj hD hm hty hkp (hM _ x hx)) hkpD hp
    intro vs hm
    simp only [List.mapM_cons, Outcome.value?, List.mapM_append] at hm
    cases hA : oks.mapM Outcome.value? with
    | none => rw [hA] at hm; simp at hm
    | some ks =>
      cases hB : os.mapM Outcome.value? with
      | none => rw [hA, hB] at hm; simp at hm
      | some vs' =>
        rw [hA, hB] at hm
        simp at hm
        subst hm
        obtain ⟨rows, hrows, hall⟩ := ih2 vs' hB
        have hko : List.Forall₂ KeyPartOk ks ps := gets_partOk hkp hF hA
        refine ⟨(j, ks) :: rows, by simp [FKeyed.flat, hrows], ?_⟩
        intro r hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact ⟨hjs, hko, by rw [FKeyed.keyLen_eq hk hjs, hko.length_eq]⟩
        · exact hall r hr'
  | @none t rest o rt rr os hf hn hr ih =>
    intro vs hm
    cases o with
    | val v => exact (hn v rfl).elim
    | violation => simp [Outcome.value?] at hm

/-- The list of a well-typed `unique` or `index` is of instances of definitions with key parts, and
its elements in a typed memo are. -/
theorem keyed_operandW (H : Hyp w A) {M : Memo} (hM : MemoTyW w.ctx.prog A M) {Φ : Frame}
    {x le : Expr} (hx : x = .unique le ∨ x = .index le) {d : Nat} {Γ : Scope} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ a) :
    ∃ E s ps, E.instDefs = some s ∧ KeyParts w.ctx.prog s ps ∧
      ∀ v, M ⟨Φ, le⟩ = some (.val v) → ∃ ts, v.asList? = some ts ∧
        ∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem E) := by
  obtain ⟨T0, hT0⟩ := typedP_of H hP (by rcases hx with rfl | rfl <;> simp [Expr.IsSizeOf])
  obtain ⟨E, s, ps, hlT, hs, hk⟩ : ∃ E s ps, Typed w.ctx.prog Γ le (.list E) ∧
      E.instDefs = some s ∧ KeyParts w.ctx.prog s ps := by
    rcases hx with rfl | rfl
    · cases hT0 with | unique hl hs hk => exact ⟨_, _, _, hl, hs, hk⟩
    · cases hT0 with | index hl hs hk _ => exact ⟨_, _, _, hl, hs, hk⟩
  refine ⟨E, s, ps, hs, hk, fun v hm => ?_⟩
  have hv := part_valTyW H hM hP (p := le) (by rcases hx with rfl | rfl <;> rfl)
    (by rcases hx with rfl | rfl <;> simp [Expr.IsGiven])
    (by rcases hx with rfl | rfl <;> simp [Expr.parts]) hm hlT
  obtain ⟨ts, hts⟩ : ∃ ts, v.asList? = some ts := by cases hv <;> exact ⟨_, rfl⟩
  exact ⟨ts, hts, valTyW_elems hv hts⟩

/-- **`StepSide.keyedRangeLast`** for a typed memo. -/
theorem side_keyedRangeLast (H : Hyp w A) {M : Memo} (hM : MemoTyW w.ctx.prog A M) {Φ : Frame}
    {x le : Expr} (hx : x = .unique le ∨ x = .index le) {d : Nat} {Γ : Scope} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ a) :
    ∀ (v : Value) (ts : List Thunk) (rs : List Place) (os : List Outcome) (xs : List Value),
      M ⟨Φ, le⟩ = some (.val v) → v.asList? = some ts → Keys w.ctx M ts rs os →
      os.mapM Outcome.value? = some xs →
      ∀ rl, w.ctx.prog.parseRows xs.length xs = some rl →
        ∀ r ∈ rl, Lemma.Link.KeyRangeLast r.2 := by
  intro v ts rs os xs hm hv hK hxs rl hp r hr
  obtain ⟨E, s, ps, hs, hk, hop⟩ := keyed_operandW H hM hx hP
  obtain ⟨ts', hts', hts⟩ := hop v hm
  obtain rfl : ts' = ts := Option.some.inj (hts'.symm.trans hv)
  obtain ⟨rows, rfl, hall⟩ := keys_partsW H hM hs hk hts hK xs hxs
  have hp' := FKeyed.parseRows_flat w.ctx.prog rows _ (FKeyed.length_flat rows)
    fun r hr => (hall r hr).2.2
  rw [hp] at hp'
  cases hp'
  obtain ⟨hdef, hparts, -⟩ := hall r hr
  obtain ⟨D, hD, hne, hkD⟩ := hk.2 _ hdef
  obtain ⟨ps', hps', hlast⟩ := (H.setup.planned.htyped.2.2 _ D hD).1.2.2.2.2.2 hne
  rw [hkD] at hps'
  cases hps'
  exact Lemma.Link.Lists.kd_rangeLast_of_parts hparts hlast

/-- A value of a type of an element of instances is an instance. -/
theorem valTyW_inst_of {P : Program} {Φ : Frame} {v : Value} {E : Elem} {s : Finset Nat}
    (h : ValTyW P A Φ v (.elem E)) (hs : E.instDefs = some s) : ∃ j, v = .inst j := by
  cases E <;> simp [Elem.instDefs] at hs
  all_goals
    cases h with
    | scalar h => exact absurd h (by cases v <;> simp [Value.OfElem])
    | _ => exact ⟨_, rfl⟩

/-- The key places of an instance of a definition with key parts exist. -/
theorem keyPlaces_some {P : Program} {j : Instance} {D : Definition}
    (hD : P.definitions[j.definition]? = some D) {ps : List KeyPart} (hkp : D.keyParts = some ps) :
    ∃ qs, keyPlaces P j = some qs := by
  unfold Definition.keyParts at hkp
  obtain ⟨places, hpl⟩ := ProgressKeyed.mapM_member_places (j := j) _ hkp
  exact ⟨places, by simp [keyPlaces, hD, hpl]⟩

/-- A typed memo that has an outcome at every place has the keys of well-typed elements. -/
theorem keys_existW {M : Memo} (htot : ∀ ρ, ∃ o, M ρ = some o)
    (hM : MemoTyW w.ctx.prog A M) {Φ : Frame} {E : Elem} {s : Finset Nat} {ps : List KeyPart}
    (hs : E.instDefs = some s) (hk : KeyParts w.ctx.prog s ps) :
    ∀ {ts : List Thunk}, (∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem E)) →
      ∃ rs os, Keys w.ctx M ts rs os
  | [], _ => ⟨[], [], .nil⟩
  | t :: rest, hts => by
    obtain ⟨rr, os, hK⟩ := keys_existW htot hM hs hk fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')
    obtain ⟨rt, o, hF⟩ : ∃ rt o, Forces M t rt o := by
      cases t with
      | ready v => exact ⟨_, _, .ready⟩
      | pending e Ψ => obtain ⟨o, ho⟩ := htot ⟨Ψ, e⟩; exact ⟨_, _, .pending ho⟩
    cases o with
    | violation => exact ⟨_, _, .none hF (fun _ h => by cases h) hK⟩
    | val v =>
      have hv := forces_valTyW hM hF (hts t (by simp))
      obtain ⟨j, rfl⟩ := valTyW_inst_of hv hs
      obtain ⟨D, hD, -, hkpD⟩ := hk.2 _ ((inst_fact hv).2 s hs)
      obtain ⟨qs, hq⟩ := keyPlaces_some hD hkpD
      obtain ⟨oks, hG⟩ := gets_exists (M := M) (ps := qs) fun p _ => htot p
      exact ⟨_, _, .cons hF hq hG hK⟩

/-- **`unique` and `index` have a step** over a typed memo that has an outcome at every place. -/
theorem total_keyed (H : Hyp w A) {M : Memo} (htot : ∀ ρ, ∃ o, M ρ = some o)
    (hM : MemoTyW w.ctx.prog A M) {Φ : Frame} {x le : Expr} (hx : x = .unique le ∨ x = .index le)
    {d : Nat} {Γ : Scope} {a : Ann} (hP : PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ a) :
    ∃ rs o, Step w.ctx M ⟨Φ, x⟩ rs o := by
  obtain ⟨E, s, ps, hs, hk, hop⟩ := keyed_operandW H hM hx hP
  obtain ⟨ol, hl⟩ := htot ⟨Φ, le⟩
  cases ol with
  | violation =>
    rcases hx with rfl | rfl
    · exact ⟨_, _, .uniqueNone hl (fun _ h => by cases h)⟩
    · exact ⟨_, _, .indexNone hl (fun _ h => by cases h)⟩
  | val v =>
    obtain ⟨ts, hv, hts⟩ := hop v hl
    obtain ⟨rs, os, hK⟩ := keys_existW htot hM hs hk hts
    have hex : ∀ b, ∃ o, strict os (keyedOut w.ctx Φ b) = some o := by
      intro b
      refine strict_exists fun vs hm => ?_
      obtain ⟨rows, rfl, hall⟩ := keys_partsW H hM hs hk hts hK vs hm
      exact ProgressKeyed.keyedOut_isSome (FKeyed.parseRows_flat _ rows _ (FKeyed.length_flat rows)
        fun r hr => (hall r hr).2.2)
    rcases hx with rfl | rfl
    · obtain ⟨o, ho⟩ := hex false
      exact ⟨_, _, .unique hl hv hK ho⟩
    · obtain ⟨o, ho⟩ := hex true
      exact ⟨_, _, .index hl hv hK ho⟩

end Lemma.Ir.QueryDepthW.TS
