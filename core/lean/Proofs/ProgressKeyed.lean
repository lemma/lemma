module
public import Proofs.ProgressBase
public import Proofs.TypeSound.F_Keyed

/-! Progress (theorem 2): the keyed operations `unique`, `index` and `lookup` have a step whose reads
are below the place. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace ProgressKeyed

open FKeyed

variable {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

/-! ## `keyedOut` has a value on rows that parse -/

theorem conflictPairs_ne : ∀ rows : List (Instance × List Value), ¬ Distinct rows →
    conflictPairs rows ≠ [] := by
  intro rows
  induction rows with
  | nil => intro h; exact absurd List.Pairwise.nil h
  | cons r rest ih =>
    intro h
    unfold Distinct at h
    rw [List.pairwise_cons] at h
    by_cases hc : ∃ s ∈ rest, Conflict r.2 s.2
    · obtain ⟨s, hs, hcs⟩ := hc
      simp only [conflictPairs, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff,
        List.filter_eq_nil_iff, decide_eq_true_eq, not_and]
      intro h1
      exact absurd hcs (h1 s hs)
    · have hd : ¬ Distinct rest := by
        intro hd
        exact h ⟨fun s hs hcs => hc ⟨s, hs, hcs⟩, hd⟩
      have := ih hd
      simp only [conflictPairs, ne_eq, List.append_eq_nil_iff, not_and]
      intro _
      exact this

theorem keyedOut_isSome {c : Ctx} {Φ : Frame} {idx : Bool} {vs : List Value}
    {rows : List (Instance × List Value)} (h : c.prog.parseRows vs.length vs = some rows) :
    ∃ o, keyedOut c Φ idx vs = some o := by
  unfold keyedOut
  rw [h]
  simp only [Option.bind_some]
  by_cases h1 : emptyParts rows ≠ [] ∨ (idx = true ∧ ¬ Distinct rows)
  · simp only [h1, ↓reduceIte]
    unfold Ctx.raiseAll
    have hne : ((emptyParts rows).map Requirement.keyContainsValue ++
        (if idx = true then (conflictPairs rows).map fun p => Requirement.keysDistinct p.1 p.2
          else [])).map (fun r => (⟨c.subject Φ, r⟩ : Source)) ≠ [] := by
      rcases h1 with h1 | ⟨h1, h2⟩
      · intro hh
        simp only [List.map_eq_nil_iff, List.append_eq_nil_iff, List.map_eq_nil_iff] at hh
        exact h1 hh.1
      · intro hh
        simp only [List.map_eq_nil_iff, List.append_eq_nil_iff, h1, ↓reduceIte,
          List.map_eq_nil_iff] at hh
        exact conflictPairs_ne rows h2 hh.2
    have hd := dedup_ne_nil hne
    unfold violationOf
    simp only [hd, ↓reduceDIte]
    exact ⟨_, rfl⟩
  · simp only [h1, ↓reduceIte]
    split_ifs <;> exact ⟨_, rfl⟩

/-! ## The places of the key of an instance -/

theorem mapM_member_places {D : Definition} {j : Instance} {ps : List KeyPart}
    {g : MemberDecl → Option KeyPart} :
    ∀ (labels : List Nat),
      labels.mapM (fun l => (D.member l).bind g) = some ps →
      ∃ places, labels.mapM (fun l => (D.member l).map fun m => (⟨j.frame l, m.expr⟩ : Place)) =
        some places := by
  intro labels
  induction labels generalizing ps with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons l ls ih =>
    intro h
    cases hm : D.member l with
    | none => simp [hm] at h
    | some m =>
      simp only [List.mapM_cons, hm, Option.bind_some] at h
      cases hk : g m with
      | none => rw [hk] at h; simp at h
      | some kp =>
        cases hr : ls.mapM (fun l => (D.member l).bind g) with
        | none => rw [hk, hr] at h; simp at h
        | some ks =>
          obtain ⟨pl, hpl⟩ := ih hr
          exact ⟨⟨j.frame l, m.expr⟩ :: pl, by simp [List.mapM_cons, hm, hpl]⟩

theorem mapM_member_mem {D : Definition} {j : Instance} :
    ∀ (labels : List Nat) (places : List Place),
      labels.mapM (fun l => (D.member l).map fun m => (⟨j.frame l, m.expr⟩ : Place)) =
        some places → ∀ p ∈ places, ∃ (l : Nat) (m : MemberDecl),
          D.member l = some m ∧ p = ⟨j.frame l, m.expr⟩ := by
  intro labels
  induction labels with
  | nil =>
    intro places h p hp
    simp at h
    subst h
    simp at hp
  | cons l ls ih =>
    intro places h p hp
    cases hm : D.member l with
    | none => simp [hm] at h
    | some m =>
      simp only [List.mapM_cons, hm, Option.map_some] at h
      cases hr : ls.mapM (fun l => (D.member l).map fun m => (⟨j.frame l, m.expr⟩ : Place)) with
      | none => rw [hr] at h; simp at h
      | some pl =>
        rw [hr] at h
        simp at h
        subst h
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨l, m, hm, rfl⟩
        · exact ih pl hr p hp

/-- The places of the key of an instance that is typed and whose definition has the key parts `ps`:
they exist, and are framed. -/
theorem keyPlaces_exists (hS : Setup c A L) {j : Instance} (hj : InstTy c.prog A j)
    {D : Definition} (hD : c.prog.definitions[j.definition]? = some D) {ps : List KeyPart}
    (hkp : D.keyParts = some ps) :
    ∃ places, keyPlaces c.prog j = some places ∧ ∀ p ∈ places, FramedG c A p := by
  unfold Definition.keyParts at hkp
  obtain ⟨places, hpl⟩ := mapM_member_places (j := j) _ hkp
  refine ⟨places, by simp [keyPlaces, hD, hpl], ?_⟩
  intro p hp
  obtain ⟨l, m, hm, rfl⟩ := mapM_member_mem _ places hpl p hp
  have hmem := List.mem_of_find?_eq_some hm
  have hok := (hS.planned.haccepted.htyped.2.2 _ D hD).2.1 m hmem
  exact FramedG.of_typed ⟨j.definition, ⟨j.definition, []⟩, _, [],
    (infra.frameOfInstance c.prog A j hj).1 l, Occ.member hD hmem, _, hok.2.2.2.1⟩

theorem inst_of_valTy {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {E : Elem} {n : Nat}
    {s : Finset Nat} (h : ValTy P A Φ v (.elem E) n) (hs : E.instDefs = some s) :
    ∃ j, v = .inst j := by
  cases E <;> simp [Elem.instDefs] at hs
  all_goals
    cases h with
    | scalar h => exact absurd h (by cases v <;> simp [Value.OfElem])
    | _ => exact ⟨_, rfl⟩

/-! ## The elements of the list of `unique` and `index` -/

theorem keys_exists (E : PEnv c A L Lower Fr Inv π M) {Φ : Frame} {e l : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (he : e = .unique l ∨ e = .index l) {v : Value} {ts : List Thunk}
    (hlm : M ⟨Φ, l⟩ = some (.val v)) (hv : ValOk c A Φ d Γ ns l v) (hva : v.asList? = some ts)
    {Es : Elem} {s : Finset Nat} {ps : List KeyPart} (hs : Es.instDefs = some s)
    (hk : KeyParts c.prog s ps)
    (hts : ∀ t ∈ ts, ThunkTy c.prog A Φ t (.elem Es) 0) :
    ∀ ts' : List Thunk, (∀ t ∈ ts', t ∈ ts) →
      ∃ rs os, Keys c M ts' rs os ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  subst hπ
  have hsnd : SoundIn c A M := OkO.sound fun π' o ho => (E.memo.2 π' o ho).2
  intro ts'
  induction ts' with
  | nil => intro _; exact ⟨[], [], Keys.nil, by simp⟩
  | cons t rest ih =>
    intro hsub
    obtain ⟨rs2, os2, hK, hL2⟩ := ih fun t' ht' => hsub t' (List.mem_cons_of_mem _ ht')
    have htm : t ∈ ts := hsub t (by simp)
    have hth := hts t htm
    -- the thunk is forced
    obtain ⟨rt, o, hF, hrt⟩ : ∃ rt o, Forces M t rt o ∧ ∀ r ∈ rt, Lower r ⟨Φ, e⟩ ∧ Fr r := by
      cases t with
      | ready v' => exact ⟨[], .val v', Forces.ready, by simp⟩
      | pending e' Φ' =>
        have hlow : Lower ⟨Φ', e'⟩ ⟨Φ, e⟩ ∧ Fr ⟨Φ', e'⟩ :=
          E.spec.element Φ e l d Γ ns a T M E.inv E.minv v ts e' Φ' h (by rcases he with rfl | rfl <;> simp)
            E.memo hlm hv hva htm
        cases hth with
        | pending hf ho ht hl htr =>
          obtain ⟨o, ho', -⟩ := E.get (FramedG.of_typed ⟨_, _, _, _, hf, ho, _, ht⟩) hlow.2 hlow.1
          refine ⟨_, o, Forces.pending ho', ?_⟩
          intro r hr
          simp at hr
          subst hr
          exact hlow
    have hty := infra.forcesTyped c A M Φ t (.elem Es) 0 rt o hsnd hF hth
    cases o with
    | violation S hS' =>
      refine ⟨rt ++ rs2, _ :: os2, Keys.none hF (fun v h => by simp at h) hK, ?_⟩
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hrt r hr
      · exact hL2 r hr
    | val v' =>
      simp only [OutcomeTy] at hty
      obtain ⟨j, rfl⟩ := inst_of_valTy hty hs
      obtain ⟨hjT, hjd⟩ := valty_inst hty hs
      obtain ⟨D, hD, -, hkpD⟩ := hk.2 _ hjd
      obtain ⟨places, hpl, hfr⟩ := keyPlaces_exists E.setup hjT hD hkpD
      have hlow : ∀ p ∈ places, Lower p ⟨Φ, e⟩ ∧ Fr p := fun p hp =>
        E.spec.keyPlace Φ e l d Γ ns a T M E.inv E.minv v ts t rt j places p h
          (by rcases he with rfl | rfl <;> simp) E.memo hlm hv hva htm hF hjT hpl hp
      obtain ⟨oks, hG⟩ := gets_exists fun p hp => by
        obtain ⟨o, ho, -⟩ := E.get (hfr p hp) (hlow p hp).2 (hlow p hp).1
        exact ⟨o, ho⟩
      refine ⟨rt ++ places ++ rs2, _ :: (oks ++ os2), Keys.cons hF hpl hG hK, ?_⟩
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact hrt r hr
        · exact hlow r hr
      · exact hL2 r hr


theorem uniq_data {Φ : Frame} {e l : Expr} {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty}
    (h : At c A Φ e d Γ ns a T) (he : e = .unique l ∨ e = .index l) :
    ∃ (Es : Elem) (s : Finset Nat) (ps : List KeyPart), Typed c.prog Γ l (.list Es) ∧
      Es.instDefs = some s ∧ KeyParts c.prog s ps := by
  obtain ⟨T', -, hP⟩ := Typed.principal h.2.2
  rcases he with rfl | rfl
  · cases hP with
    | unique hl hs hk => exact ⟨_, _, _, hl, hs, hk⟩
  · cases hP with
    | index hl hs hk hw => exact ⟨_, _, _, hl, hs, hk⟩

theorem uniq_core (E : PEnv c A L Lower Fr Inv π M) {Φ : Frame} {e l : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (he : e = .unique l ∨ e = .index l) (idx : Bool) :
    (Lower ⟨Φ, l⟩ π ∧ Fr ⟨Φ, l⟩) ∧
    ((∃ o', M ⟨Φ, l⟩ = some o' ∧ o'.NoValue) ∨
      ∃ (v : Value) (ts : List Thunk) (rs : List Place) (os : List Outcome) (o : Outcome),
        M ⟨Φ, l⟩ = some (.val v) ∧ v.asList? = some ts ∧ Keys c M ts rs os ∧
        strict os (keyedOut c Φ idx) = some o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r) := by
  have hn : e.bodyOp? = none := by rcases he with rfl | rfl <;> rfl
  have hg : ¬ e.IsGiven := by rcases he with rfl | rfl <;> simp [Expr.IsGiven]
  have hp : l ∈ e.parts := by rcases he with rfl | rfl <;> simp [Expr.parts]
  have hna : ∀ f n args, e ≠ .apply f n args := by rintro f n args h'; rcases he with rfl | rfl <;> simp at h'
  have hlow : Lower ⟨Φ, l⟩ π ∧ Fr ⟨Φ, l⟩ := by subst hπ; exact E.spec.part Φ e l d Γ ns a T M E.inv E.minv h hn hg hna hp
  refine ⟨hlow, ?_⟩
  obtain ⟨Es, s, ps, hl, hs, hk⟩ := uniq_data h he
  obtain ⟨pa, Tp, hat⟩ := part_at E.setup h hn hg hp
  obtain ⟨o, ho, hty⟩ := E.part_get hπ h hn hg hna hp
  have hoc := hty pa _ hat.2.1 hl
  cases o with
  | violation S hS' => exact Or.inl ⟨_, ho, fun v h => by simp at h⟩
  | val v =>
    right
    have hva : ValTy c.prog A Φ v (.list Es) pa.length := hoc
    obtain ⟨ts, hts, -, hth⟩ := hva.asList
    have hv : ValOk c A Φ d Γ ns l v := fun al T' hocc ht' => hty al T' hocc ht'
    obtain ⟨rs, os, hK, hL⟩ := keys_exists E hπ h he ho hv hts hs hk hth ts (fun t ht => ht)
    have hsnd : SoundIn c A M := OkO.sound fun π' o ho => (E.memo.2 π' o ho).2
    have hex : ∃ o, strict os (keyedOut c Φ idx) = some o := by
      apply strict_exists
      intro vs hm
      obtain ⟨rows, hv', hlen, hall⟩ := keys_typed infra E.setup hsnd hs hk hth hK vs hm
      have hpr : c.prog.parseRows vs.length vs = some rows := by
        subst hv'
        exact parseRows_flat c.prog rows _ (length_flat rows) (fun r hr => (hall r hr).2.2.2)
      exact keyedOut_isSome hpr
    exact ⟨v, ts, rs, os, hex.choose, ho, hts, hK, hex.choose_spec, hL⟩


/-! ## `lookup` -/

theorem scOf_isSome {v : Value} {E : Elem} (hv : v.OfElem E)
    (hE : E = .boolean ∨ E = .number ∨ E = .text ∨ ∃ m, E = .measure m) :
    ∃ x, scOf v = some x := by
  rcases hE with rfl | rfl | rfl | ⟨m, rfl⟩
  · obtain ⟨b, rfl⟩ := ofElem_boolean.mp hv
    exact ⟨_, rfl⟩
  · obtain ⟨q, rfl, -⟩ := ofElem_number.mp hv
    exact ⟨_, rfl⟩
  · obtain ⟨s, rfl, -⟩ := ofElem_text.mp hv
    exact ⟨_, rfl⟩
  · obtain ⟨q, rfl, -⟩ := ofElem_measure.mp hv
    cases m <;> exact ⟨_, rfl⟩

theorem keyPart_elem (kp : KeyPart) :
    kp.elem = .boolean ∨ kp.elem = .number ∨ kp.elem = .text ∨ ∃ m, kp.elem = .measure m := by
  cases kp with
  | plain h => cases h <;> simp [KeyPart.elem, Part.elem]
  | range h => cases h <;> simp [KeyPart.elem, Part.elem]

theorem mapM_scOf_exists {Φ : Frame} {out : Expr → Outcome} :
    ∀ (ks : List Expr) (ps : List KeyPart), ks.length = ps.length →
      (∀ p ∈ ks.zip ps, ∃ n, OutcomeTy c.prog A Φ (.elem p.2.elem) n (out p.1)) →
      ∀ vs, (ks.map out).mapM Outcome.value? = some vs → ∃ r, vs.mapM scOf = some r := by
  intro ks
  induction ks with
  | nil =>
    intro ps _ _ vs hm
    simp at hm
    subst hm
    exact ⟨[], rfl⟩
  | cons k ks ih =>
    intro ps hl hty vs hm
    cases ps with
    | nil => simp at hl
    | cons kp ps =>
      simp only [List.map_cons, List.mapM_cons] at hm
      cases ho : out k with
      | violation S hS' => rw [ho] at hm; simp [Outcome.value?] at hm
      | val w =>
        rw [ho] at hm
        simp only [Outcome.value?] at hm
        cases hr : (ks.map out).mapM Outcome.value? with
        | none => rw [hr] at hm; simp at hm
        | some vs' =>
          rw [hr] at hm
          simp at hm
          subst hm
          obtain ⟨n, hn⟩ := hty (k, kp) (by simp)
          rw [ho] at hn
          have hw : w.OfElem kp.elem := by
            have hE : (∀ s, kp.elem ≠ .inst s) ∧ ∀ d, kp.elem ≠ .row d := by
              rcases keyPart_elem kp with h | h | h | ⟨m, h⟩ <;> rw [h] <;> simp
            exact ValTy.ofElem hn hE
          obtain ⟨x, hx⟩ := scOf_isSome hw (keyPart_elem kp)
          obtain ⟨r, hr'⟩ := ih ps (by simpa using hl)
            (fun p hp => hty p (List.mem_cons_of_mem _ hp)) vs' hr
          exact ⟨x :: r, by simp [List.mapM_cons, hx, hr']⟩

theorem lookup_ex (E : PEnv c A L Lower Fr Inv π M) {Φ : Frame} {t : Expr} {ks : List Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, .lookup t ks⟩)
    (h : At c A Φ (.lookup t ks) d Γ ns a T) :
    ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  subst hπ
  have hπ : (⟨Φ, .lookup t ks⟩ : Place) = ⟨Φ, .lookup t ks⟩ := rfl
  have hn : (Expr.lookup t ks).bodyOp? = none := rfl
  have hg : ¬ (Expr.lookup t ks).IsGiven := by simp [Expr.IsGiven]
  obtain ⟨T', -, hP⟩ := Typed.principal h.2.2
  cases hP with
  | @lookup _ _ s ps ht hl hk hw =>
    obtain ⟨out, hout⟩ := E.parts_out hπ h hn hg (fun f n args h => by simp at h)
    have hmem : ∀ p ∈ t :: ks, p ∈ (Expr.lookup t ks).parts := fun p hp => by simpa [Expr.parts] using hp
    have hgets : Gets M ((⟨Φ, t⟩ : Place) :: ks.map fun e => ⟨Φ, e⟩) ((t :: ks).map out) :=
      gets_map (fun p hp => (hout p (hmem p hp)).1)
    have hex : ∃ o, strict ((t :: ks).map out) (lookupOut c Φ) = some o := by
      apply strict_exists
      intro vs hm
      obtain ⟨pa, Tp, hat⟩ := part_at E.setup h hn hg (hmem t (by simp))
      have h0 := (hout t (hmem t (by simp))).2 pa _ hat.2.1 ht
      simp only [List.map_cons, List.mapM_cons] at hm
      cases ho : out t with
      | violation S hS' => rw [ho] at hm; simp [Outcome.value?] at hm
      | val v0 =>
        rw [ho] at hm h0
        simp only [Outcome.value?] at hm
        cases hr : (ks.map out).mapM Outcome.value? with
        | none => rw [hr] at hm; simp at hm
        | some vs' =>
          rw [hr] at hm
          simp at hm
          subst hm
          simp only [OutcomeTy] at h0
          cases h0 with
          | keyed _ _ _ _ _ _ =>
            obtain ⟨r, hr'⟩ := mapM_scOf_exists (c := c) (A := A) (Φ := Φ) (out := out) ks ps hl
              (fun p hp => by
                have hk' : p.1 ∈ ks := (List.of_mem_zip hp).1
                obtain ⟨pa', Tp', hat'⟩ := part_at E.setup h hn hg (hmem p.1 (List.mem_cons_of_mem _ hk'))
                exact ⟨_, (hout p.1 (hmem p.1 (List.mem_cons_of_mem _ hk'))).2 pa' _ hat'.2.1 (hk p hp)⟩)
              vs' hr
            simp only [lookupOut, hr', Option.map_some]
            exact ⟨_, rfl⟩
    obtain ⟨o, ho⟩ := hex
    refine ⟨_, o, Step.lookup hgets ho, ?_⟩
    intro r hr
    have hr' : r ∈ (t :: ks).map fun e => (⟨Φ, e⟩ : Place) := by simpa using hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr'
    exact E.spec.part Φ _ p d Γ ns a T M E.inv E.minv h hn hg (fun f n args h => by simp at h) (hmem p hp)

/-! ## The keyed operations -/

theorem stepEx_keyed (E : PEnv c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.keyed e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  have hπ' := hπ
  subst hπ
  cases e with
  | lookup t ks => exact lookup_ex E hπ' h
  | unique l =>
    obtain ⟨hlow, hc⟩ := uniq_core E hπ' h (Or.inl rfl) false
    rcases hc with ⟨o', hlm, hn⟩ | ⟨v, ts, rs, os, o, hlm, hva, hK, ho, hL⟩
    · exact ⟨_, o', Step.uniqueNone hlm hn, fun r hr => by simp at hr; subst hr; exact hlow⟩
    · refine ⟨_, o, Step.unique hlm hva hK ho, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hlow
      · exact hL r hr
  | index l =>
    obtain ⟨hlow, hc⟩ := uniq_core E hπ' h (Or.inr rfl) true
    rcases hc with ⟨o', hlm, hn⟩ | ⟨v, ts, rs, os, o, hlm, hva, hK, ho, hL⟩
    · exact ⟨_, o', Step.indexNone hlm hn, fun r hr => by simp at hr; subst hr; exact hlow⟩
    · refine ⟨_, o, Step.index hlm hva hK ho, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hlow
      · exact hL r hr
  | _ => exact hf.elim

end ProgressKeyed

end Lemma.Ir
