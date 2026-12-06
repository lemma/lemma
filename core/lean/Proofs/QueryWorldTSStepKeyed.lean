module
public import Proofs.QueryWorldTSStepSeek

/-! Part TS of the finite world (`sim_plan.md` section F): the keyed forms `unique`, `index` and
`lookup` read well-typed places, and a value that is not rigid that they give has every type of
their expression. `RowsOK` is what the outcomes that `unique` and `index` read give the rows of a table,
for `Keys` (`keys_ok`) and for the world rule `keys` (`rowsOK_nil`, `rowsOK_cons`, `rowsOK_none`);
`keyedOut_ok` types the table. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace TS

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The rows of a table -/

/-- The outcomes that `unique` and `index` read are, when all values, the flat list of rows of
instances that elements of the list force to, each with as many key values as its definition has
members in its key. -/
def RowsOK (w : World) (A : Annotations) (Φ : Frame) (ts : List Thunk) (os : List Outcome) :
    Prop :=
  ∀ vs, os.mapM Outcome.value? = some vs → ∃ rows : List (Instance × List Value),
    vs = FKeyed.flat rows ∧ rows.length ≤ ts.length ∧ ∀ r ∈ rows,
      w.ctx.prog.keyLen r.1.definition = some r.2.length ∧
      ∀ E, (∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem E) 0) →
        InstTyW w.ctx.prog A r.1 ∧ ∀ s, E.instDefs = some s → r.1.definition ∈ s

theorem rowsOK_nil {Φ : Frame} : RowsOK w A Φ [] [] := by
  intro vs hm
  simp at hm
  subst hm
  exact ⟨[], rfl, by simp, by simp⟩

theorem rowsOK_cons {Φ : Frame} {t : Thunk} {rest : List Thunk} {j : Instance}
    {oks os : List Outcome}
    (hj : ∀ E, ThunkTyW w.ctx.prog A Φ t (.elem E) 0 →
      InstTyW w.ctx.prog A j ∧ ∀ s, E.instDefs = some s → j.definition ∈ s)
    (hk : w.ctx.prog.keyLen j.definition = some oks.length) (hr : RowsOK w A Φ rest os) :
    RowsOK w A Φ (t :: rest) (.val (.inst j) :: (oks ++ os)) := by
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
      obtain ⟨rows, hrows, hlen, hall⟩ := hr vs' hB
      refine ⟨(j, ks) :: rows, by simp [FKeyed.flat, hrows], by simpa using hlen, ?_⟩
      intro r hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · refine ⟨by rw [hk, FKeyed.mapM_length hA], fun E hts => hj E (hts t (by simp))⟩
      · obtain ⟨h1, h2⟩ := hall r hr'
        exact ⟨h1, fun E hts => h2 E (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht'))⟩

theorem rowsOK_none {Φ : Frame} {t : Thunk} {rest : List Thunk} {o : Outcome}
    {os : List Outcome} (hn : o.NoValue) : RowsOK w A Φ (t :: rest) (o :: os) := by
  intro vs hm
  simp only [List.mapM_cons, FKeyed.noValue_value? hn] at hm
  simp at hm

/-- An instance that a value of a type of an element is. -/
theorem inst_fact {Φ : Frame} {j : Instance} {E : Elem} {n : Nat}
    (h : ValTyW w.ctx.prog A Φ (.inst j) (.elem E) n) :
    InstTyW w.ctx.prog A j ∧ ∀ s, E.instDefs = some s → j.definition ∈ s := by
  obtain ⟨j', hj', hi, S, hS, hd⟩ := valTyW_elem_inst h (fun hr => Value.Rigid.ne_inst hr j rfl)
  cases hj'
  exact ⟨hi, fun s hs => by rw [hS] at hs; cases hs; exact hd⟩

theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h => by simp at h; subst h; simp
  | a :: l, r, h => by
    simp only [List.mapM_cons] at h
    cases hfa : f a with
    | none => rw [hfa] at h; simp at h
    | some b =>
      rw [hfa] at h
      cases hr : l.mapM f with
      | none => rw [hr] at h; simp at h
      | some r' =>
        rw [hr] at h
        simp at h
        subst h
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a, by simp, hfa⟩
        · obtain ⟨x, hx, hfx⟩ := mapM_mem hr y hy
          exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- The places of the key of an instance are places of its members. -/
theorem keyPlaces_mem {P : Program} {j : Instance} {ps : List Place}
    (hp : keyPlaces P j = some ps) {r : Place} (hr : r ∈ ps) :
    ∃ (D : Definition) (l : Nat) (m : MemberDecl), P.definitions[j.definition]? = some D ∧
      D.member l = some m ∧ r = ⟨j.frame l, m.expr⟩ := by
  unfold keyPlaces at hp
  obtain ⟨D, hD, hm⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨l, -, hl⟩ := mapM_mem hm r hr
  obtain ⟨m, hmm, rfl⟩ := Option.map_eq_some_iff.mp hl
  exact ⟨D, l, m, hD, hmm, rfl⟩

theorem keyPlaces_len {P : Program} {j : Instance} {ps : List Place}
    (hp : keyPlaces P j = some ps) : P.keyLen j.definition = some ps.length := by
  unfold keyPlaces at hp
  obtain ⟨D, hD, hm⟩ := Option.bind_eq_some_iff.mp hp
  simp [Program.keyLen, hD, FKeyed.mapM_length hm]

theorem gets_len {M : Memo} {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    os.length = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The places of the key of an instance of a well-typed instance are well typed. -/
theorem keyPlaces_placed (H : Hyp w A L) {j : Instance} (hj : InstTyW w.ctx.prog A j)
    {ps : List Place} (hp : keyPlaces w.ctx.prog j = some ps) {r : Place} (hr : r ∈ ps) :
    ∃ d' Γ' ns' a', PlaceTyW w.ctx.prog A r d' Γ' ns' a' := by
  obtain ⟨D, l, m, hD, hm, rfl⟩ := keyPlaces_mem hp hr
  exact ⟨_, _, _, _, (placed_member H hj hD hm).1⟩

/-- `Keys`: its reads are well typed when the elements are, and its outcomes are rows. -/
theorem keys_ok (H : Hyp w A L) {M : Memo} {ts : List Thunk} {rs : List Place}
    {os : List Outcome} (h : Keys w.ctx M ts rs os)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') (Φ : Frame) :
    RowsOK w A Φ ts os ∧ ∀ E, (∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem E) 0) →
      ∀ r ∈ rs, ∃ d' Γ' ns' a', PlaceTyW w.ctx.prog A r d' Γ' ns' a' := by
  induction h with
  | nil => exact ⟨rowsOK_nil, fun _ _ r hr' => by simp at hr'⟩
  | @cons t rest j ps rt rr oks os hf hp hk hrest ih =>
    have hrt : ∀ r ∈ rt, ∀ o', M r = some o' → OutOK w A r o' :=
      fun r h1 o' hM => hr r (by simp [h1]) o' hM
    have ih' := ih (fun r h1 o' hM => hr r (by simp [h1]) o' hM)
    have hj : ∀ E, ThunkTyW w.ctx.prog A Φ t (.elem E) 0 →
        InstTyW w.ctx.prog A j ∧ ∀ s, E.instDefs = some s → j.definition ∈ s :=
      fun E ht => inst_fact ((forces_ok hf hrt ht).2 _ rfl (fun hr' => Value.Rigid.ne_inst hr' j rfl))
    refine ⟨rowsOK_cons hj (by rw [keyPlaces_len hp, gets_len hk]) ih'.1, fun E hts r hr' => ?_⟩
    simp only [List.mem_append] at hr'
    rcases hr' with (hr' | hr') | hr'
    · obtain ⟨d', Γ', ns', a', -, hP, -⟩ := (forces_ok hf hrt (hts t (by simp))).1 r hr'
      exact ⟨d', Γ', ns', a', hP⟩
    · exact keyPlaces_placed H (hj E (hts t (by simp))).1 hp hr'
    · exact ih'.2 E (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) r hr'
  | @none t rest o rt rr os hf hn hrest ih =>
    have hrt : ∀ r ∈ rt, ∀ o', M r = some o' → OutOK w A r o' :=
      fun r h1 o' hM => hr r (by simp [h1]) o' hM
    have ih' := ih (fun r h1 o' hM => hr r (by simp [h1]) o' hM)
    refine ⟨rowsOK_none hn, fun E hts r hr' => ?_⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · obtain ⟨d', Γ', ns', a', -, hP, -⟩ := (forces_ok hf hrt (hts t (by simp))).1 r hr'
      exact ⟨d', Γ', ns', a', hP⟩
    · exact ih'.2 E (fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')) r hr'

/-! ## The table -/

theorem keyed_not_rigid (rows : List (Instance × List Value)) : ¬ (Value.keyed rows).Rigid := by
  intro h
  cases h with
  | scalar h => simp [view] at h

theorem elem_sub_instDefs {E : Elem} {s : Finset Nat} (h : E.instDefs = some s) :
    Elem.Sub E (.inst s) := by
  cases E with
  | inst s' => simp [Elem.instDefs] at h; subst h; exact Elem.Sub.refl _
  | row d =>
    simp [Elem.instDefs] at h
    subst h
    exact Elem.Sub.row (Finset.mem_singleton_self d)
  | _ => simp [Elem.instDefs] at h

/-- A value that is not rigid that `unique` or `index` gives from the outcomes it reads, which are
rows (`RowsOK`) of the elements of a list that its operand may be: a table of rows of the
definitions and the keys of the type of `index`, within its length. -/
theorem keyedOut_ok (H : Hyp w A L) {Φ : Frame} {x l : Expr} {b : Bool}
    (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true)) {v : Value}
    {ts : List Thunk} (hl : OutOK w A ⟨Φ, l⟩ (.val v)) (hva : v.asList? = some ts)
    {os : List Outcome} (hrow : RowsOK w A Φ ts os) {o : Outcome}
    (ho : strict os (keyedOut w.ctx Φ b) = some o) : OutOK w A ⟨Φ, x⟩ o := by
  refine outOK_of fun v' hv' hrig d Γ ns a hP T0 hT0 => ?_
  subst hv'
  rcases FKeyed.strict_cases ho with ⟨S, hS, hvio⟩ | ⟨vs, hm, hf⟩
  · cases hvio
  obtain ⟨rows, hrows, hcases⟩ := FKeyed.keyedOut_cases hf
  rcases hcases with ⟨S, hS, hvio⟩ | ⟨-, bb, hbb⟩ | ⟨hb, hd, hvk⟩
  · cases hvio
  · cases hbb
    exact (hrig (.scalar (by simp [view]))).elim
  · subst hb
    cases hvk
    rcases hx with ⟨-, hb⟩ | ⟨rfl, -⟩
    · cases hb
    obtain ⟨rows', hflat, hlen', hall⟩ := hrow vs hm
    have hp : w.ctx.prog.parseRows vs.length vs = some rows' := by
      subst hflat
      exact FKeyed.parseRows_flat w.ctx.prog rows' _ (FKeyed.length_flat rows')
        (fun r hr => (hall r hr).1)
    rw [hp] at hrows
    cases hrows
    cases hT0 with
    | index hlT hs hk hw =>
    obtain ⟨al, hap, hal⟩ := occ_one H hP.1 rfl rfl (by simp [Expr.IsGiven])
    have hla : al.length ≤ a.length := occ_self H hP.1 al hap
    obtain ⟨hlt, hts⟩ := seekOperand_elems hl hva ⟨hal, hP.2⟩ hlT
    refine ValTyW.keyed (by omega) hd (fun r hr => ((hall r hr).2 _ hts).1)
      (fun r hr => ((hall r hr).2 _ hts).2 _ hs) (fun r hr => ?_)
    have h1 := (hall r hr).1
    rw [FKeyed.keyLen_eq hk (((hall r hr).2 _ hts).2 _ hs)] at h1
    exact (Option.some.inj h1).symm

/-! ## The forms -/

/-- `unique` and `index`: the list, the reads of the keys of its elements; the list passes its
elements on to `index` only. -/
theorem uniqIndex_ok (H : Hyp w A L) {M : Memo} {Φ : Frame} {x l : Expr} {b : Bool}
    {rs : List Place} {o : Outcome} (hx : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (hcase : (rs = [⟨Φ, l⟩] ∧ o.NoValue) ∨ ∃ v ts rs' os, M ⟨Φ, l⟩ = some (.val v) ∧
      v.asList? = some ts ∧ Keys w.ctx M ts rs' os ∧ strict os (keyedOut w.ctx Φ b) = some o ∧
      rs = ⟨Φ, l⟩ :: rs')
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') :
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ ns a → ∀ r ∈ rs, ReadConcl w A ⟨Φ, x⟩ r Γ) ∧
    OutOK w A ⟨Φ, x⟩ o := by
  have hpe : x.parts = [l] := by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have hb0 : x.bodyOp? = none := by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have hg : ¬ x.IsGiven := by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Expr.IsGiven]
  have hfl : ∀ ρ, Place.Flows ⟨Φ, x⟩ ρ → ρ = ⟨Φ, l⟩ := by
    intro ρ h
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp [Place.Flows] at h
    · exact h
  -- the typings of the place: a list of elements of instance types
  have htyp : ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ ns a → ∃ E s, Typed w.ctx.prog Γ l (.list E) ∧
        E.instDefs = some s := by
    intro d Γ ns a hP
    obtain ⟨T, hT⟩ := infra.occTyped w.ctx A L d Γ ns _ a H.setup hP.1 (by
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Expr.IsSizeOf])
    obtain ⟨T0, -, hP0⟩ := Typed.principal hT
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · cases hP0 with
      | unique hl hs _ => exact ⟨_, _, hl, hs⟩
    · cases hP0 with
      | index hl hs _ _ => exact ⟨_, _, hl, hs⟩
  have hlc : ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ ns a → ReadConcl w A ⟨Φ, x⟩ ⟨Φ, l⟩ Γ := by
    intro d Γ ns a hP
    refine readConcl_part H hP hb0 hg (by rw [hpe]; simp) (fun hf T0 hT0 => ?_)
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp [Place.Flows] at hf
    · cases hT0 with
      | index hl hs _ _ =>
        exact ⟨_, hl, fun t ht => thunkTyW_sub ht (Ty.Sub.elem (elem_sub_instDefs hs))⟩
  have hother : ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, x⟩ d Γ ns a → ∀ r, (∃ d' Γ' ns' a',
        PlaceTyW w.ctx.prog A r d' Γ' ns' a') → ReadConcl w A ⟨Φ, x⟩ r Γ := by
    intro d Γ ns a hP r ⟨d', Γ', ns', a', hP'⟩
    refine ⟨fun _ => ⟨d', Γ', ns', a', hP'⟩, fun hf => ?_⟩
    obtain rfl := hfl r hf
    exact (hlc d Γ ns a hP).2 hf
  rcases hcase with ⟨rfl, hn⟩ | ⟨v, ts, rs', os, hm, hva, hk, ho, rfl⟩
  · refine ⟨fun d Γ ns a hP r hr1 => ?_, outOK_noValue hn⟩
    simp only [List.mem_singleton] at hr1
    subst hr1
    exact hlc d Γ ns a hP
  · have hol := hr _ (by simp) _ hm
    have hK := keys_ok H hk (fun r h1 o' hM => hr r (List.mem_cons_of_mem _ h1) o' hM) Φ
    refine ⟨fun d Γ ns a hP r hr1 => ?_, keyedOut_ok H hx hol hva hK.1 ho⟩
    rcases List.mem_cons.mp hr1 with rfl | hr1
    · exact hlc d Γ ns a hP
    · obtain ⟨E, s, hlT, -⟩ := htyp d Γ ns a hP
      obtain ⟨al, -, hal⟩ := occ_one H hP.1 hpe hb0 hg
      obtain ⟨-, hts⟩ := seekOperand_elems hol hva ⟨hal, hP.2⟩ hlT
      exact hother d Γ ns a hP r (hK.2 E hts r hr1)

theorem lookup_ok (H : Hyp w A L) {M : Memo} {Φ : Frame} {t : Expr} {ks : List Expr}
    {rs : List Place} {o : Outcome} (h : Step w.ctx M ⟨Φ, .lookup t ks⟩ rs o)
    (hr : ∀ r ∈ rs, ∀ o', M r = some o' → OutOK w A r o') :
    (∀ (d : Nat) (Γ : Scope) (ns : List Nat) (a : Ann),
      PlaceTyW w.ctx.prog A ⟨Φ, .lookup t ks⟩ d Γ ns a → ∀ r ∈ rs,
        ReadConcl w A ⟨Φ, .lookup t ks⟩ r Γ) ∧
    OutOK w A ⟨Φ, .lookup t ks⟩ o := by
  have hb0 : (Expr.lookup t ks).bodyOp? = none := rfl
  have hg : ¬ (Expr.lookup t ks).IsGiven := by simp [Expr.IsGiven]
  have hnf : ∀ ρ, ¬ Place.Flows ⟨Φ, .lookup t ks⟩ ρ := fun ρ h => by simp [Place.Flows] at h
  cases h with
  | @lookup _ _ _ os _ hg' ho =>
    refine ⟨fun d Γ ns a hP r hr1 => ?_, ?_⟩
    · have hr2 : r ∈ (Expr.lookup t ks).parts.map fun e => (⟨Φ, e⟩ : Place) := by
        simpa [Expr.parts] using hr1
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr2
      obtain ⟨pa, hpa⟩ := occ_part H hP.1 hb0 hg hp
      exact readConcl_noflow ⟨hpa, hP.2⟩ (hnf _)
    · refine outOK_of fun v hv hrig d Γ ns a hP T0 hT0 => ?_
      subst hv
      cases hT0 with
      | lookup htT hl hk hw =>
      rcases FKeyed.strict_cases ho with ⟨S, hS, hvio⟩ | ⟨vs, hm, hf⟩
      · cases hvio
      obtain ⟨rows, vs', rfl, hcases⟩ := FKeyed.lookupOut_cases hf
      have hF2 := FKeyed.gets_values hg' hm
      cases hF2 with
      | cons h0 _ =>
        obtain ⟨pa, hpa⟩ := occ_part H hP.1 hb0 hg (p := t) (by simp [Expr.parts])
        have hv := hr _ (by simp) _ h0 _ rfl (keyed_not_rigid rows) d Γ ns pa ⟨hpa, hP.2⟩ _ htT
        cases hv with
        | keyed _ _ hi hs _ =>
          rcases hcases with ⟨S, hS, hvio⟩ | ⟨r, key, hrk, hvr⟩
          · cases hvio
          · cases hvr
            exact ValTyW.inst (hi (r, key) hrk) (hs (r, key) hrk)

/-- The keyed forms. -/
theorem stepOK_keyed (H : Hyp w A L) {M : Memo} {Φ : Frame} {e : Expr} {rs : List Place}
    {o : Outcome} (h : Step w.ctx M ⟨Φ, e⟩ rs o) (hf : Fam.keyed e) :
    StepOK w A M ⟨Φ, e⟩ rs o := by
  intro hr
  cases e with
  | unique l =>
    cases h with
    | unique hm hva hk ho =>
      exact uniqIndex_ok H (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨_, _, _, _, hm, hva, hk, ho, rfl⟩) hr
    | uniqueNone hm hn => exact uniqIndex_ok H (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, hn⟩) hr
  | index l =>
    cases h with
    | index hm hva hk ho =>
      exact uniqIndex_ok H (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨_, _, _, _, hm, hva, hk, ho, rfl⟩) hr
    | indexNone hm hn => exact uniqIndex_ok H (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, hn⟩) hr
  | lookup t ks => exact lookup_ok H h hr
  | _ => exact hf.elim

end TS

end QueryDepthW

end Lemma.Ir
