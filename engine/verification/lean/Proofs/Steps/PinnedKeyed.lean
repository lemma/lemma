module
public import Proofs.Steps.WitnessTyped
public import Proofs.Steps.StepLookupDistinct
public import Proofs.QueryAbsStepKeys

/-! In a world of a plan
(`Hyp`: the widening world and the accepting world), a table of a good place that may have no
`present` source has keys with a range at most at their last part.

The proof is the induction of `pinned_typed_of`, on `μ`, with the property `KeyedLast` of a value:

- Only `index` makes a table (`keyedOut`); its rows are an instance per element and a value per
  member of its key, each one that the place of the member may have (`KeysW`, `keysW_vals`; a run
  of `Keys` from a memo of the world is one, `keysW_of_keys`). A place of a member of a key that
  may have a `present` source makes the place of `index` `present` (`keysW_noValue_iff`), so its
  values are typed (`pinned_typed`): of the parts of the key of the definition, of which only the
  last is a range (`Ty.WF` of the table type of `index`).
- The rules that pass a table on read it from a place, which has `KeyedLast` by induction or makes
  the place `present` (`step_kept`, `member`); an argument of a good instance is pending
  (`good_argument`).
- No other rule gives a table: a place of an expression whose types are those of an element has no
  table (`elemExpr_noList`), a supplied value of a list type is a list (`readsSup_keyed`), and the
  other rules give lists, violations or the outcome of a place (`keyedLast_step`). -/

@[expose] public section

namespace Lemma.Ir.QueryDepthW.TS

open Classical QueryTwo GivenP Family AbsStep

variable {w : Late.World} {A : Annotations}

/-- The rows of a table: their keys have a range at most at their last part, no two of them
conflict, and each key has the parts of its definition. -/
def RowsFit (P : Program) (rows : List (Instance × List Value)) : Prop :=
  (∀ r ∈ rows, Lemma.Link.KeyRangeLast r.2) ∧ Distinct rows ∧
    ∀ r ∈ rows, P.keyLen r.1.definition = some r.2.length

/-- A value that is a table has fitting rows. -/
def KeyedLast (P : Program) (v : Value) : Prop := ∀ rows, v = .keyed rows → RowsFit P rows

/-! ## The rules that give no table -/

/-- A supplied value that is a table is of a type of an element (and so none is). -/
theorem readsSup_keyed {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rr : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rr o)
    (rows : List (Instance × List Value)) (ho : o = .val (.keyed rows)) : ∃ E, T = .elem E := by
  cases h with
  | wrong => simp [Ctx.raise] at ho
  | bool => exact ⟨_, rfl⟩
  | num => exact ⟨_, rfl⟩
  | text => exact ⟨_, rfl⟩
  | amount => exact ⟨_, rfl⟩
  | ratio => exact ⟨_, rfl⟩
  | range => exact ⟨_, rfl⟩
  | list _ _ hst =>
    subst ho
    obtain ⟨vs, -, hf⟩ := strict_val_of hst
    simp at hf
  | rowsInst => simp at ho
  | rowsRow => simp at ho

/-- A `given` of a member of a type of an element has no table. -/
theorem keyed_given (F : FamWorld w A) {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
    {m : MemberDecl} {E : Elem} (hg : Late.GoodP w A ⟨Φ, .given l fb⟩)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hE : m.ty = .elem E) {rows : List (Instance × List Value)}
    (h : Late.MayOut w ⟨Φ, .given l fb⟩ (.val (.keyed rows))) : False := by
  obtain ⟨d, Γ, a, hP⟩ := good_placeTyW hg
  obtain ⟨-, -, hd, D', m', hD', hm', -, hTm⟩ := given_ctx F.hyp hP
  subst hd
  rw [hD] at hD'
  cases hD'
  rw [hm] at hm'
  cases hm'
  obtain ⟨T, hTy⟩ := infra.occTyped w.ctx A _ Γ _ a F.hyp.setup hP.1 (by simp [Expr.IsSizeOf])
  obtain ⟨T', hs, hTP⟩ := Typed.principal hTy
  rw [hTm T' hTP, hE] at hs
  obtain ⟨E', rfl⟩ := sub_elem hs
  cases mayOut_ok F.hyp (h.sound F.sound) _ rfl (keyed_not_rigid rows) _ Γ a hP _ hTy with
  | scalar h => cases E' <;> simp [Value.OfElem] at h

/-- A good place of an expression whose types are those of an element has no table. -/
theorem keyed_elemExpr (F : FamWorld w A) {π : Place} (hg : Late.GoodP w A π) (hE : ElemExpr π.expr)
    {rows : List (Instance × List Value)} (h : Late.MayOut w π (.val (.keyed rows))) : False := by
  have := elemExpr_noList F.sound F.hyp hg hE h
  simp [Value.asList?] at this

/-- The size of a unit that is a value is the value of its row. -/
theorem sizeOut_val {c : Ctx} {Φ : Frame} {m u : Nat} {oe : Outcome} {x : Value}
    (h : sizeOut c Φ m u oe = some (.val x)) : oe = .val x := by
  cases oe with
  | violation S hS => simp [sizeOut] at h
  | val y =>
    simp only [sizeOut] at h
    split at h
    · split_ifs at h
      · simp [Ctx.raise] at h
      · cases h; rfl
    · cases h

theorem appendOut_keyed {vs : List Value} {rows : List (Instance × List Value)}
    (h : appendOut vs = some (.val (.keyed rows))) : False := by
  unfold appendOut at h
  split at h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, -, y, -, h⟩ := h
    cases h
  · cases h

theorem topOut_keyed {c : Ctx} {Φ : Frame} {vs : List Value} {rows : List (Instance × List Value)}
    (h : topOut c Φ vs = some (.val (.keyed rows))) : False := by
  unfold topOut at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨ts, -, h⟩ := h
    split_ifs at h
    · cases h
    · simp [Ctx.raise] at h
  · cases h

/-- **A table that a rule other than `index` gives**, from a memo whose tables have keys with a
range at most at their last part, at a good place that may have it: one of a place the rule reads,
so its keys have a range at most at their last part. -/
theorem keyedLast_step (F : FamWorld w A) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hs : Step w.ctx M π rs o) (hg : Late.GoodP w A π) {rows : List (Instance × List Value)}
    (ho : o = .val (.keyed rows)) (hv : Late.MayOut w π (.val (.keyed rows)))
    (hix : ∀ l, π.expr ≠ .index l) (hM : ∀ ρ x, M ρ = some (.val x) → KeyedLast w.ctx.prog x) :
    RowsFit w.ctx.prog rows := by
  have hel : ElemExpr π.expr → False := fun hE => keyed_elemExpr F hg hE hv
  have hmem : ∀ ρ, M ρ = some o → RowsFit w.ctx.prog rows :=
    fun ρ h => hM ρ _ (ho ▸ h) rows rfl
  have hnv : o.NoValue → False := fun hn => hn _ ho
  cases hs with
  | «name» _ _ h => exact hmem _ h
  | project _ _ _ h => exact hmem _ h
  | projectNone _ hn => exact (hnv hn).elim
  | givenFallback _ _ h => exact hmem _ h
  | givenBound hb hf =>
    obtain ⟨e, Ψ, rfl⟩ := good_argument hg hb
    cases hf with
    | pending h => exact hmem _ h
  | givenSupplied _ hD hm _ h =>
    obtain ⟨E, hE⟩ := readsSup_keyed h rows ho
    exact (keyed_given F hg hD hm hE hv).elim
  | givenPresent => simp [Ctx.raise] at ho
  | sizeOf _ _ _ h hso =>
    subst ho
    exact hmem _ (by rw [h, sizeOut_val hso])
  | choose h =>
    rcases chooses_out h with hn | ⟨x, -, hx, -⟩
    · exact (hnv hn).elim
    · exact hmem _ hx
  | violate _ hst =>
    subst ho
    obtain ⟨vs, -, hf⟩ := strict_val_of hst
    simp [Ctx.raise] at hf
  | list => simp at ho
  | append _ hst =>
    subst ho
    obtain ⟨vs, -, hf⟩ := strict_val_of hst
    exact (appendOut_keyed hf).elim
  | map => simp at ho
  | mapNone _ hn => exact (hnv hn).elim
  | filter _ _ _ hst =>
    subst ho
    obtain ⟨vs, -, hf⟩ := strict_val_of hst
    simp at hf
  | filterNone _ hn => exact (hnv hn).elim
  | sort _ _ _ hst =>
    subst ho
    obtain ⟨vs, -, hf⟩ := strict_val_of hst
    simp at hf
  | sortNone _ hn => exact (hnv hn).elim
  | top _ hst =>
    subst ho
    obtain ⟨vs, -, hf⟩ := strict_val_of hst
    exact (topOut_keyed hf).elim
  | index => exact absurd rfl (hix _)
  | indexNone => exact absurd rfl (hix _)
  | _ => exact (hel (by simp [ElemExpr])).elim

/-- The rules that `Step.keep` leaves out give no table at a good place: a junction gives a
boolean, and a supplied value that is a table is of a type of an element. -/
theorem keyedLast_special (F : FamWorld w A) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hs : Step w.ctx M π rs o) (hsp : Special w.ctx M π) (hg : Late.GoodP w A π)
    {rows : List (Instance × List Value)} (ho : o = .val (.keyed rows))
    (hv : Late.MayOut w π (.val (.keyed rows))) : False := by
  obtain ⟨Φ, e⟩ := π
  rcases hsp with ⟨es, he | he⟩ | ⟨l, cond, x, he | he, -⟩ | ⟨l, fb, rv, he, hb, hr⟩ <;>
    simp only at he <;> subst he
  · exact keyed_elemExpr F hg trivial hv
  · exact keyed_elemExpr F hg trivial hv
  · exact keyed_elemExpr F hg trivial hv
  · exact keyed_elemExpr F hg trivial hv
  · simp only at hb hr
    cases hs with
    | givenBound hb' _ => rw [hb] at hb'; cases hb'
    | givenSupplied _ hD hm _ h =>
      obtain ⟨E, hE⟩ := readsSup_keyed h rows ho
      exact keyed_given F hg hD hm hE hv
    | givenFallback _ hr' _ => rw [hr] at hr'; cases hr'
    | givenPresent _ hr' => rw [hr] at hr'; cases hr'

/-! ## `index` -/

theorem forall₂_comb {α β γ : Type} {R1 : α → β → Prop} {R2 : α → γ → Prop} {R3 : β → γ → Prop} :
    ∀ {xs : List α} {ys : List β} {zs : List γ}, (∀ a ∈ xs, ∀ b c, R1 a b → R2 a c → R3 b c) →
      List.Forall₂ R1 xs ys → List.Forall₂ R2 xs zs → List.Forall₂ R3 ys zs
  | _, _, _, _, .nil, .nil => .nil
  | _, _, _, h, .cons h1 t1, .cons h2 t2 =>
    .cons (h _ List.mem_cons_self _ _ h1 h2)
      (forall₂_comb (fun a ha => h a (List.mem_cons_of_mem _ ha)) t1 t2)

/-- A value of a member of a key of a well-typed instance that is typed at the place of the member
has the type of the part of the key. -/
theorem keyMember_partOk {w : World} (H : Hyp w A) {j : Instance} (hj : InstTyW w.ctx.prog A j)
    {D : Definition} (hD : w.ctx.prog.definitions[j.definition]? = some D) {l : Nat}
    {m : MemberDecl} {e : Elem} {kp : KeyPart} (hm : D.member l = some m) (hty : m.ty = .elem e)
    (hkp : e.keyPart? = some kp) {x : Value} (hx : OutAll w A ⟨j.frame l, m.expr⟩ x) :
    KeyPartOk x kp := by
  obtain ⟨hPm, hTm⟩ := placed_member H hj hD hm
  have hv := hx _ _ _ hPm _ hTm
  rw [hty] at hv
  cases e <;> simp [Elem.keyPart?, Elem.part?] at hkp <;> subst hkp <;>
    cases hv with
    | scalar h => first | exact h | (rename_i r; cases r <;> exact h)

/-- **The rows that `index` makes** at a good place that may have no `present` source, from the
elements of a list its list place may have and outcomes that the members of their keys may have
(`KeysW`): their keys have a range at most at their last part. -/
theorem keyedLast_keys (F : FamWorld w A) {Φ : Frame} {l : Expr} {v : Value} {ts : List Thunk}
    {rs : List Place} {os : List Outcome} {rows : List (Instance × List Value)}
    (hg : Late.GoodP w A ⟨Φ, .index l⟩) (hnp : ¬ Late.MayBePresent w ⟨Φ, .index l⟩)
    (hl : Late.MayOut w ⟨Φ, l⟩ (.val v)) (hv : v.asList? = some ts) (hK : Late.KeysW w ts rs os)
    (ho : strict os (keyedOut w.ctx Φ true) = some (.val (.keyed rows))) :
    RowsFit w.ctx.prog rows := by
  have hx : (Expr.index l = .unique l ∧ true = false) ∨ (Expr.index l = .index l ∧ true = true) :=
    Or.inr ⟨rfl, rfl⟩
  have hR := F.ranked
  -- the table type of the place, and the types of the elements of the list
  obtain ⟨d, Γ, a, hP⟩ := good_placeTyW hg
  obtain ⟨T0, hT0⟩ := typedP_of F.hyp hP (by simp [Expr.IsSizeOf])
  cases hT0 with
  | @index _ E s ps hlT hs hk hw =>
  obtain ⟨pa, hpa⟩ := occ_part F.hyp hP.1 (e := .index l) (p := l) rfl (by simp [Expr.IsGiven])
    (by simp [Expr.parts])
  have hts := (valTyW_elems (mayOut_ok F.hyp (hl.sound F.sound) v rfl (not_rigid_of_asList hv) d Γ pa ⟨hpa, hP.2⟩ _
    hlT) hv)
  -- the rows: one per element
  obtain ⟨vs, hvs, hf⟩ := strict_val_of ho
  obtain ⟨rows0, hrows, rfl⟩ := keysW_vals hK vs (mapM_value_eq hvs)
  have hlen : ∀ r ∈ rows0, w.ctx.prog.keyLen r.1.definition = some r.2.length := by
    intro r hr
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hr
    have hlt : n < ts.length := by
      rw [hrows.length_eq]; exact (List.getElem?_eq_some_iff.mp hn).1
    obtain ⟨-, ps', hp', hF⟩ := idx_of_f2 hrows n _ _ (List.getElem?_eq_getElem hlt) hn
    rw [keyLen_of hp', hF.length_eq]
  have hp0 := FKeyed.parseRows_flat w.ctx.prog rows0 _ (FKeyed.length_flat rows0) hlen
  obtain ⟨rows', hrows', hcases⟩ := FKeyed.keyedOut_cases hf
  rw [hp0] at hrows'
  cases hrows'
  rcases hcases with ⟨S, hS, hvio⟩ | ⟨-, bb, hbb⟩ | ⟨-, hdist, hvk⟩
  · cases hvio
  · cases hbb
  cases hvk
  refine ⟨?_, hdist, hlen⟩
  intro r hr
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hr
  have hlt : n < ts.length := by
    rw [hrows.length_eq]; exact (List.getElem?_eq_some_iff.mp hn).1
  have htmem : ts[n] ∈ ts := List.getElem_mem hlt
  obtain ⟨hft, ps', hp', hF⟩ := idx_of_f2 hrows n _ _ (List.getElem?_eq_getElem hlt) hn
  -- the instance of the row is well typed, of a definition of the table type
  have hrig : ¬ (Value.inst r.1).Rigid := fun h0 => Value.Rigid.ne_inst h0 r.1 rfl
  obtain ⟨hi, hds⟩ := inst_fact (forceOut_ok F.hyp (hft.sound F.sound) _ rfl hrig Φ _ (hts _ htmem))
  obtain ⟨D, hD, -, hkpD⟩ := hk.2 _ (hds s hs)
  -- the places of its key may have no `present` source, and are good
  have hcut : ¬ w.CutAt Φ l := fun h => hnp (fam_keys_top (Or.inr rfl) (F.tops h.1 _ h.2))
  have hKO : ∀ t ∈ ts, KeyOK w t := (keysW_exists ts).mp ⟨rs, os, hK⟩
  have hall : ∀ p ∈ ps', ∃ x, Late.MayOut w p x := by
    intro p hp
    obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.mp hp
    have hk2 : k < r.2.length := by
      rw [← hF.length_eq]; exact (List.getElem?_eq_some_iff.mp hk').1
    exact ⟨_, idx_of_f2 hF k p _ hk' (List.getElem?_eq_getElem hk2)⟩
  have hra : ∀ p ∈ ps', KeyReadAt w ts[n] p := fun p hp => Or.inr ⟨r.1, ps', hft, hp', hall, hp⟩
  have hnpk : ∀ p ∈ ps', ¬ Late.MayBePresent w p := by
    rintro p hp ⟨y, hy, hyp⟩
    obtain ⟨rs', os', hK', z, hz, hzp⟩ := (keysW_noValue_iff (w := w) Outcome.HasPresent
      (fun y hy => Decide.present_noValue hy) ts).mpr ⟨hKO, _, htmem, p, hra p hp, y, hy, hyp⟩
    obtain ⟨o', ho', hop⟩ := strict_present hz hzp (keyedOut w.ctx Φ true)
    exact hnp ⟨o', Late.MayOut.step (Late.AStep.keys (M := fun _ => none) hx hl hv hK' ho')
      (fun _ _ _ h => by cases h), hop⟩
  have hgk : ∀ p ∈ ps', Late.GoodP w A p := by
    intro p hp
    obtain ⟨rs', os', hK', hm⟩ := (keysW_reads ts p).mpr ⟨hKO, _, htmem, hra p hp⟩
    obtain ⟨o', ho'⟩ := keysW_strict_some (Φ := Φ) (b := true) hK'
    exact (hR.step hg (Late.AStep.keys (M := fun _ => none) hx hl hv hK' ho')
      (fun _ _ _ h => by cases h) p (List.mem_cons_of_mem _ hm)).1
  -- its key values are typed, of the parts of the key
  have hX := FKeyed.keyPlaces_forall₂ hD (fun p kp => ∀ x, OutAll w A p x → KeyPartOk x kp)
    (fun _ _ _ _ hm hty hkp _ hx => keyMember_partOk F.hyp hi hD hm hty hkp hx) hkpD hp'
  have hok : List.Forall₂ KeyPartOk r.2 ps :=
    forall₂_comb (fun p hp x kp hx hkx => hkx x (pinned_typed F p (hgk p hp) x hx (hnpk p hp)))
      hF hX
  exact Lemma.Link.Lists.kd_rangeLast_of_parts hok hw.2.2

/-! ## The induction -/

/-- **`pinned_keyed`**: in a world of a plan, a table of a good place that may have no `present`
source has fitting rows. -/
theorem pinned_keyed (F : FamWorld w A) :
    ∀ π, Late.GoodP w A π → ∀ v, Late.MayOut w π (.val v) → ¬ Late.MayBePresent w π → KeyedLast w.ctx.prog v := by
  have hR := F.ranked
  intro π
  induction π using (InvImage.wf (μ w A) wellFounded_lt).induction with
  | _ π IH =>
  intro hg v hv hnp rows hvr
  subst hvr
  rcases classify F.tops hv with hp | ⟨M, rs, hA, hr⟩
  · exact absurd hp hnp
  have hT : ∀ r ∈ rs, ∀ v', M r = some (.val v') → ¬ Late.MayBePresent w r → KeyedLast w.ctx.prog v' :=
    fun r hm v' hM hn =>
      have h := hR.step hg hA hr r hm
      IH r h.2 h.1 v' (hr r hm _ hM) hn
  cases hA with
  | step hs he hc =>
    by_cases hix : ∃ l, π.expr = .index l
    · obtain ⟨l, hl⟩ := hix
      obtain ⟨Φ, e⟩ := π
      simp only at hl
      subst hl
      cases hs with
      | index hm hva hk ho =>
        exact keyedLast_keys F hg hnp (hr _ List.mem_cons_self _ hm) hva
          (keysW_of_keys hk (fun r h o' hM => hr r (List.mem_cons_of_mem _ h) o' hM)) ho
      | indexNone _ hn => exact absurd rfl (hn _)
    · have hix' : ∀ l, π.expr ≠ .index l := fun l h => hix ⟨l, h⟩
      exact step_kept (fun _ x => KeyedLast w.ctx.prog x) (fun _ _ _ h => by cases h)
        (fun M' rs' h' hM _ rows' hr' => by cases hr'; exact keyedLast_step F h' hg rfl hv hix' hM)
        (fun M' rs' h' hspc => (keyedLast_special F h' hspc hg rfl hv).elim)
        hs he hc (through_lookup F.tops hnp) hr hnp hT rows rfl
  | supplied hb hD hm hs _ =>
    exact absurd (present_of fun _ hv => Late.MayOut.opened hb hD hm hs hv) hnp
  | @member _ _ _ l _ _ j _ m _ hj hD hm hM hcut =>
    by_cases hmp : Late.MayBePresent w ⟨j.frame l, m.expr⟩
    · obtain ⟨p, hp, hpp⟩ := hmp
      exact absurd (present_of_single (Late.AStep.member hj hD hm (single_eq _ p) hcut) hp hpp) hnp
    · exact hT _ (by simp) _ hM hmp rows rfl
  | head => exact (keyed_elemExpr F hg trivial hv).elim
  | tail => exact (keyed_elemExpr F hg trivial hv).elim
  | found => exact (keyed_elemExpr F hg trivial hv).elim
  | keys hx hl hvl hK ho =>
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (keyed_elemExpr F hg trivial hv).elim
    · exact keyedLast_keys F hg hnp hl hvl hK ho

/-! ## The field of `StepSide` -/

/-- **`StepSide.lookupRangeLast`** for a memo whose value at the table place of a `lookup` is one
that the place may have, at a good table place that may have no `present` source (the Rust's
`search` steps `lookup` only when the table and the keys are not `Top`). -/
theorem side_lookupRangeLast (F : FamWorld w A) {M : Memo} {π : Place}
    (hM : ∀ xt xks, π.expr = .lookup xt xks → ∀ x, M ⟨π.frame, xt⟩ = some (.val x) →
      Late.MayOut w ⟨π.frame, xt⟩ (.val x) ∧ Late.GoodP w A ⟨π.frame, xt⟩ ∧
        ¬ Late.MayBePresent w ⟨π.frame, xt⟩) :
    ∀ xt xks, π.expr = .lookup xt xks → ∀ rows,
      M ⟨π.frame, xt⟩ = some (.val (.keyed rows)) → ∀ r ∈ rows, Lemma.Link.KeyRangeLast r.2 := by
  intro xt xks he rows hm
  obtain ⟨hv, hg, hnp⟩ := hM xt xks he _ hm
  exact (pinned_keyed F _ hg _ hv hnp rows rfl).1

/-- **`StepSide.lookupRangeLast` for a memo of witnesses** (`WitMemo`, `search` of `astep.rs`): the
table place of a `lookup` that it reads has an exact record that is not `top`, and is good. -/
theorem side_lookupRangeLast_witnesses (F : FamWorld w A) (c' : Ctx) {R : Place → ARec} {m : Mode}
    {rs : List Place} {M : Memo} (hW : WitMemo c' R m rs M) (hdom : ∀ ρ x, M ρ = some x → ρ ∈ rs)
    (hA : ∀ ρ ∈ rs, Late.ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ rs, Late.GoodP w A ρ) {π : Place}
    (htop : ∀ xt xks, π.expr = .lookup xt xks → ∀ p, (R ⟨π.frame, xt⟩).rep ≠ .top p) :
    ∀ xt xks, π.expr = .lookup xt xks → ∀ rows,
      M ⟨π.frame, xt⟩ = some (.val (.keyed rows)) → ∀ r ∈ rows, Lemma.Link.KeyRangeLast r.2 := by
  refine side_lookupRangeLast F fun xt xks he x hx => ?_
  have hρ := hdom _ _ hx
  obtain ⟨y, hy, -, hye⟩ := witness_real (hA _ hρ) c' m (hW _ hρ _ hx)
  rw [hye x rfl] at hy
  refine ⟨hy, hg _ hρ, fun hp => ?_⟩
  obtain ⟨p, hrep⟩ := (hA _ hρ).top.mpr hp
  exact htop xt xks he p hrep

end Lemma.Ir.QueryDepthW.TS
