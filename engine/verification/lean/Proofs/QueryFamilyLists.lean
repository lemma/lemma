module
public import Proofs.QueryFamilyKeys
public import Proofs.TypeSound.F_Iter
public import Proofs.PrimitiveSound
public import Proofs.QuerySimStepList2

/-! The lists that a place may have.

- `elemExpr_noList`: a place of an expression whose types are those of an element has no list.
- `rowsGiven_lists`: a `given` whose lists are concrete (`RowsGiven`) has only the lists
  of rows it makes itself (`GivenRows`).
- `fam_pending` (row 6): a pending element of a list of a `Top` place is an element of the place by
  a rule that reads no list of the place (`ElemStep`: `pass`, `member`, `fallback`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Family

open QueryTwo Rank

variable {w : Late.World} {A : Annotations}

/-! ## Values with no list -/

theorem flat_asList {v : Value} (h : v.Flat) : v.asList? = none := by
  cases v <;> simp_all [Value.Flat, Value.asList?]

theorem primOut_flat {c : Ctx} {Φ : Frame} {op : Op} {vs : List Value} {v : Value}
    (h : primOut c Φ op vs = some (.val v)) : v.Flat := by
  unfold primOut at h
  obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
  cases r with
  | ok x =>
    simp only [Outcome.val.injEq] at he
    subst he
    exact primitiveFlat_flat c.δ op vs x hr
  | error cause => exact absurd he (raise_not_val _ _ _ v)

theorem not_list_of_ne {v : Value} {ts : List Thunk} (hv : v.asList? = some ts)
    (h : v.asList? = none) : False := by
  rw [h] at hv
  cases hv

/-- The expressions whose types are all those of an element (`TypedP`): their places have no list. -/
def ElemExpr : Expr → Prop
  | .boolean _ | .number _ | .text _ | .self | .binder _ | .apply _ _ _ | .unit _ | .prim _ _
  | .range _ _ | .lower _ | .upper _ | .member _ _ | .and _ | .or _ | .find _ _ | .any _ _
  | .all _ _ | .sum _ _ _ | .product _ _ | .first _ | .last _ | .unique _ | .lookup _ _ => True
  | _ => False

theorem elemExpr_typed {P : Program} {Γ : Scope} {e : Expr} {T : Ty} (hE : ElemExpr e)
    (hΓ : ∀ T ∈ Γ.binders, ∃ E, T = .elem E) (h : TypedP P Γ e T) : ∃ E, T = .elem E := by
  cases h <;> simp only [ElemExpr] at hE <;> first
    | exact ⟨_, rfl⟩
    | exact hΓ _ (List.mem_of_getElem? ‹_›)

theorem elemExpr_pick {x l : Expr} (hx : x.picksFrom? = some l) : ElemExpr x := by
  cases x <;> simp [Expr.picksFrom?] at hx <;> trivial

theorem elemExpr_not_sizeOf {e : Expr} (hE : ElemExpr e) : ¬ e.IsSizeOf := by
  cases e <;> simp_all [ElemExpr, Expr.IsSizeOf]

/-- A good place of an expression whose types are those of an element has no list. -/
theorem elemExpr_noList (S : w.Sound) (H : TS.Hyp w A) {π : Place} (hg : Late.GoodP w A π) (hE : ElemExpr π.expr)
    {v : Value} (h : Late.MayOut w π (.val v)) : v.asList? = none :=
  noList_of_elem S H hg (elemExpr_not_sizeOf hE) (fun _ _ hΓ hT => elemExpr_typed hE hΓ hT) h

/-! ## Lists of ready values -/

theorem keyedOut_ready {c : Ctx} {Φ : Frame} {b : Bool} {vs : List Value} {v : Value}
    {ts : List Thunk} (h : keyedOut c Φ b vs = some (.val v)) (hv : v.asList? = some ts) :
    ∀ t ∈ ts, ∃ x, t = .ready x := by
  unfold keyedOut at h
  obtain ⟨rows, -, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases h1 : emptyParts rows ≠ [] ∨ (b = true ∧ ¬ Distinct rows)
  · simp only [h1, ↓reduceIte] at h
    unfold Ctx.raiseAll at h
    exact absurd rfl (violationOf_noVal h v)
  · simp only [h1, ↓reduceIte] at h
    by_cases hd : Distinct rows
    · simp only [hd, ↓reduceIte, Option.some.injEq] at h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Outcome.val.injEq] at h
        subst h
        simp [Value.asList?] at hv
      · simp only [↓reduceIte, Outcome.val.injEq] at h
        subst h
        simp only [Value.asList?, Option.some.injEq] at hv
        subst hv
        intro t ht
        obtain ⟨r, -, rfl⟩ := List.mem_map.mp ht
        exact ⟨_, rfl⟩
    · simp only [hd, ↓reduceIte, Option.some.injEq, Outcome.val.injEq] at h
      subst h
      simp [Value.asList?] at hv

theorem strict_val_of {os : List Outcome} {f : List Value → Option Outcome} {v : Value}
    (h : strict os f = some (.val v)) : ∃ vs, os.mapM Outcome.value? = some vs ∧ f vs = some (.val v) := by
  rcases strict_cases h with h | hn
  · exact h
  · exact absurd rfl (hn v)

theorem readsSup_ready {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm T : Ty}
    {rv : ReqVal} {rr : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm T rv rr o) {v : Value}
    (ho : o = .val v) {ts : List Thunk} (hv : v.asList? = some ts) : ∀ t ∈ ts, ∃ x, t = .ready x := by
  cases h with
  | wrong => exact absurd ho (raise_not_val _ _ _ v)
  | bool =>
    cases ho
    simp [Value.asList?] at hv
  | num =>
    cases ho
    simp [Value.asList?] at hv
  | text =>
    cases ho
    simp [Value.asList?] at hv
  | amount _ _ _ hs =>
    subst ho
    obtain ⟨vs, -, hf⟩ := strict_val_of hs
    unfold suppliedOut at hf
    obtain ⟨qs, -, hf⟩ := Option.bind_eq_some_iff.mp hf
    split at hf
    · split at hf
      · simp only [Option.some.injEq, Outcome.val.injEq] at hf
        subst hf
        simp [Value.asList?] at hv
      · exact absurd (Option.some.inj hf) (raise_not_val _ _ _ v)
    · cases hf
  | ratio _ hs =>
    subst ho
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp hs
    split at he
    · simp only [Outcome.val.injEq] at he
      subst he
      simp [Value.asList?] at hv
    · subst he
      exact absurd hv (by rw [flat_asList (primOut_flat hr)]; simp)
  | range _ _ _ hs =>
    subst ho
    obtain ⟨vs, -, hf⟩ := strict_val_of hs
    unfold rangeOut at hf
    split at hf
    · simp only [Option.some.injEq, Outcome.val.injEq] at hf
      subst hf
      unfold orderedRange at hv
      split at hv <;> simp [Value.asList?] at hv
    · cases hf
  | list _ _ hs =>
    subst ho
    obtain ⟨vs, -, hf⟩ := strict_val_of hs
    simp only [Option.some.injEq, Outcome.val.injEq] at hf
    subst hf
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht
    exact ⟨x, rfl⟩
  | rowsInst =>
    cases ho
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht
    exact ⟨_, rfl⟩
  | rowsRow =>
    cases ho
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht
    exact ⟨_, rfl⟩

/-! ## `given`s whose lists are concrete -/

/-- A `given` whose lists are concrete (`World.RowsRead`, `LeafW`): of a list of
instances or rows, that no argument binds, whose rows the request gives or that has no
fallback. -/
def RowsGiven (w : Late.World) (ρ : Place) : Prop :=
  ∃ (l : Nat) (fb : Option Expr) (D : Definition) (m : MemberDecl) (dd : Nat),
    ρ.expr = .given l fb ∧ ρ.frame.instance.argument l = none ∧
    w.ctx.prog.definitions[ρ.frame.instance.definition]? = some D ∧ D.member l = some m ∧
    (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧
    ((∃ n, w.ctx.req (ρ.frame.keyOf l) = some (.rows n)) ∨ fb = none)

/-- The lists of rows that a `given` makes itself: the row that stands for the rows that a request
may yet give (`rowPath`, `Supplied.rows`), and the rows a request gives (`ReadsSup.rowsInst`). -/
inductive GivenRows (w : Late.World) : Place → Value → Prop where
  | supplied {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl} {dd : Nat}
      (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hs : w.Unsettled Φ l m.ty) (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) :
      GivenRows w ⟨Φ, .given l fb⟩ (.list [.ready (.inst (.mk dd rowPath []))])
  | rowsInst {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
      {dd n : Nat} (hb : Φ.instance.argument l = none)
      (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
      (hr : w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows n))
      (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) :
      GivenRows w ⟨Φ, .given l fb⟩ (.list ((List.range n).map fun j =>
        Thunk.ready (.inst (.mk dd (Φ.instance.path ++ [.label l, .position (j + 1)]) []))))

theorem rowsGiven_step {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
    {dd : Nat} (hb : Φ.instance.argument l = none)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hT : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))
    (hreq : (∃ n, w.ctx.req (Φ.keyOf l) = some (.rows n)) ∨ fb = none) {M : Memo}
    {rs : List Place} {o : Outcome} (hs : Step w.ctx M ⟨Φ, .given l fb⟩ rs o) {v : Value}
    (ho : o = .val v) (hv : v.asList? ≠ none) : GivenRows w ⟨Φ, .given l fb⟩ v := by
  cases hs with
  | givenBound hb' => rw [hb] at hb'; cases hb'
  | @givenSupplied _ _ _ D' m' rv rr _ _ hD' hm' hr hR =>
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    generalize hTy : m.ty = T at hR hT
    cases hR with
    | wrong => exact absurd ho (raise_not_val _ _ _ v)
    | bool => simp at hT
    | num => simp at hT
    | text => simp at hT
    | amount => simp at hT
    | ratio => simp at hT
    | range => simp at hT
    | list hs' =>
      cases hs' with
      | list he =>
        rcases hT with h | h <;> cases h <;> simp [Elem.NoInstance] at he
    | rowsInst hS =>
      subst hS
      cases ho
      exact GivenRows.rowsInst hb hD hm hr (Or.inl hTy)
    | rowsRow =>
      cases ho
      exact GivenRows.rowsInst hb hD hm hr (Or.inr hTy)
  | givenFallback _ hr =>
    rcases hreq with ⟨n, hn⟩ | hn
    · rw [Frame.keyOf] at hn
      rw [hr] at hn
      cases hn
    · cases hn
  | givenPresent => exact absurd ho (raise_not_val _ _ _ v)

/-- **L.3, concrete lists.** A `given` whose lists are concrete has only the lists of rows it makes
itself. -/
theorem rowsGiven_lists {ρ : Place} (hrg : RowsGiven w ρ) {v : Value} {ts : List Thunk}
    (h : Late.MayOut w ρ (.val v)) (hv : v.asList? = some ts) : GivenRows w ρ v := by
  obtain ⟨l, fb, D, m, dd, hx, hb, hD, hm, hT, hreq⟩ := hrg
  obtain ⟨Φ, e⟩ := ρ
  simp only at hx hb hD hreq
  subst hx
  have hv' : v.asList? ≠ none := by rw [hv]; simp
  have hrig : ¬ v.Rigid := fun hr => hv' hr.asList_none
  generalize ho : (Outcome.val v) = o at h
  cases h with
  | step hA =>
    cases hA with
    | step hs => exact rowsGiven_step hb hD hm hT hreq hs ho.symm hv'
    | @supplied _ _ _ _ D' m' _ _ hD' hm' hs hS =>
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      cases hS with
      | shape => exact absurd ho.symm (raise_not_val _ _ _ v)
      | rows hT' =>
        cases ho
        exact GivenRows.supplied hb hD hm hs hT'
    | openReads => exact absurd ho.symm (raise_not_val _ _ _ v)
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  | free _ _ hv'' => exact absurd (hv'' v ho.symm) hrig
  | split _ _ _ hv'' => exact absurd (hv'' v ho.symm) hrig
  | opened _ _ _ _ hv'' => exact absurd (hv'' v ho.symm) hrig
  | unknown _ hv'' => exact absurd (hv'' v ho.symm) hrig
  | pick hx => simp [Expr.picksFrom?] at hx
  | pickFree _ _ _ hv'' => exact absurd (hv'' v ho.symm) hrig
  | changing _ _ hv'' => exact absurd (hv'' v ho.symm) hrig

/-! ## Row 6: pending elements of a `Top` place -/

/-- One rule of `ElemFrom` that reads no list of its place: `pass`, `member`, `fallback`. -/
inductive ElemStep (w : Late.World) : Place → Thunk → Prop where
  | pass {π ρ : Place} {t : Thunk} (hr : Late.MayRead' w π ρ) (hf : Place.Flows π ρ)
      (ht : Late.ElemFrom w ρ t) : ElemStep w π t
  | member {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {j : Instance}
      {D : Definition} {m : MemberDecl} {t : Thunk} (hj : Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)))
      (hD : w.ctx.prog.definitions[j.definition]? = some D) (hm : D.member l = some m)
      (hr : Late.MayRead' w ⟨Φ, .project e l ds ty⟩ ⟨j.frame l, m.expr⟩)
      (ht : Late.ElemFrom w ⟨j.frame l, m.expr⟩ t) : ElemStep w ⟨Φ, .project e l ds ty⟩ t
  | fallback {Φ : Frame} {l : Nat} {e : Expr} {o : Outcome} {t : Thunk}
      (hb : Φ.instance.argument l = none) (hr : w.ctx.req (Φ.keyOf l) = none)
      (ho : Late.MayOut w ⟨Φ, e⟩ o) (ht : Late.ElemFrom w ⟨Φ, e⟩ t) :
      ElemStep w ⟨Φ, .given l (some e)⟩ t

theorem elemStep_elemFrom {π : Place} {t : Thunk} (h : ElemStep w π t) : Late.ElemFrom w π t := by
  cases h with
  | pass hr hf ht => exact Late.ElemFrom.pass hr hf ht
  | member hj hD hm hr ht => exact Late.ElemFrom.member hj hD hm hr ht
  | fallback hb hr ho ht => exact Late.ElemFrom.fallback hb hr ho ht

/-- The arguments of a good instance are pending. -/
theorem good_argument {π : Place} (hg : Late.GoodP w A π) {l : Nat} {t : Thunk}
    (hb : π.frame.instance.argument l = some t) : ∃ e Ψ, t = .pending e Ψ := by
  obtain ⟨⟨-, hf⟩, -⟩ := hg
  obtain ⟨⟨i, bs, ow⟩, e⟩ := π
  cases hf with
  | mk hi =>
    obtain ⟨d, p, args⟩ := i
    cases hi with
    | mk _ _ _ ha =>
      simp only [Instance.argument, Instance.arguments, Option.map_eq_some_iff] at hb
      obtain ⟨x, hx, rfl⟩ := hb
      have := ha x (List.mem_of_find?_eq_some hx)
      cases this
      exact ⟨_, _, rfl⟩

theorem chooses_out {M : Memo} {Φ : Frame} {d : Expr} :
    ∀ {bs : List (Expr × Expr)} {rs : List Place} {o : Outcome}, Chooses M Φ bs d rs o →
      (∃ q ∈ rs, M q = some o ∧ q.frame = Φ ∧ (q.expr = d ∨ q.expr ∈ bs.map (·.2))) ∨ o.NoValue := by
  intro bs rs o h
  induction h with
  | default hd => exact Or.inl ⟨_, List.mem_singleton_self _, hd, rfl, Or.inl rfl⟩
  | isTrue _ hb => exact Or.inl ⟨_, by simp, hb, rfl, Or.inr (by simp)⟩
  | isFalse _ _ ih =>
    rcases ih with ⟨q, hq, hM, hf, he⟩ | hn
    · refine Or.inl ⟨q, List.mem_cons_of_mem _ hq, hM, hf, ?_⟩
      rcases he with he | he
      · exact Or.inl he
      · exact Or.inr (by simp only [List.map_cons, List.mem_cons]; exact Or.inr he)
    · exact Or.inr hn
  | other _ hn => exact Or.inr hn

theorem gets_pair {M : Memo} {p q : Place} {os : List Outcome} (h : Gets M [p, q] os) :
    ∃ x y, os = [x, y] ∧ M p = some x ∧ M q = some y := by
  cases h with
  | cons hp h' =>
    cases h' with
    | cons hq h'' =>
      cases h''
      exact ⟨_, _, rfl, hp, hq⟩

theorem mapM_pair {x y : Outcome} {vs : List Value} (h : [x, y].mapM Outcome.value? = some vs) :
    ∃ a b, x = .val a ∧ y = .val b ∧ vs = [a, b] := by
  cases x with
  | violation => simp [List.mapM_cons, Outcome.value?] at h
  | val a =>
    cases y with
    | violation => simp [List.mapM_cons, Outcome.value?] at h
    | val b =>
      simp only [List.mapM_cons, List.mapM_nil, Outcome.value?, Option.pure_def,
        Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      exact ⟨a, b, rfl, rfl, h.symm⟩

/-- A list literal has one outcome, with no `present` source. -/
theorem list_not_top {Φ : Frame} {es : List Expr} {ty : Elem} :
    ¬ Late.MayBePresent w ⟨Φ, .list es ty⟩ := by
  refine stepOnly (fun _ h => by cases h) (fun _ _ h => by cases h) rfl (fun _ _ h => by cases h)
    (no_body rfl) (by simp [Expr.through?]) ?_
  have key : ∀ M rs o, Late.AStep w M ⟨Φ, .list es ty⟩ rs o →
      o = .val (.list (es.map fun e => Thunk.pending e Φ)) := by
    intro M rs o hA
    cases hA with
    | step hs => cases hs; rfl
    | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  intro M M' rs rs' o o' hA _ hA' _
  rw [key _ _ _ hA, key _ _ _ hA']
  refine ⟨rfl, ?_⟩
  rintro ⟨s, hs, -⟩
  simp [Outcome.sources] at hs

/-- A `map` over a good list that does not change may have no `present` source. -/
theorem map_not_top (F : FamWorld w A) {Φ : Frame} {l b : Expr} (hg : Late.GoodP w A ⟨Φ, .map l b⟩)
    (hc : ¬ w.Changes ⟨Φ, l⟩) : ¬ Late.MayBePresent w ⟨Φ, .map l b⟩ := by
  obtain ⟨hgl, -⟩ := F.ranked.operand hg (Or.inl rfl)
  have hnl : ¬ Late.MayBePresent w ⟨Φ, l⟩ := fun hm => hc (top_changes F hgl hm)
  have hone := fun {o o'} (h : Late.MayOut w ⟨Φ, l⟩ o) (h' : Late.MayOut w ⟨Φ, l⟩ o') =>
    pinned F hgl hnl h h'
  refine stepOnly (fun _ h => by cases h) (fun _ _ h => by cases h) rfl (fun _ _ h => by cases h)
    ?_ (by simp [Expr.through?]) ?_
  · intro l' b' hb
    simp only [Expr.bodyOp?, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact hc
  · have key : ∀ M rs o, Late.AStep w M ⟨Φ, .map l b⟩ rs o → Valid w M rs →
        ∃ x, Late.MayOut w ⟨Φ, l⟩ x ∧ ((∃ v ts, x = .val v ∧ v.asList? = some ts ∧
          o = .val (.list (ts.mapIdx fun j t => Thunk.pending b (Φ.extend (.map l b) t (j + 1)))))
          ∨ (o = x ∧ x.NoValue)) := by
      intro M rs o hA hv
      cases hA with
      | step hs =>
        cases hs with
        | map hl hv' => exact ⟨_, hv _ List.mem_cons_self _ hl, Or.inl ⟨_, _, rfl, hv', rfl⟩⟩
        | mapNone hl hn => exact ⟨_, hv _ List.mem_cons_self _ hl, Or.inr ⟨rfl, hn⟩⟩
      | keys hx => rcases hx with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
    intro M M' rs rs' o o' hA hv hA' hv'
    obtain ⟨x, hx, hk⟩ := key _ _ _ hA hv
    obtain ⟨x', hx', hk'⟩ := key _ _ _ hA' hv'
    have hxx := hone hx hx'
    subst hxx
    have hnp : ¬ x.HasPresent := fun hp => hnl ⟨x, hx, hp⟩
    rcases hk with ⟨v, ts, rfl, hvts, rfl⟩ | ⟨rfl, hn⟩
    · rcases hk' with ⟨v', ts', hvv, hvts', rfl⟩ | ⟨-, hn'⟩
      · cases hvv
        rw [hvts] at hvts'
        cases hvts'
        refine ⟨rfl, ?_⟩
        rintro ⟨s, hs, -⟩
        simp [Outcome.sources] at hs
      · exact absurd rfl (hn' v)
    · rcases hk' with ⟨v', ts', rfl, -, -⟩ | ⟨rfl, -⟩
      · exact absurd rfl (hn v')
      · exact ⟨rfl, hnp⟩

theorem sizeOut_noList {c : Ctx} {Φ : Frame} {m u : Nat} {oe : Outcome} {v : Value}
    (h : sizeOut c Φ m u oe = some (.val v)) : v.asList? = none := by
  unfold sizeOut at h
  cases oe with
  | violation => cases h
  | val x =>
    simp only at h
    cases hq : numOf x with
    | none => simp [hq] at h
    | some q =>
      simp only [hq] at h
      split_ifs at h
      · exact absurd (Option.some.inj h) (raise_not_val _ _ _ v)
      · simp only [Option.some.injEq, Outcome.val.injEq] at h
        subst h
        cases x <;> simp_all [numOf, Value.asList?]

theorem topOut_mem {c : Ctx} {Φ : Frame} {vs : List Value} {v : Value} {ts : List Thunk}
    (h : topOut c Φ vs = some (.val v)) (hv : v.asList? = some ts) :
    ∃ a n, vs = [a, n] ∧ ∃ ts₀, a.asList? = some ts₀ ∧ ∀ t ∈ ts, t ∈ ts₀ := by
  unfold topOut at h
  split at h
  · rename_i a q
    obtain ⟨ts₀, ha, h⟩ := Option.map_eq_some_iff.mp h
    refine ⟨a, _, rfl, ts₀, ha, ?_⟩
    split_ifs at h
    · simp only [Outcome.val.injEq] at h
      subst h
      simp only [Value.asList?, Option.some.injEq] at hv
      subst hv
      exact fun t ht => List.mem_of_mem_take ht
    · exact absurd h (raise_not_val _ _ _ v)
  · cases h

theorem appendOut_mem {vs : List Value} {v : Value} {ts : List Thunk}
    (h : appendOut vs = some (.val v)) (hv : v.asList? = some ts) :
    ∃ a b, vs = [a, b] ∧ ∃ x y, a.asList? = some x ∧ b.asList? = some y ∧
      ∀ t ∈ ts, t ∈ x ∨ t ∈ y := by
  unfold appendOut at h
  split at h
  · rename_i a b
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y, hy, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Outcome.val.injEq] at h
    subst h
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    exact ⟨a, b, rfl, x, y, hx, hy, fun t ht => List.mem_append.mp ht⟩
  · cases h

theorem keyedOut_rows {c : Ctx} {Φ : Frame} {b : Bool} {vs : List Value} {v : Value}
    {ts : List Thunk} {t : Thunk} (h : keyedOut c Φ b vs = some (.val v))
    (hv : v.asList? = some ts) (ht : t ∈ ts) :
    ∃ rows r, c.prog.parseRows vs.length vs = some rows ∧ r ∈ rows ∧ t = .ready (.inst r.1) := by
  unfold keyedOut at h
  obtain ⟨rows, hrows, h⟩ := Option.bind_eq_some_iff.mp h
  by_cases h1 : emptyParts rows ≠ [] ∨ (b = true ∧ ¬ Distinct rows)
  · simp only [h1, ↓reduceIte] at h
    unfold Ctx.raiseAll at h
    exact absurd rfl (violationOf_noVal h v)
  · simp only [h1, ↓reduceIte] at h
    by_cases hd : Distinct rows
    · simp only [hd, ↓reduceIte, Option.some.injEq] at h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Outcome.val.injEq] at h
        subst h
        simp [Value.asList?] at hv
      · simp only [↓reduceIte, Outcome.val.injEq] at h
        subst h
        simp only [Value.asList?, Option.some.injEq] at hv
        subst hv
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
        exact ⟨rows, r, hrows, hr, rfl⟩
    · simp only [hd, ↓reduceIte, Option.some.injEq, Outcome.val.injEq] at h
      subst h
      simp [Value.asList?] at hv

/-- The rows that `index` makes of what `KeysW` reads are instances of forced elements. -/
theorem keysW_rows :
    ∀ (ts : List Thunk) {rs : List Place} {os : List Outcome}, Late.KeysW w ts rs os →
      ∀ {vs : List Value}, os.mapM Outcome.value? = some vs → ∀ (fuel : Nat)
        {rows : List (Instance × List Value)}, w.ctx.prog.parseRows fuel vs = some rows →
        ∀ r ∈ rows, ∃ t ∈ ts, Late.ForceOut w t (.val (.inst r.1))
  | [], _, _, .nil, vs, hvs, fuel, rows, hrows => by
    simp at hvs; subst hvs
    cases fuel <;> simp [Program.parseRows] at hrows <;> subst hrows <;> simp
  | t :: rest, _, _, .cons (j := j) (ps := ps) (oks := oks) (os := os) hf hp hl _ hr,
      vs, hvs, fuel, rows, hrows => by
    obtain ⟨D, hD, hpl⟩ := QuerySimStepList.keyPlaces_length hp
    obtain ⟨vks, vrs, hvks, hvrs, hvsplit⟩ : ∃ vks vrs, oks.mapM Outcome.value? = some vks ∧
        os.mapM Outcome.value? = some vrs ∧ vs = .inst j :: (vks ++ vrs) := by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Outcome.value?] at hvs
      obtain ⟨-, rfl, us, hus, rfl⟩ := hvs
      obtain ⟨vks, vrs, h1, h2, rfl⟩ := QuerySimStepList.mapM_opt_append hus
      exact ⟨vks, vrs, h1, h2, rfl⟩
    have hlen : vks.length = D.key.length := by
      rw [QuerySimStepList.mapM_opt_length hvks, hl, hpl]
    subst hvsplit
    cases fuel with
    | zero => simp [Program.parseRows] at hrows
    | succ fuel =>
      simp only [Program.parseRows, Program.keyLen, hD, Option.map_some, Option.bind_some] at hrows
      have hnlt : ¬ (vks ++ vrs).length < D.key.length := by simp [hlen]
      simp only [hnlt, ↓reduceIte, Option.map_eq_some_iff] at hrows
      obtain ⟨rest', hrest, rfl⟩ := hrows
      rw [show (vks ++ vrs).drop D.key.length = vrs by rw [← hlen]; simp] at hrest
      intro r hrm
      rcases List.mem_cons.mp hrm with rfl | hrm
      · exact ⟨t, List.mem_cons_self, hf⟩
      · obtain ⟨t', ht', hF'⟩ := keysW_rows rest hr hvrs fuel hrest r hrm
        exact ⟨t', List.mem_cons_of_mem _ ht', hF'⟩
  | t :: rest, _, _, .none (o := o) _ hn _, vs, hvs, _, _, _ => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvs
    obtain ⟨v, hv, -⟩ := hvs
    cases o with
    | val x => exact absurd rfl (hn x)
    | violation _ _ => simp [Outcome.value?] at hv

/-- A ready element that is no instance (a supplied scalar, `ReadsSup.list`). -/
def SupScalar (t : Thunk) : Prop := ∃ x, t = .ready x ∧ ∀ r, x ≠ .inst r

/-- What a supplied value of the type of an element is: no list and no instance. -/
theorem readsSup_elem {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty} {E : Elem}
    {rv : ReqVal} {rr : List Place} {o : Outcome} (h : ReadsSup c M Φ i l Tm (.elem E) rv rr o)
    {u : Value} (ho : o = .val u) : u.asList? = none ∧ ∀ r, u ≠ .inst r := by
  generalize hT : Ty.elem E = T at h
  cases h with
  | wrong => exact absurd ho (raise_not_val _ _ _ u)
  | bool => cases ho; simp [Value.asList?]
  | num => cases ho; simp [Value.asList?]
  | text => cases ho; simp [Value.asList?]
  | amount _ _ _ hs =>
    subst ho
    obtain ⟨vs, -, hf⟩ := strict_val_of hs
    unfold suppliedOut at hf
    obtain ⟨qs, -, hf⟩ := Option.bind_eq_some_iff.mp hf
    split at hf
    · split at hf
      · simp only [Option.some.injEq, Outcome.val.injEq] at hf
        subst hf
        simp [Value.asList?]
      · exact absurd (Option.some.inj hf) (raise_not_val _ _ _ u)
    · cases hf
  | ratio _ hs =>
    subst ho
    obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp hs
    split at he
    · simp only [Outcome.val.injEq] at he
      subst he
      simp [Value.asList?]
    · subst he
      have hfl := primOut_flat hr
      refine ⟨flat_asList hfl, fun r' h' => ?_⟩
      subst h'
      exact hfl
  | range _ _ _ hs =>
    subst ho
    obtain ⟨vs, -, hf⟩ := strict_val_of hs
    unfold rangeOut at hf
    split at hf
    · simp only [Option.some.injEq, Outcome.val.injEq] at hf
      subst hf
      unfold orderedRange
      split <;> simp [Value.asList?]
    · cases hf
  | list => cases hT
  | rowsInst => cases hT
  | rowsRow => cases hT

theorem readsItems_noInst {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat} {Tm : Ty}
    {E : Elem} : ∀ (items : List ReqVal) {rs : List Place} {os : List Outcome},
      ReadsItems c M Φ i l Tm E items rs os → ∀ o ∈ os, ∀ u, o = .val u → ∀ r, u ≠ .inst r
  | [], _, _, .nil, o, ho, _, _, _ => by simp at ho
  | _ :: rest, _, _, .cons h hr, o, ho, u, hu, r => by
    rcases List.mem_cons.mp ho with rfl | ho
    · exact (readsSup_elem h hu).2 r
    · exact readsItems_noInst rest hr o ho u hu r

/-- The lists of a `given` that a request supplies: the rows it makes itself, or ready values that
are no instances. -/
theorem givenSupplied_lists {M : Memo} {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
    {m : MemberDecl} {rv : ReqVal} {rr : List Place} {v : Value}
    (hb : Φ.instance.argument l = none)
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hreq : w.ctx.req (Φ.instance.path ++ [.label l]) = some rv)
    (hR : ReadsSup w.ctx M Φ Φ.instance l m.ty m.ty rv rr (.val v)) {ts : List Thunk}
    (hv : v.asList? = some ts) :
    GivenRows w ⟨Φ, .given l fb⟩ v ∨ ∀ t ∈ ts, SupScalar t := by
  cases hTy : m.ty with
  | elem E =>
    rw [hTy] at hR
    have := (readsSup_elem hR rfl).1
    rw [this] at hv
    cases hv
  | list E =>
    rw [hTy] at hR
    generalize ho : (Outcome.val v) = o at hR
    cases hR with
    | wrong => exact absurd ho.symm (raise_not_val _ _ _ v)
    | list _ hI hs =>
      subst ho
      right
      obtain ⟨vs, hvs, hf⟩ := strict_val_of hs
      simp only [Option.some.injEq, Outcome.val.injEq] at hf
      subst hf
      simp only [Value.asList?, Option.some.injEq] at hv
      subst hv
      intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      obtain ⟨k, hk, hkx⟩ := List.mapM_option_mem hvs hx
      refine ⟨x, rfl, fun r => readsItems_noInst _ hI k hk x ?_ r⟩
      cases k with
      | val y => simp only [Outcome.value?, Option.some.injEq] at hkx; rw [hkx]
      | violation => simp [Outcome.value?] at hkx
    | rowsInst hS =>
      subst hS
      cases ho
      exact Or.inl (GivenRows.rowsInst hb hD hm hreq (Or.inl hTy))
    | rowsRow =>
      cases ho
      exact Or.inl (GivenRows.rowsInst hb hD hm hreq (Or.inr hTy))
  | keyed S ps =>
    rw [hTy] at hR
    generalize ho : (Outcome.val v) = o at hR
    cases hR with
    | wrong => exact absurd ho.symm (raise_not_val _ _ _ v)

/-- The instances of the rows of `index` of a list: the forced values of elements of the list
(`Keys`, `KeysW`), which `index` reads. -/
def KeyedFrom (w : Late.World) (ρ : Place) (t : Thunk) : Prop :=
  ∃ Φ l t' r, ρ = ⟨Φ, .index l⟩ ∧ t = .ready (.inst r) ∧ Late.MayRead' w ρ ⟨Φ, l⟩ ∧
    Late.ElemFrom w ⟨Φ, l⟩ t' ∧ Late.ForceOut w t' (.val (.inst r))

/-- **Rows 6 and 7.** An element of a list of a good place that may have a `present` source, in a world with no late read: an
element of the place by a rule that reads no list of the place (`ElemStep`), or of a list of rows
the place makes itself (`GivenRows`), or an instance of a row of `index`, forced from an element of
its list (`KeyedFrom`), or a supplied ready value that is no instance (`SupScalar`). -/
theorem fam_elem_list (F : FamWorld w A) (hc : ¬ w.cut) {ρ : Place} (hg : Late.GoodP w A ρ)
    (hm : Late.MayBePresent w ρ) {o : Outcome} (h : Late.MayOut w ρ o) {v : Value} (ho : o = .val v)
    {ts : List Thunk} (hv : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) :
    ElemStep w ρ t ∨ GivenRows w ρ v ∨ KeyedFrom w ρ t ∨ SupScalar t := by
  have hv' : v.asList? ≠ none := by rw [hv]; simp
  have hrig : ¬ v.Rigid := fun hr => hv' hr.asList_none
  by_cases hE : ElemExpr ρ.expr
  · subst ho
    exact absurd (elemExpr_noList F.sound F.hyp hg hE h) hv'
  cases h with
  | free _ _ hv'' => exact absurd (hv'' v ho) hrig
  | split _ _ _ hv'' => exact absurd (hv'' v ho) hrig
  | opened _ _ _ _ hv'' => exact absurd (hv'' v ho) hrig
  | unknown _ hv'' => exact absurd (hv'' v ho) hrig
  | pickFree _ _ _ hv'' => exact absurd (hv'' v ho) hrig
  | changing _ _ hv'' => exact absurd (hv'' v ho) hrig
  | element => exact absurd trivial hE
  | product => exact absurd trivial hE
  | lateMember hl => exact absurd hl.1 hc
  | pick hx => exact absurd (elemExpr_pick hx) hE
  | step hA hr =>
    cases hA with
    | supplied hb hD hm' hs hS =>
      cases hS with
      | shape => exact absurd ho (raise_not_val _ _ _ v)
      | rows hT =>
        cases ho
        exact Or.inr (Or.inl (GivenRows.supplied hb hD hm' hs hT))
    | openReads => exact absurd ho (raise_not_val _ _ _ v)
    | member hj hD hm' hM _ =>
      subst ho
      exact Or.inl (ElemStep.member hj hD hm' (Late.MayRead'.step (Late.AStep.member hj hD hm' hM fun h => absurd h.1 hc) hr
        (by simp)) (Late.ElemFrom.list (hr _ (by simp) _ hM) hv ht fun h => absurd h hc))
    | head => exact absurd trivial hE
    | tail => exact absurd trivial hE
    | found => exact absurd trivial hE
    | keys hx hl hvl hK hko =>
      have hx' := hx
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · exact absurd trivial hE
      · subst ho
        obtain ⟨vs, hvs, hf⟩ := strict_val_of hko
        obtain ⟨rows, r, hrows, hr', rfl⟩ := keyedOut_rows hf hv ht
        obtain ⟨t', ht', hfo⟩ := keysW_rows _ hK hvs _ hrows r hr'
        exact Or.inr (Or.inr (Or.inl ⟨_, _, t', r.1, rfl, rfl,
          Late.MayRead'.step (Late.AStep.keys hx' hl hvl hK hko fun h => hc h.1) hr List.mem_cons_self,
          Late.ElemFrom.list hl hvl ht' fun h => absurd h hc, hfo⟩))
    | step hs hE' hC _ =>
      have hrd := fun {r} (hm' : r ∈ _) => Late.MayRead'.step (Late.AStep.step hs hE' hC
        fun _ _ h => absurd h.1 hc) hr hm'
      cases hs with
      | boolean => exact absurd trivial hE
      | number => exact absurd trivial hE
      | text => exact absurd trivial hE
      | self => exact absurd trivial hE
      | «name» hD hm' hM =>
        subst ho
        exact Or.inl (ElemStep.pass (hrd (List.mem_singleton_self _)) trivial
          (Late.ElemFrom.list (hr _ (List.mem_singleton_self _) _ hM) hv ht fun h => absurd h hc))
      | binder => exact absurd trivial hE
      | project hj hD hm' hM =>
        subst ho
        exact Or.inl (ElemStep.member (hr _ (by simp) _ hj) hD hm' (hrd (by simp))
          (Late.ElemFrom.list (hr _ (by simp) _ hM) hv ht fun h => absurd h hc))
      | projectNone _ hn => exact absurd ho (hn v)
      | apply => exact absurd trivial hE
      | givenBound hb hF =>
        cases hF with
        | ready =>
          obtain ⟨e', Ψ', h'⟩ := good_argument hg hb
          cases h'
        | pending hM =>
          subst ho
          exact Or.inl (ElemStep.pass (hrd (List.mem_singleton_self _)) ⟨_, _, hb, rfl⟩
            (Late.ElemFrom.list (hr _ (List.mem_singleton_self _) _ hM) hv ht fun h => absurd h hc))
      | givenSupplied hb hD hm' hreq hR =>
        subst ho
        rcases givenSupplied_lists hb hD hm' hreq hR hv with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (h t ht)))
      | givenFallback hb hreq hM =>
        subst ho
        exact Or.inl (ElemStep.fallback hb hreq (hr _ (List.mem_singleton_self _) _ hM)
          (Late.ElemFrom.list (hr _ (List.mem_singleton_self _) _ hM) hv ht fun h => absurd h hc))
      | givenPresent => exact absurd ho (raise_not_val _ _ _ v)
      | unit => exact absurd trivial hE
      | sizeOf _ _ _ _ hso =>
        subst ho
        exact absurd (sizeOut_noList hso) hv'
      | prim => exact absurd trivial hE
      | range => exact absurd trivial hE
      | lower => exact absurd trivial hE
      | upper => exact absurd trivial hE
      | member => exact absurd trivial hE
      | and => exact absurd trivial hE
      | or => exact absurd trivial hE
      | choose hC =>
        subst ho
        rcases chooses_out hC with ⟨q, hq, hM, hf, hx⟩ | hn
        · refine Or.inl (ElemStep.pass (hrd hq) ⟨hf, ?_⟩ (Late.ElemFrom.list (hr _ hq _ hM) hv ht fun h => absurd h hc))
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (by simpa [List.map_reverse] using hx)
        · exact absurd rfl (hn v)
      | violate _ hvo =>
        subst ho
        obtain ⟨vs, -, hf⟩ := strict_val_of hvo
        exact absurd (Option.some.inj hf) (raise_not_val _ _ _ v)
      | list => exact absurd hm list_not_top
      | append hgt hao =>
        subst ho
        obtain ⟨x, y, rfl, hMx, hMy⟩ := gets_pair hgt
        obtain ⟨vs, hvs, hf⟩ := strict_val_of hao
        obtain ⟨a, b, rfl, rfl, rfl⟩ := mapM_pair hvs
        obtain ⟨a', b', hab, xa, yb, hxa, hyb, hmem⟩ := appendOut_mem hf hv
        cases hab
        rcases hmem _ ht with hin | hin
        · exact Or.inl (ElemStep.pass (hrd (by simp)) (Or.inl rfl)
            (Late.ElemFrom.list (hr _ (by simp) _ hMx) hxa hin fun h => absurd h hc))
        · exact Or.inl (ElemStep.pass (hrd (by simp)) (Or.inr rfl)
            (Late.ElemFrom.list (hr _ (by simp) _ hMy) hyb hin fun h => absurd h hc))
      | map => exact absurd hm (map_not_top F hg (hC _ _ rfl))
      | mapNone _ hn => exact absurd ho (hn v)
      | filter hl hvl _ hfo =>
        subst ho
        obtain ⟨vs, -, hf⟩ := strict_val_of hfo
        simp only [Option.some.injEq, Outcome.val.injEq] at hf
        subst hf
        simp only [Value.asList?, Option.some.injEq] at hv
        subst hv
        exact Or.inl (ElemStep.pass (hrd List.mem_cons_self) rfl
          (Late.ElemFrom.list (hr _ List.mem_cons_self _ hl) hvl (FIter.keep_mem ht) fun h => absurd h hc))
      | filterNone _ hn => exact absurd ho (hn v)
      | sort hl hvl _ hso =>
        subst ho
        obtain ⟨vs, -, hf⟩ := strict_val_of hso
        simp only [Option.some.injEq, Outcome.val.injEq] at hf
        subst hf
        simp only [Value.asList?, Option.some.injEq] at hv
        subst hv
        exact Or.inl (ElemStep.pass (hrd List.mem_cons_self) rfl
          (Late.ElemFrom.list (hr _ List.mem_cons_self _ hl) hvl (FIter.sortThunks_mem ht) fun h => absurd h hc))
      | sortNone _ hn => exact absurd ho (hn v)
      | find => exact absurd trivial hE
      | findNone => exact absurd trivial hE
      | any => exact absurd trivial hE
      | anyNone => exact absurd trivial hE
      | all => exact absurd trivial hE
      | allNone => exact absurd trivial hE
      | sum => exact absurd trivial hE
      | sumNone => exact absurd trivial hE
      | product => exact absurd trivial hE
      | productNone => exact absurd trivial hE
      | top hgt hto =>
        subst ho
        obtain ⟨x, y, rfl, hMx, -⟩ := gets_pair hgt
        obtain ⟨vs, hvs, hf⟩ := strict_val_of hto
        obtain ⟨a, b, rfl, rfl, rfl⟩ := mapM_pair hvs
        obtain ⟨a', n, hab, ts₀, ha, hmem⟩ := topOut_mem hf hv
        cases hab
        exact Or.inl (ElemStep.pass (hrd (by simp)) rfl
          (Late.ElemFrom.list (hr _ (by simp) _ hMx) ha (hmem _ ht) fun h => absurd h hc))
      | first => exact absurd trivial hE
      | firstEmpty => exact absurd trivial hE
      | firstNone => exact absurd trivial hE
      | last => exact absurd trivial hE
      | lastEmpty => exact absurd trivial hE
      | lastNone => exact absurd trivial hE
      | unique => exact absurd trivial hE
      | uniqueNone => exact absurd trivial hE
      | index hl hvl hK hio =>
        subst ho
        obtain ⟨vs, hvs, hf⟩ := strict_val_of hio
        obtain ⟨rows, r, hrows, hr', rfl⟩ := keyedOut_rows hf hv ht
        obtain ⟨t', ht', rt, hF, hsub⟩ := QuerySimStepList.keys_rows hK hvs _ hrows r hr'
        have hfo := (forceOutC_of_forces hF (fun x hx => List.mem_cons_of_mem _ (hsub x hx)) hr).1
        exact Or.inr (Or.inr (Or.inl ⟨_, _, t', r.1, rfl, rfl, hrd List.mem_cons_self,
          Late.ElemFrom.list (hr _ List.mem_cons_self _ hl) hvl ht' fun h => absurd h hc, hfo⟩))
      | indexNone _ hn => exact absurd ho (hn v)
      | lookup => exact absurd trivial hE

theorem givenRows_ready {ρ : Place} {v : Value} (h : GivenRows w ρ v) {ts : List Thunk}
    (hv : v.asList? = some ts) : ∀ t ∈ ts, ∃ x, t = .ready x := by
  cases h with
  | supplied =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    simp
  | rowsInst =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht
    exact ⟨_, rfl⟩

/-- **Row 6.** A pending element of a list of a good place that may have a `present` source is an
element of the place by a rule that reads no list of the place (`ElemStep`), in a world with no late
read. -/
theorem fam_pending (F : FamWorld w A) (hc : ¬ w.cut) {ρ : Place} (hg : Late.GoodP w A ρ)
    (hm : Late.MayBePresent w ρ) {v : Value} (h : Late.MayOut w ρ (.val v)) {ts : List Thunk}
    (hv : v.asList? = some ts) {e : Expr} {Ψ : Frame} (ht : Thunk.pending e Ψ ∈ ts) :
    ElemStep w ρ (.pending e Ψ) := by
  rcases fam_elem_list F hc hg hm h rfl hv ht with h | h | ⟨_, _, _, _, -, h, -⟩ | ⟨_, h, -⟩
  · exact h
  · obtain ⟨x, hx⟩ := givenRows_ready h hv _ ht
    cases hx
  · cases h
  · cases h

end Family

end QueryDepthW

end Lemma.Ir
