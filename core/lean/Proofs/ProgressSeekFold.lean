module
public import Proofs.ProgressBase
public import Proofs.ProgressLogicIter

/-! Progress (theorem 2): the forms that seek in a list (`find`, `any`, `all`, `first`, `last`, `top`)
and the folds (`sum`, `product`) have a step whose reads are below the place. -/

@[expose] public section

namespace Lemma.Ir

open Classical

theorem getJunction_exists' {M : Memo} (b : Bool) :
    ∀ ps : List Place, (∀ p ∈ ps, ∃ o, M p = some o) →
      ∃ rs os, GetJunction M b ps rs os ∧ ∀ r ∈ rs, r ∈ ps := by
  intro ps
  induction ps with
  | nil => intro _; exact ⟨[], [], GetJunction.nil, by simp⟩
  | cons p ps ih =>
    intro h
    obtain ⟨o, ho⟩ := h p (by simp)
    by_cases hb : o.IsBool b = true
    · exact ⟨[p], [o], GetJunction.hit ho hb, by simp⟩
    · obtain ⟨rs, os, hr, hs⟩ := ih fun q hq => h q (by simp [hq])
      refine ⟨p :: rs, o :: os, GetJunction.next ho (by simpa using hb) hr, ?_⟩
      intro r hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · simp
      · exact List.mem_cons_of_mem _ (hs r hr')


section

variable {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

/-- The operand of an operator with a body: an outcome in the memo, typed, and lower. -/
theorem PEnvB.operand_get (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e l b : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hb : e.bodyOp? = some (l, b)) :
    ∃ o, M ⟨Φ, l⟩ = some o ∧ OutTy c A Φ d Γ ns l o ∧ (Lower ⟨Φ, l⟩ π ∧ Fr ⟨Φ, l⟩) := by
  subst hπ
  obtain ⟨al, ab, E0, hpa, hat⟩ := operand_at E.setup h hb
  have hl := E.spec.operand Φ e l b d Γ ns a T M E.inv E.minv h hb
  obtain ⟨o, ho, hok⟩ := E.get (FramedG.of_typed ⟨d, Γ, al, ns, hat.1, hat.2.1, _, hat.2.2⟩) hl.2 hl.1
  exact ⟨o, ho, fun pa' T' hocc' ht' => hok.1 d Γ pa' ns T' hat.1 hocc' ht', hl⟩

/-- The outcome of a value that is a list of a type: its elements, with their types, and the type of
the value for every typing of the operand. -/
theorem list_val {Φ : Frame} {d : Nat} {Γ : Scope} {ns : List Nat} {l : Expr} {o : Outcome}
    {El : Elem} {pa : Ann} (hocc : Occ c.prog A d Γ ns l pa) (hl : Typed c.prog Γ l (.list El))
    (hty : OutTy c A Φ d Γ ns l o) {v : Value} (hv : o = .val v) :
    ∃ ts, v.asList? = some ts ∧ (∀ t ∈ ts, ThunkTy c.prog A Φ t (.elem El) 0) ∧
      ValOk c A Φ d Γ ns l v := by
  subst hv
  have h1 : ValTy c.prog A Φ v (.list El) pa.length := hty pa _ hocc hl
  obtain ⟨ts, hts, -, hth⟩ := h1.asList
  exact ⟨ts, hts, hth, fun al T hocc' ht' => hty al T hocc' ht'⟩

/-- Forcing a thunk of a list in the memo: the places it reads are below the place. -/
theorem PEnvB.force_exists (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e l : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty} {v : Value} {ts : List Thunk} {El : Elem}
    (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (he : e = .first l ∨ e = .last l ∨ e = .unique l ∨ e = .index l ∨ ∃ cond, e = .find l cond)
    (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : ValOk c A Φ d Γ ns l v) (hva : v.asList? = some ts)
    {t : Thunk} (ht : t ∈ ts) (hth : ThunkTy c.prog A Φ t (.elem El) 0) :
    ∃ rt o, Forces M t rt o ∧ ∀ r ∈ rt, Lower r π ∧ Fr r := by
  subst hπ
  cases t with
  | ready v' => exact ⟨[], .val v', Forces.ready, by simp⟩
  | pending e' Φ' =>
    cases hth with
    | pending hf ho ht' _ _ =>
      have hlow := E.spec.element Φ e l d Γ ns a T M E.inv E.minv v ts e' Φ' h he E.memo hl hv hva ht
      obtain ⟨o, ho', -⟩ := E.get (FramedG.of_typed ⟨_, _, _, _, hf, ho, _, ht'⟩) hlow.2 hlow.1
      refine ⟨[⟨Φ', e'⟩], o, Forces.pending ho', ?_⟩
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact hlow

/-- The places of the bodies at the elements of a list are read, and their outcomes are typed. -/
theorem PEnvB.body_gets (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e l b : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty} {v : Value} {ts : List Thunk} {E0 : Elem}
    {T0 : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T) (hb : e.bodyOp? = some (l, b))
    (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : ValOk c A Φ d Γ ns l v) (hva : v.asList? = some ts)
    (hth : ∀ t ∈ ts, ThunkTy c.prog A Φ t (.elem E0) 0) (hlT : Typed c.prog Γ l (.list E0))
    (hbT : Typed c.prog (Γ.push (.elem E0)) b T0) :
    ∃ os, Gets M (elementPlaces e Φ ts b) os ∧ (∀ r ∈ elementPlaces e Φ ts b, Lower r π ∧ Fr r) ∧
      ∃ ab : Ann, ∀ o ∈ os, ∀ T', Typed c.prog (Γ.push (.elem E0)) b T' →
        ∃ Φ', OutcomeTy c.prog A Φ' T' ab.length o := by
  subst hπ
  obtain ⟨al, ab, E1, hpa, -⟩ := operand_at E.setup h hb
  have hoccb : Occ c.prog A d (Γ.push (.elem E0)) (0 :: ns) b ab :=
    Occ.body h.2.1 hb hpa hlT hbT
  have hbw : ∀ T' ∈ Γ.binders, T'.WF c.prog Γ.definition := by
    cases h.1 with
    | mk hw' _ _ _ _ _ => exact hw'
  have hwE : Ty.WF c.prog Γ.definition (.elem E0) :=
    infra.typedWF c A L Γ l (.list E0) E.setup hbw hlT
  have hP : ∀ p ∈ elementPlaces e Φ ts b, (Lower p ⟨Φ, e⟩ ∧ Fr p) ∧ ∃ o, M p = some o ∧
      ∃ Φ', ∀ T', Typed c.prog (Γ.push (.elem E0)) b T' →
        OutcomeTy c.prog A Φ' T' ab.length o := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hp
    have hfr := infra.frameExtend c.prog A Φ Γ ns e ts[i] (.elem E0) 0 (i + 1) h.1
      (hth _ (List.getElem_mem hi)) hwE
    have hlow := E.spec.body Φ e l b d Γ ns a T M E.inv E.minv v ts ts[i] i h hb E.memo hl hv hva
      (List.getElem?_eq_getElem hi)
    obtain ⟨o, ho, hok⟩ := E.get (FramedG.of_typed ⟨_, _, _, _, hfr, hoccb, _, hbT⟩) hlow.2 hlow.1
    exact ⟨hlow, o, ho, _, fun T' ht' => hok.1 _ _ _ _ _ hfr hoccb ht'⟩
  obtain ⟨os, hG⟩ := gets_exists fun p hp => (hP p hp).2.imp fun o ho => ho.1
  refine ⟨os, hG, fun r hr => (hP r hr).1, ab, ?_⟩
  intro o ho T' hT'
  obtain ⟨p, hp, hm⟩ := hG.mem_out o ho
  obtain ⟨-, o', ho', Φ', hty⟩ := hP p hp
  rw [hm] at ho'
  cases ho'
  exact ⟨Φ', hty T' hT'⟩

end


theorem foldOut_isSome (c : Ctx) (Φ : Frame) (op : Op) (T : Elem)
    (hop : opType op [(T, none), (T, none)] = some T) :
    ∀ (vs : List Value) (acc : Value), acc.OfElem T → (∀ v ∈ vs, v.OfElem T) →
      ∃ o, foldOut c Φ op acc vs = some o := by
  intro vs
  induction vs with
  | nil => intro acc _ _; exact ⟨.val acc, by simp [foldOut]⟩
  | cons v vs ih =>
    intro acc hacc hvs
    have hv : v.OfElem T := hvs v (by simp)
    have hops : Operands [acc, v] [T, T] [none, none] := by
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro p hp
        simp at hp
        rcases hp with rfl | rfl <;> assumption
      · intro p hp q hq
        simp at hp
        rcases hp with rfl | rfl <;> simp at hq
    obtain ⟨res, hres, hok⟩ := primitiveSound c.δ op [acc, v] [T, T] [none, none] T hops hop
    unfold foldOut
    rw [hres]
    cases res with
    | ok r' => exact ih r' (hok r' rfl) (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
    | error cause => exact ⟨_, rfl⟩

section

variable {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

/-- A fold over the elements of a list: the step exists, with the operand and the bodies read. -/
theorem fold_step (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e l b : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} {T0 : Ty} {Ty0 : Elem} {Ee : Elem}
    (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T0) (hb : e.bodyOp? = some (l, b))
    (hlT : Typed c.prog Γ l (.list Ee)) (hbT : Typed c.prog (Γ.push (.elem Ee)) b (.elem Ty0))
    (hT : Ty0 = .number ∨ ∃ m, Ty0 = .measure m)
    {f : List Value → Option Outcome}
    (hf : ∀ vs, (∀ v ∈ vs, v.OfElem Ty0) → ∃ o, f vs = some o)
    (hstep : ∀ (v : Value) (ts : List Thunk) (os : List Outcome) (o : Outcome),
      M ⟨Φ, l⟩ = some (.val v) → v.asList? = some ts → Gets M (elementPlaces e Φ ts b) os →
      strict os f = some o → Step c M π (⟨Φ, l⟩ :: elementPlaces e Φ ts b) o)
    (hnone : ∀ o, M ⟨Φ, l⟩ = some o → o.NoValue → Step c M π [⟨Φ, l⟩] o) :
    ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  obtain ⟨o, ho, hty, hlow⟩ := E.operand_get hπ h hb
  obtain ⟨al, ab, E1, hpa, hat⟩ := operand_at E.setup h hb
  cases o with
  | violation S hS =>
    refine ⟨_, _, hnone _ ho (by intro v hv; cases hv), ?_⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hlow
  | val v =>
    obtain ⟨ts, hva, hth, hv⟩ := list_val hat.2.1 hlT hty rfl
    obtain ⟨os, hG, hlows, ab', htyp⟩ := E.body_gets hπ h hb ho hv hva hth hlT hbT
    have hex : ∃ o, strict os f = some o := by
      refine strict_exists fun vs hvs => hf vs ?_
      intro x hx
      have hxo := (mapM_value hvs).2 x hx
      obtain ⟨Φ', hty'⟩ := htyp _ hxo _ hbT
      exact FFold.valTy_scalar hT hty'
    obtain ⟨o', ho'⟩ := hex
    refine ⟨_, o', hstep v ts os o' ho hva hG ho', ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hlow
    · exact hlows r hr

end


theorem stepEx_fold {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop}
    {π : Place} {M : Memo} (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.fold e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  subst hπ
  obtain ⟨T', -, hP⟩ := Typed.principal h.2.2
  cases e with
  | sum l b ty =>
    cases hP with
    | sum hlT hbT hT hw =>
      refine fold_step (f := sumOut c Φ ty) E rfl h rfl hlT hbT hT ?_ ?_ ?_
      · intro vs hvs
        have hT' : ty = .number ∨ ∃ m, ty = .measure m ∧ m.WF c.prog := by
          rcases hT with rfl | ⟨m, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨m, rfl, hw⟩
        obtain ⟨z, hz⟩ : ∃ z, zeroOf ty = some z := by
          rcases hT with rfl | ⟨m, rfl⟩
          · exact ⟨_, rfl⟩
          · cases m <;> exact ⟨_, rfl⟩
        obtain ⟨o, ho⟩ := foldOut_isSome c Φ .add ty (FFold.opType_add hT') vs z
          (FFold.zeroOf_ofElem hz) hvs
        exact ⟨o, by simp [sumOut, hz, ho]⟩
      · intro v ts os o hl hva hG ho
        exact Step.sum hl hva hG ho
      · intro o ho hn
        exact Step.sumNone ho hn
  | product l b =>
    cases hP with
    | product hlT hbT hT =>
      rename_i Ee T0
      refine fold_step (f := productOut c Φ) E rfl h rfl hlT hbT ?_ ?_ ?_ ?_
      · rcases hT with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨_, rfl⟩
      · intro vs hvs
        cases vs with
        | nil => exact ⟨_, rfl⟩
        | cons v vs =>
          obtain ⟨o, ho⟩ := foldOut_isSome c Φ .mul T0 (FFold.opType_mul hT) vs v
            (hvs v (by simp)) (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
          exact ⟨o, by simpa [productOut] using ho⟩
      · intro v ts os o hl hva hG ho
        exact Step.product hl hva hG ho
      · intro o ho hn
        exact Step.productNone ho hn
  | _ => exact hf.elim


section

variable {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

theorem gets_defined {ps : List Place} {os : List Outcome} (h : Gets M ps os) :
    ∀ p ∈ ps, ∃ o, M p = some o := by
  induction h with
  | nil => intro p hp; simp at hp
  | cons hm _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, hm⟩
    · exact ih p hp

/-- A part: its typing, outcome, and that it is lower. -/
theorem PEnvB.part_info (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e p : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) (hna : ∀ f n args, e ≠ .apply f n args)
    (hp : p ∈ e.parts) :
    ∃ (o : Outcome) (pa : Ann) (Tp : Ty), At c A Φ p d Γ ns pa Tp ∧ M ⟨Φ, p⟩ = some o ∧
      OutTy c A Φ d Γ ns p o ∧ (Lower ⟨Φ, p⟩ π ∧ Fr ⟨Φ, p⟩) := by
  obtain ⟨pa, Tp, hat⟩ := part_at E.setup h hn hg hp
  have hl : Lower ⟨Φ, p⟩ π ∧ Fr ⟨Φ, p⟩ := by subst hπ; exact E.spec.part Φ e p d Γ ns a T M E.inv E.minv h hn hg hna hp
  obtain ⟨o, ho, hok⟩ := E.get (FramedG.of_typed ⟨d, Γ, pa, ns, hat.1, hat.2.1, Tp, hat.2.2⟩) hl.2 hl.1
  exact ⟨o, pa, Tp, hat, ho, fun pa' T' hocc' ht' => hok.1 d Γ pa' ns T' hat.1 hocc' ht', hl⟩

/-- The body of an operator at an element of a list: an outcome, typed, and lower. -/
theorem PEnvB.body_at (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e l b : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty} {v : Value} {ts : List Thunk} {E0 : Elem}
    {T0 : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T) (hb : e.bodyOp? = some (l, b))
    (hl : M ⟨Φ, l⟩ = some (.val v)) (hv : ValOk c A Φ d Γ ns l v) (hva : v.asList? = some ts)
    (hth : ∀ t ∈ ts, ThunkTy c.prog A Φ t (.elem E0) 0) (hlT : Typed c.prog Γ l (.list E0))
    (hbT : Typed c.prog (Γ.push (.elem E0)) b T0) :
    ∃ ab : Ann, ∀ (j : Nat) (t : Thunk), ts[j]? = some t →
      (Lower ⟨Φ.extend e t (j + 1), b⟩ π ∧ Fr ⟨Φ.extend e t (j + 1), b⟩) ∧ ∃ o, M ⟨Φ.extend e t (j + 1), b⟩ = some o ∧
        ∀ T', Typed c.prog (Γ.push (.elem E0)) b T' → ∃ Φ', OutcomeTy c.prog A Φ' T' ab.length o := by
  subst hπ
  obtain ⟨al, ab, E1, hpa, -⟩ := operand_at E.setup h hb
  have hoccb : Occ c.prog A d (Γ.push (.elem E0)) (0 :: ns) b ab :=
    Occ.body h.2.1 hb hpa hlT hbT
  have hbw : ∀ T' ∈ Γ.binders, T'.WF c.prog Γ.definition := by
    cases h.1 with
    | mk hw' _ _ _ _ _ => exact hw'
  have hwE : Ty.WF c.prog Γ.definition (.elem E0) :=
    infra.typedWF c A L Γ l (.list E0) E.setup hbw hlT
  refine ⟨ab, fun j t hj => ?_⟩
  have hjl : j < ts.length := (List.getElem?_eq_some_iff.mp hj).1
  have htj : ts[j] = t := (List.getElem?_eq_some_iff.mp hj).2
  have hfr := infra.frameExtend c.prog A Φ Γ ns e t (.elem E0) 0 (j + 1) h.1
    (hth _ (List.mem_of_getElem? hj)) hwE
  have hlow := E.spec.body Φ e l b d Γ ns a T M E.inv E.minv v ts t j h hb E.memo hl hv hva hj
  obtain ⟨o, ho, hok⟩ := E.get (FramedG.of_typed ⟨_, _, _, _, hfr, hoccb, _, hbT⟩) hlow.2 hlow.1
  exact ⟨hlow, o, ho, fun T' ht' => ⟨_, hok.1 _ _ _ _ _ hfr hoccb ht'⟩⟩

theorem finds_exists {c : Ctx} {M : Memo} {op : Expr} {Φ : Frame} {cond : Expr}
    (Q : Place → Prop) :
    ∀ (ts : List Thunk) (k : Nat),
      (∀ j t, ts[j]? = some t → ∃ o, M ⟨Φ.extend op t (j + k), cond⟩ = some o ∧
        Q ⟨Φ.extend op t (j + k), cond⟩ ∧
        (o.NoValue ∨ o = .val (.bool true) ∨ o = .val (.bool false))) →
      (∀ t ∈ ts, ∃ rt o', Forces M t rt o' ∧ ∀ r ∈ rt, Q r) →
      ∃ rs o, Finds c M op Φ cond k ts rs o ∧ ∀ r ∈ rs, Q r := by
  intro ts
  induction ts with
  | nil => intro k _ _; exact ⟨[], c.raise Φ (.match_ []), Finds.nil, by simp⟩
  | cons t rest ih =>
    intro k hc hf
    obtain ⟨o, hm, hq, hcl⟩ := hc 0 t (by simp)
    simp only [Nat.zero_add] at hm hq
    rcases hcl with hn | rfl | rfl
    · refine ⟨_, o, Finds.other hm hn, ?_⟩
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact hq
    · obtain ⟨rt, o', hfo, hq'⟩ := hf t (by simp)
      refine ⟨_, o', Finds.isTrue hm hfo, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hq
      · exact hq' r hr
    · obtain ⟨rs, o', hF, hq'⟩ := ih (k + 1)
        (fun j t' hj => by
          have := hc (j + 1) t' (by simpa using hj)
          rwa [show j + 1 + k = j + (k + 1) by omega] at this)
        (fun t' ht' => hf t' (List.mem_cons_of_mem _ ht'))
      refine ⟨_, o', Finds.isFalse hm hF, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hq
      · exact hq' r hr

end


theorem bool_class {P : Program} {A : Annotations} {Φ : Frame} {n : Nat} {o : Outcome}
    (h : OutcomeTy P A Φ (.elem .boolean) n o) :
    o.NoValue ∨ o = .val (.bool true) ∨ o = .val (.bool false) := by
  cases o with
  | violation S hS => exact Or.inl (by intro v hv; cases hv)
  | val v =>
    have h' : ValTy P A Φ v (.elem .boolean) n := h
    cases h' with
    | scalar hv =>
      cases v <;> simp only [Value.OfElem] at hv
      rename_i b
      cases b
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)

section

variable {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

/-- `any` and `all`: the places of the conditions are read up to the one that decides. -/
theorem junction_step (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e l b : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} {T0 : Ty} {Ee : Elem}
    (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T0) (hb : e.bodyOp? = some (l, b))
    (hlT : Typed c.prog Γ l (.list Ee)) (hbT : Typed c.prog (Γ.push (.elem Ee)) b (.elem .boolean))
    (bs : Bool)
    (hstep : ∀ (v : Value) (ts : List Thunk) (rs : List Place) (os : List Outcome) (o : Outcome),
      M ⟨Φ, l⟩ = some (.val v) → v.asList? = some ts →
      GetJunction M bs (elementPlaces e Φ ts b) rs os → junction bs os = some o →
      Step c M π (⟨Φ, l⟩ :: rs) o)
    (hnone : ∀ o, M ⟨Φ, l⟩ = some o → o.NoValue → Step c M π [⟨Φ, l⟩] o) :
    ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  obtain ⟨o, ho, hty, hlow⟩ := E.operand_get hπ h hb
  obtain ⟨al, ab, E1, hpa, hat⟩ := operand_at E.setup h hb
  cases o with
  | violation S hS =>
    refine ⟨_, _, hnone _ ho (by intro v hv; cases hv), ?_⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hlow
  | val v =>
    obtain ⟨ts, hva, hth, hv⟩ := list_val hat.2.1 hlT hty rfl
    obtain ⟨ab', hat'⟩ := E.body_at hπ h hb ho hv hva hth hlT hbT
    have hP : ∀ p ∈ elementPlaces e Φ ts b, (Lower p π ∧ Fr p) ∧ ∃ o, M p = some o := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hp
      obtain ⟨hl', o, ho', -⟩ := hat' i ts[i] (List.getElem?_eq_getElem hi)
      exact ⟨hl', o, ho'⟩
    obtain ⟨rs, os, hJ, hsub⟩ := getJunction_exists' (M := M) bs _ fun p hp => (hP p hp).2
    obtain ⟨o', ho'⟩ := junction_isSome bs os
    refine ⟨_, o', hstep v ts rs os o' ho hva hJ ho', ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hlow
    · exact (hP r (hsub r hr)).1

end


theorem stepEx_seek {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop}
    {π : Place} {M : Memo} (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat}
    {Γ : Scope} {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.seek e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  subst hπ
  obtain ⟨T', -, hP⟩ := Typed.principal h.2.2
  cases e with
  | any l b =>
    cases hP with
    | any hlT hbT =>
      refine junction_step E rfl h rfl hlT hbT true ?_ ?_
      · intro v ts rs os o hl hva hJ ho
        exact Step.any hl hva hJ ho
      · intro o ho hn
        exact Step.anyNone ho hn
  | all l b =>
    cases hP with
    | all hlT hbT =>
      refine junction_step E rfl h rfl hlT hbT false ?_ ?_
      · intro v ts rs os o hl hva hJ ho
        exact Step.all hl hva hJ ho
      · intro o ho hn
        exact Step.allNone ho hn
  | find l cond =>
    cases hP with
    | find hlT hcT =>
      obtain ⟨o, ho, hty, hlow⟩ := E.operand_get rfl h (e := .find l cond) rfl
      obtain ⟨al, ab, E1, hpa, hat⟩ := operand_at E.setup h (e := .find l cond) rfl
      cases o with
      | violation S hS =>
        refine ⟨_, _, Step.findNone ho (by intro v hv; cases hv), ?_⟩
        intro r hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact hlow
      | val v =>
        obtain ⟨ts, hva, hth, hv⟩ := list_val hat.2.1 hlT hty rfl
        obtain ⟨ab', hat'⟩ := E.body_at rfl h (e := .find l cond) rfl ho hv hva hth hlT hcT
        obtain ⟨rs, o', hF, hq⟩ := finds_exists (c := c) (M := M) (op := .find l cond) (Φ := Φ)
          (cond := cond) (fun r => Lower r ⟨Φ, .find l cond⟩ ∧ Fr r) ts 1
          (fun j t hj => by
            obtain ⟨hl', o1, ho1, hty1⟩ := hat' j t hj
            obtain ⟨Φ', hty2⟩ := hty1 _ hcT
            exact ⟨o1, ho1, hl', bool_class hty2⟩)
          (fun t ht => E.force_exists rfl h
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨cond, rfl⟩)))) ho hv hva ht (hth t ht))
        refine ⟨_, o', Step.find ho hva hF, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hlow
        · exact hq r hr
  | first l =>
    cases hP with
    | first hlT =>
      obtain ⟨o, pa, Tp, hat, ho, hty, hlow⟩ :=
        E.part_info (e := .first l) (p := l) rfl h (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) (fun f n args h => by simp at h)
          (by simp [Expr.parts])
      cases o with
      | violation S hS =>
        refine ⟨_, _, Step.firstNone ho (by intro v hv; cases hv), ?_⟩
        intro r hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact hlow
      | val v =>
        obtain ⟨ts, hva, hth, hv⟩ := list_val hat.2.1 hlT hty rfl
        cases ts with
        | nil =>
          refine ⟨_, _, Step.firstEmpty ho hva, ?_⟩
          intro r hr
          simp only [List.mem_singleton] at hr
          subst hr
          exact hlow
        | cons t ts =>
          obtain ⟨rt, o', hfo, hq⟩ := E.force_exists rfl h (Or.inl rfl) ho hv hva
            (List.mem_cons_self) (hth t (List.mem_cons_self))
          refine ⟨_, o', Step.first ho hva hfo, ?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hlow
          · exact hq r hr
  | last l =>
    cases hP with
    | last hlT =>
      obtain ⟨o, pa, Tp, hat, ho, hty, hlow⟩ :=
        E.part_info (e := .last l) (p := l) rfl h (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) (fun f n args h => by simp at h)
          (by simp [Expr.parts])
      cases o with
      | violation S hS =>
        refine ⟨_, _, Step.lastNone ho (by intro v hv; cases hv), ?_⟩
        intro r hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact hlow
      | val v =>
        obtain ⟨ts, hva, hth, hv⟩ := list_val hat.2.1 hlT hty rfl
        cases hg : ts.getLast? with
        | none =>
          have : ts = [] := List.getLast?_eq_none_iff.mp hg
          subst this
          refine ⟨_, _, Step.lastEmpty ho hva, ?_⟩
          intro r hr
          simp only [List.mem_singleton] at hr
          subst hr
          exact hlow
        | some t =>
          have hmem : t ∈ ts := List.mem_of_getLast? hg
          obtain ⟨rt, o', hfo, hq⟩ := E.force_exists rfl h (Or.inr (Or.inl rfl)) ho hv hva hmem
            (hth t hmem)
          refine ⟨_, o', Step.last ho hva hg hfo, ?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact hlow
          · exact hq r hr
  | top l n =>
    cases hP with
    | top hlT hnT =>
      obtain ⟨o1, pa1, Tp1, hat1, ho1, hty1, hlow1⟩ :=
        E.part_info (e := .top l n) (p := l) rfl h (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) (fun f n args h => by simp at h)
          (by simp [Expr.parts])
      obtain ⟨o2, pa2, Tp2, hat2, ho2, hty2, hlow2⟩ :=
        E.part_info (e := .top l n) (p := n) rfl h (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) (fun f n args h => by simp at h)
          (by simp [Expr.parts])
      have hG : Gets M [⟨Φ, l⟩, ⟨Φ, n⟩] [o1, o2] := Gets.cons ho1 (Gets.cons ho2 Gets.nil)
      have hex : ∃ o, strict [o1, o2] (topOut c Φ) = some o := by
        refine strict_exists fun vs hvs => ?_
        obtain ⟨va, vb, rfl, rfl, rfl⟩ := mapM_value_two hvs
        have h1 : ValTy c.prog A Φ va (.list _) pa1.length := hty1 pa1 _ hat1.2.1 hlT
        have h2 : ValTy c.prog A Φ vb (.elem .number) pa2.length := hty2 pa2 _ hat2.2.1 hnT
        obtain ⟨ts, hts, -⟩ := h1.asList
        cases h2 with
        | scalar hv =>
          cases vb <;> simp only [Value.OfElem] at hv
          rename_i q
          simp only [topOut, hts, Option.map_some]
          exact ⟨_, rfl⟩
      obtain ⟨o, ho⟩ := hex
      refine ⟨_, o, Step.top hG ho, ?_⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hlow1
      · exact hlow2
  | _ => exact hf.elim

end Lemma.Ir
