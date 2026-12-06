module
public import Proofs.ProgressBase

/-! Progress (theorem 2): the step of the forms that read nothing or little (literals, `self`,
`violate`, a list literal, an application), of a member, a binder and a projection, and of the place of
the size of a unit. -/

@[expose] public section

namespace Lemma.Ir

open Classical

variable {c : Ctx} {A : Annotations} {L : Limits} {Lower : Place → Place → Prop} {Fr : Place → Prop} {Inv : Memo → Place → Prop} {π : Place}
  {M : Memo}

theorem stepEx_leaf (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.leaf e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  subst hπ
  cases e with
  | boolean b => exact ⟨[], _, Step.boolean, by simp⟩
  | number q => exact ⟨[], _, Step.number, by simp⟩
  | text s => exact ⟨[], _, Step.text, by simp⟩
  | self => exact ⟨[], _, Step.self, by simp⟩
  | list es ty => exact ⟨[], _, Step.list, by simp⟩
  | violate g es ty =>
    obtain ⟨out, hout⟩ := E.parts_out rfl h (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) (fun f n args h => by simp at h)
    have hg : Gets M (es.map fun e => (⟨Φ, e⟩ : Place)) (es.map out) :=
      gets_map fun p hp => (hout p (by simpa [Expr.parts] using hp)).1
    obtain ⟨o, ho⟩ : ∃ o, strict (es.map out) (fun vs => some (c.raise Φ (.stated g vs))) = some o :=
      strict_exists fun vs _ => ⟨_, rfl⟩
    refine ⟨_, o, Step.violate hg ho, ?_⟩
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact E.spec.part Φ _ x d Γ ns a T M E.inv E.minv h (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) (fun f n args h => by simp at h)
      (by simpa [Expr.parts] using hx)
  | _ => exact hf.elim

theorem stepEx_apply (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.apply e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  subst hπ
  cases e with
  | apply f n args => exact ⟨[], _, Step.apply, by simp⟩
  | _ => exact hf.elim


theorem memberTy_some {P : Program} {d l : Nat} {T : Ty} (h : P.memberTy d l = some T) :
    ∃ (D : Definition) (m : MemberDecl), P.definitions[d]? = some D ∧ D.member l = some m ∧
      m.ty = T := by
  unfold Program.memberTy at h
  cases hD : P.definitions[d]? with
  | none => simp [hD] at h
  | some D =>
    cases hm : D.member l with
    | none => simp [hD, hm] at h
    | some m =>
      simp only [hD, hm, Option.bind_some, Option.map_some, Option.some.injEq] at h
      exact ⟨D, m, rfl, hm, h⟩

theorem stepEx_read (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.read e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  subst hπ
  have hh := h
  obtain ⟨hF, hocc, ht⟩ := h
  obtain ⟨T', -, hP⟩ := Typed.principal ht
  cases hFr : hF with
  | mk hw hi hd hlen hn hb =>
  cases hP with
  | @name l T0 hT =>
    obtain ⟨D, m, hD, hm, -⟩ := memberTy_some hT
    rw [← hd] at hD
    obtain ⟨hmem, hlab⟩ := member_mem_label hm
    subst hlab
    have hfr := framed_member_place infra E.setup hi hD hmem
    have hlow := E.spec.name Φ _ D m d Γ ns a T M E.inv E.minv hh hD hm
    obtain ⟨o, ho, -⟩ := E.get (FramedG.of_typed hfr) hlow.2 hlow.1
    exact ⟨_, o, Step.name hD hm ho, by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact hlow⟩
  | binder hT =>
    rename_i k
    have hk : k < Φ.binders.length := by
      rw [hlen]; exact (List.getElem?_eq_some_iff.mp hT).1
    have hkn : k < ns.length := by
      rw [hn]; exact (List.getElem?_eq_some_iff.mp hT).1
    have ht0 : Φ.binders[k]? = some Φ.binders[k] := List.getElem?_eq_getElem hk
    have hnk : ns[k]? = some ns[k] := List.getElem?_eq_getElem hkn
    have hth : ThunkTy c.prog A Φ Φ.binders[k] T' ns[k] := hb _ (zip3_of_getElem ht0 hT hnk)
    cases hbk : Φ.binders[k] with
    | ready v => exact ⟨[], _, Step.binder ht0 (by rw [hbk]; exact Forces.ready), by simp⟩
    | pending e' Φ' =>
      rw [hbk] at hth ht0
      cases hth with
      | pending hf' ho' ht' hl' htr =>
        have hlow := E.spec.binder Φ k e' Φ' d Γ ns a T T' ns[k] M E.inv E.minv ⟨hF, hocc, ht⟩ ht0 hT hnk
          (ThunkTy.pending hf' ho' ht' hl' htr)
        obtain ⟨o, ho, -⟩ := E.get (FramedG.of_typed ⟨_, _, _, _, hf', ho', _, ht'⟩) hlow.2 hlow.1
        exact ⟨_, o, Step.binder ht0 (Forces.pending ho), by simpa using hlow⟩
  | project he hm hw =>
    rename_i e1 l ss
    have hpt : e1 ∈ (Expr.project e1 l ss T').parts := by simp [Expr.parts]
    obtain ⟨pa, Tp, hat⟩ := part_at E.setup hh (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) hpt
    obtain ⟨o1, ho1, hty⟩ := E.part_get rfl hh (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) (fun f n args h => by simp at h) hpt
    have hl1 : Lower ⟨Φ, e1⟩ ⟨Φ, .project e1 l ss T'⟩ ∧ Fr ⟨Φ, e1⟩ :=
      E.spec.part Φ _ e1 d Γ ns a T M E.inv E.minv hh (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven]) (fun f n args h => by simp at h) hpt
    cases o1 with
    | violation S hS =>
      exact ⟨_, _, Step.projectNone ho1 (by intro v; simp), by simpa using hl1⟩
    | val v =>
      have hv : ValTy c.prog A Φ v (.elem (.inst ss)) pa.length := hty pa _ hat.2.1 he
      cases hv with
      | scalar h' => exact absurd h' (by simp [Value.OfElem])
      | @inst _ j _ _ hij hs =>
        obtain ⟨T1, hT1, hsub⟩ := hm _ hs
        obtain ⟨D, mm, hD, hmm, -⟩ := memberTy_some hT1
        obtain ⟨hmem, hlab⟩ := member_mem_label hmm
        subst hlab
        have hfr := framed_member_place infra E.setup hij hD hmem
        have hvok : ValOk c A Φ d Γ ns e1 (.inst j) := by
          intro al T'' hocc' ht''
          exact hty al T'' hocc' ht''
        have hlow := E.spec.project Φ e1 mm.label ss T' d Γ ns a T M E.inv E.minv j D mm hh E.memo ho1 hij hvok
          hD hmm
        obtain ⟨o, ho, -⟩ := E.get (FramedG.of_typed hfr) hlow.2 hlow.1
        refine ⟨_, o, Step.project ho1 hD hmm ho, ?_⟩
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hl1
        · exact hlow
  | _ => exact hf.elim

theorem numOf_of_sizeTy {P : Program} {A : Annotations} {Φ : Frame} {v : Value} {m n : Nat}
    (h : ValTy P A Φ v (P.sizeTy m) n) : ∃ q, numOf v = some q := by
  unfold Program.sizeTy at h
  split at h
  · cases h with
    | scalar h =>
      cases v <;> simp only [Value.OfElem] at h
      rename_i q m'
      exact ⟨q, rfl⟩
  · cases h with
    | scalar h =>
      cases v <;> simp only [Value.OfElem] at h
      rename_i q
      exact ⟨q, rfl⟩

theorem sizeOut_isSome {c : Ctx} {Φ : Frame} {m u : Nat} {oe : Outcome}
    (h : ∀ v, oe = .val v → ∃ q, numOf v = some q) : ∃ o, sizeOut c Φ m u oe = some o := by
  cases oe with
  | violation S hS => exact ⟨_, rfl⟩
  | val v =>
    obtain ⟨q, hq⟩ := h v rfl
    simp only [sizeOut, hq]
    split <;> exact ⟨_, rfl⟩

/-- The place of the size of a unit. It has a step when the table of the definition of the instance
has the unit (`hsz`): the framed places of sizes (`FramedG`) do not say so. -/
theorem stepEx_sizeOf (E : PEnvB c A L Lower Fr Inv π M) {j : Instance} {m u : Nat}
    (hπ : π = ⟨j.sizeFrame, .sizeOf m u⟩) (hj : InstTy c.prog A j)
    (hsz : ∃ (D : Definition) (e : Expr), c.prog.definitions[j.definition]? = some D ∧
      D.size m u = some e) :
    ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  subst hπ
  obtain ⟨D, e, hD, he⟩ := hsz
  have hlow := E.spec.sizeRow j m u D e M E.inv E.minv hj hD he
  obtain ⟨t, r, ht, hr, hm, hu, rfl⟩ := Definition.size_spec he
  subst hm hu
  have hocc : Occ c.prog A j.definition ⟨j.definition, []⟩ [] r.size
      (A.size j.definition t.measure r.name) := Occ.size hD ht hr
  have hty := ((E.setup.planned.haccepted.htyped.2.2 _ D hD).2.2 t ht r hr).1
  have hF := (infra.frameOfInstance c.prog A j hj).2
  obtain ⟨oe, hoe, hok⟩ := E.get (FramedG.of_typed ⟨_, _, _, _, hF, hocc, _, hty⟩) hlow.2 hlow.1
  have hv := hok.1 _ _ _ _ _ hF hocc hty
  obtain ⟨o, ho⟩ := sizeOut_isSome (c := c) (Φ := j.sizeFrame) (m := t.measure) (u := r.name)
    (oe := oe) (by
      intro v hv'
      subst hv'
      exact numOf_of_sizeTy hv)
  exact ⟨_, o, Step.sizeOf rfl hD he hoe ho, by simpa using hlow⟩

end Lemma.Ir
