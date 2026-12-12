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

/-- The forms that read nothing, and `violate`: any outcomes of its parts. -/
theorem stepG_leaf {Rd : Place → Prop} {Φ : Frame} {e : Expr} (hf : Fam.leaf e)
    (hpart : ∀ p ∈ e.parts, Rd ⟨Φ, p⟩ ∧ ∃ o, M ⟨Φ, p⟩ = some o) :
    ∃ rs o, Step c M ⟨Φ, e⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  cases e with
  | boolean b => exact ⟨[], _, Step.boolean, by simp⟩
  | number q => exact ⟨[], _, Step.number, by simp⟩
  | text s => exact ⟨[], _, Step.text, by simp⟩
  | self => exact ⟨[], _, Step.self, by simp⟩
  | list es ty => exact ⟨[], _, Step.list, by simp⟩
  | violate g es ty =>
    obtain ⟨os, hg⟩ := gets_exists (M := M) (ps := es.map fun e => (⟨Φ, e⟩ : Place)) fun r hr => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact (hpart x (by simpa [Expr.parts] using hx)).2
    obtain ⟨o, ho⟩ : ∃ o, strict os (fun vs => some (c.raise Φ (.stated g vs))) = some o :=
      strict_exists fun vs _ => ⟨_, rfl⟩
    refine ⟨_, o, Step.violate hg ho, ?_⟩
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    exact (hpart x (by simpa [Expr.parts] using hx)).1
  | _ => exact hf.elim

theorem stepEx_leaf (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.leaf e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  have G := E.reads hπ h
  subst hπ
  have hn : e.bodyOp? = none := by cases e <;> simp_all [Fam.leaf, Expr.bodyOp?]
  have hg : ¬ e.IsGiven := by cases e <;> simp_all [Fam.leaf, Expr.IsGiven]
  have hna : ∀ f n args, e ≠ .apply f n args := by
    rintro f n args rfl
    exact hf.elim
  exact stepG_leaf hf fun p hp =>
    let ⟨hr, o, ho, _⟩ := G.part hn hg hna p hp
    ⟨hr, o, ho⟩

theorem stepG_apply {Rd : Place → Prop} {Φ : Frame} {e : Expr} (hf : Fam.apply e) :
    ∃ rs o, Step c M ⟨Φ, e⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  cases e with
  | apply f n args => exact ⟨[], _, Step.apply, by simp⟩
  | _ => exact hf.elim

theorem stepEx_apply (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.apply e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  subst hπ
  cases e with
  | apply f n args => exact stepG_apply trivial
  | _ => exact hf.elim

theorem stepG_read {Rd : Place → Prop} {Φ : Frame} {e : Expr} {Γ : Scope}
    (G : StepReads c M Rd Φ e Γ) (hf : Fam.read e) :
    ∃ rs o, Step c M ⟨Φ, e⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  obtain ⟨T, ht⟩ := G.typed
  obtain ⟨T', -, hP⟩ := Typed.principal ht
  cases hP with
  | @name l T0 hT =>
    obtain ⟨D, m, hD, hm, -⟩ := memberTy_some hT
    rw [← G.defn] at hD
    obtain ⟨hr, o, ho⟩ := G.name l D m rfl hD hm
    exact ⟨_, o, Step.name hD hm ho, by simpa using hr⟩
  | binder hT =>
    rename_i k
    have hkΓ : k < Γ.binders.length := (List.getElem?_eq_some_iff.mp hT).1
    have hk : k < Φ.binders.length := by rw [G.blen]; exact hkΓ
    have ht0 : Φ.binders[k]? = some Φ.binders[k] := List.getElem?_eq_getElem hk
    cases hbk : Φ.binders[k] with
    | ready v => exact ⟨[], _, Step.binder ht0 (by rw [hbk]; exact Forces.ready), by simp⟩
    | pending e' Φ' =>
      rw [hbk] at ht0
      obtain ⟨hr, o, ho⟩ := G.binder k e' Φ' rfl hkΓ ht0
      exact ⟨_, o, Step.binder ht0 (Forces.pending ho), by simpa using hr⟩
  | project he hm hw =>
    rename_i e1 l ss
    have hpt : e1 ∈ (Expr.project e1 l ss T').parts := by simp [Expr.parts]
    obtain ⟨hr1, o1, ho1, hty⟩ := G.part (by simp [Expr.bodyOp?]) (by simp [Expr.IsGiven])
      (fun f n args h => by simp at h) e1 hpt
    cases o1 with
    | violation S hS =>
      exact ⟨_, _, Step.projectNone ho1 (by intro v; simp), by simpa using hr1⟩
    | val v =>
      obtain ⟨j, rfl, hs⟩ := (hty v rfl _ he).2 ss rfl
      obtain ⟨T1, hT1, -⟩ := hm _ hs
      obtain ⟨D, mm, hD, hmm, -⟩ := memberTy_some hT1
      obtain ⟨hr, o, ho⟩ := G.project e1 l ss T' j D mm rfl ho1 hD hmm
      refine ⟨_, o, Step.project ho1 hD hmm ho, ?_⟩
      intro r hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact hr1
      · exact hr
  | _ => exact hf.elim

theorem stepEx_read (E : PEnvB c A L Lower Fr Inv π M) {Φ : Frame} {e : Expr} {d : Nat} {Γ : Scope}
    {ns : List Nat} {a : Ann} {T : Ty} (hπ : π = ⟨Φ, e⟩) (h : At c A Φ e d Γ ns a T)
    (hf : Fam.read e) : ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  have G := E.reads hπ h
  subst hπ
  exact stepG_read G hf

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

/-- The place of the size of a unit: a step when the table of the definition of the instance has
the unit (`hsz`) and the memo has a number at the expression of the size (`hget`). -/
theorem stepG_sizeOf {Rd : Place → Prop} {j : Instance} {m u : Nat}
    (hsz : ∃ (D : Definition) (e : Expr), c.prog.definitions[j.definition]? = some D ∧
      D.size m u = some e)
    (hget : ∀ (D : Definition) (e : Expr), c.prog.definitions[j.definition]? = some D →
      D.size m u = some e → Rd ⟨j.sizeFrame, e⟩ ∧ ∃ oe, M ⟨j.sizeFrame, e⟩ = some oe ∧
        ∀ v, oe = .val v → ∃ q, numOf v = some q) :
    ∃ rs o, Step c M ⟨j.sizeFrame, .sizeOf m u⟩ rs o ∧ ∀ r ∈ rs, Rd r := by
  obtain ⟨D, e, hD, he⟩ := hsz
  obtain ⟨hr, oe, hoe, hnum⟩ := hget D e hD he
  obtain ⟨o, ho⟩ := sizeOut_isSome (c := c) (Φ := j.sizeFrame) (m := m) (u := u) (oe := oe) hnum
  exact ⟨_, o, Step.sizeOf rfl hD he hoe ho, by simpa using hr⟩

/-- The place of the size of a unit. It has a step when the table of the definition of the instance
has the unit (`hsz`): the framed places of sizes (`FramedG`) do not say so. -/
theorem stepEx_sizeOf (E : PEnvB c A L Lower Fr Inv π M) {j : Instance} {m u : Nat}
    (hπ : π = ⟨j.sizeFrame, .sizeOf m u⟩) (hj : InstTy c.prog A j)
    (hsz : ∃ (D : Definition) (e : Expr), c.prog.definitions[j.definition]? = some D ∧
      D.size m u = some e) :
    ∃ rs o, Step c M π rs o ∧ ∀ r ∈ rs, Lower r π ∧ Fr r := by
  subst hπ
  refine stepG_sizeOf hsz fun D e hD he => ?_
  have hlow := E.spec.sizeRow j m u D e M E.inv E.minv hj hD he
  obtain ⟨t, r, ht, hr, hm, hu, rfl⟩ := Definition.size_spec he
  subst hm hu
  have hocc : Occ c.prog A j.definition ⟨j.definition, []⟩ [] r.size
      (A.size j.definition t.measure r.name) := Occ.size hD ht hr
  have hty := ((E.setup.planned.haccepted.htyped.2.2 _ D hD).2.2 t ht r hr).1
  have hF := (infra.frameOfInstance c.prog A j hj).2
  obtain ⟨oe, hoe, hok⟩ := E.get (FramedG.of_typed ⟨_, _, _, _, hF, hocc, _, hty⟩) hlow.2 hlow.1
  have hv := hok.1 _ _ _ _ _ hF hocc hty
  refine ⟨hlow, oe, hoe, fun v hv' => ?_⟩
  subst hv'
  exact numOf_of_sizeTy hv

end Lemma.Ir
