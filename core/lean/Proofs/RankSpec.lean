module
public import Proofs.RankKey
public import Proofs.TypeSound.P_OccTyped
public import Proofs.TypeSound.P_OccB

/-! The reads of the rules are lower (`Ranked`): the facts of `ReadsLowerSpec` for the order
`Ctx.Lower`, from the tied occurrences of the places that read. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-- A part of a tied occurrence, that has no body and is no `given`, is no size. -/
theorem OccR.part_not_sizeOf {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {d : Nat}
    {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat}
    {e p : Expr} {a : Ann} (h : OccR c.prog A d Γ ns ops oe ow e a) (hp : p ∈ e.parts)
    (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven) : ∀ m u, p ≠ .sizeOf m u := by
  intro m u hpm
  have hne : ¬ e.IsSizeOf := by
    intro hs
    cases e <;> simp [Expr.IsSizeOf, Expr.parts] at hs hp
  obtain ⟨T, hT⟩ := occTyped c A L d Γ ns e a hS h.toOcc hne
  obtain ⟨T', -, hP⟩ := Typed.principal hT
  obtain ⟨T'', hT''⟩ := parts_typed hP hn hg hp
  subst hpm
  exact hT''.not_sizeOf trivial

/-- The list operand and the body of a tied list operator are no sizes. -/
theorem OccR.operand_not_sizeOf {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
    {ow : Option Nat} {e l b : Expr} {a : Ann} (h : OccR c.prog A d Γ ns ops oe ow e a)
    (hb : e.bodyOp? = some (l, b)) : (∀ m u, l ≠ .sizeOf m u) ∧ ∀ m u, b ≠ .sizeOf m u := by
  have hne : ¬ e.IsSizeOf := by
    intro hs
    cases e <;> simp [Expr.IsSizeOf, Expr.bodyOp?] at hs hb
  obtain ⟨T, hT⟩ := occTyped c A L d Γ ns e a hS h.toOcc hne
  obtain ⟨T', -, hP⟩ := Typed.principal hT
  obtain ⟨E0, T0, hl, hbb⟩ := bodyOp_typed hP hb
  exact ⟨fun m u hm => hl.not_sizeOf (by subst hm; trivial),
    fun m u hm => hbb.not_sizeOf (by subst hm; trivial)⟩

/-- The expression of a tied occurrence that has a part is no size. -/
theorem Expr.not_sizeOf_of_mem_parts {e p : Expr} (hp : p ∈ e.parts) : ∀ m u, e ≠ .sizeOf m u := by
  intro m u h
  subst h
  simp [Expr.parts] at hp

theorem Expr.not_sizeOf_of_bodyOp {e l b : Expr} (hb : e.bodyOp? = some (l, b)) :
    ∀ m u, e ≠ .sizeOf m u := by
  intro m u h
  subst h
  simp [Expr.bodyOp?] at hb

/-- A part of a place that has no body and is no `given`, read in its frame, is lower. -/
theorem Ctx.lower_part' {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {e p : Expr} (hp : p ∈ e.parts) (hn : e.bodyOp? = none) (hg : ¬ e.IsGiven)
    (hne : ∃ r l, c.Tied A ⟨Φ, e⟩ r l) (hnt : ¬ (⟨Φ, e⟩ : Place).Term c) :
    c.Lower A ⟨Φ, p⟩ ⟨Φ, e⟩ := by
  obtain ⟨r, l, d, Γ, ns, ops, a, hd, hocc, hm⟩ := hne
  exact Ctx.lower_part hS.planned.haccepted.hranked hp hn hg (hocc.part_not_sizeOf hS hp hn hg)
    (Expr.not_sizeOf_of_mem_parts hp) ⟨r, l, d, Γ, ns, ops, a, hd, hocc, hm⟩ hnt

/-- The list operand of a place that is a list operator, read in its frame, is lower. -/
theorem Ctx.lower_operand' {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {e l b : Expr} (hb : e.bodyOp? = some (l, b))
    (hne : ∃ r l', c.Tied A ⟨Φ, e⟩ r l') (hnt : ¬ (⟨Φ, e⟩ : Place).Term c) :
    c.Lower A ⟨Φ, l⟩ ⟨Φ, e⟩ := by
  obtain ⟨r, l', d, Γ, ns, ops, a, hd, hocc, hm⟩ := hne
  exact Ctx.lower_operand hS.planned.haccepted.hranked hb (hocc.operand_not_sizeOf hS hb).1
    (Expr.not_sizeOf_of_bodyOp hb) ⟨r, l', d, Γ, ns, ops, a, hd, hocc, hm⟩ hnt

/-- The body of a place that is a list operator, in the frame of an element, is lower. -/
theorem Ctx.lower_body' {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {e l b : Expr} (hb : e.bodyOp? = some (l, b)) (t : Thunk) (j : Nat)
    (hne : ∃ r l', c.Tied A ⟨Φ, e⟩ r l') (hnt : ¬ (⟨Φ, e⟩ : Place).Term c) :
    c.Lower A ⟨Φ.extend e t j, b⟩ ⟨Φ, e⟩ := by
  obtain ⟨r, l', d, Γ, ns, ops, a, hd, hocc, hm⟩ := hne
  exact Ctx.lower_body hS.planned.haccepted.hranked hb (hocc.operand_not_sizeOf hS hb).2
    (Expr.not_sizeOf_of_bodyOp hb) t j ⟨r, l', d, Γ, ns, ops, a, hd, hocc, hm⟩ hnt

/-- The expression of a member is no size. -/
theorem Setup.member_not_sizeOf {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {D : Definition} {d : Nat} (hD : c.prog.definitions[d]? = some D) {m : MemberDecl}
    (hm : D.member l = some m) : ∀ m' u, m.expr ≠ .sizeOf m' u := by
  intro m' u h
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have := (hS.planned.haccepted.htyped.2.2 _ D hD).2.1 m hmem |>.2.2.2.1
  rw [h] at this
  exact this.not_sizeOf trivial

/-- The expression of the size of a unit is no size. -/
theorem Setup.size_not_sizeOf {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {D : Definition} {d : Nat} (hD : c.prog.definitions[d]? = some D) {m u : Nat} {e : Expr}
    (he : D.size m u = some e) : ∀ m' u', e ≠ .sizeOf m' u' := by
  intro m' u' h
  obtain ⟨t, ht, r, hr, -, -, rfl⟩ := Definition.size_mem he
  have := ((hS.planned.haccepted.htyped.2.2 _ D hD).2.2 t ht r hr).1
  rw [h] at this
  exact this.not_sizeOf trivial

/-- A member of the instance of the frame, read by a name, is lower. -/
theorem Ctx.lower_name' {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {l : Nat} {D : Definition} {m : MemberDecl}
    (hD : c.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hne : ∃ r l', c.Tied A ⟨Φ, .name l⟩ r l') :
    c.Lower A ⟨Φ.instance.frame l, m.expr⟩ ⟨Φ, .name l⟩ :=
  Ctx.lower_name hS.planned.haccepted.hranked hD hm (hS.member_not_sizeOf hD hm) hne
    (by simp [Place.Term])

/-- The row of the size of a unit, read by the place of the size, is lower. -/
theorem Ctx.lower_sizeOf' {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {j : Instance} {m u : Nat} {D : Definition} {e : Expr}
    (hD : c.prog.definitions[j.definition]? = some D) (he : D.size m u = some e)
    (hne : ∃ r l', c.Tied A ⟨j.sizeFrame, .sizeOf m u⟩ r l') :
    c.Lower A ⟨j.sizeFrame, e⟩ ⟨j.sizeFrame, .sizeOf m u⟩ :=
  Ctx.lower_sizeOf hS.planned.haccepted.hranked hD he rfl (hS.size_not_sizeOf hD he) hne
    (by simp [Place.Term])

/-- The binder: the thunk it is bound to is lower when the thunks of the frame are below the operands
of the operators that bind them. -/
theorem Ctx.lower_binder' {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {k : Nat} {e' : Expr} {Φ' : Frame} (hk : Φ.binders[k]? = some (.pending e' Φ'))
    (hne : ∃ r l', c.Tied A ⟨Φ, .binder k⟩ r l')
    (hfr : ∀ op l b, Φ.operators[k]? = some op → op.bodyOp? = some (l, b) →
      c.Lower A ⟨Φ', e'⟩ ⟨Φ.outside k, l⟩) :
    c.Lower A ⟨Φ', e'⟩ ⟨Φ, .binder k⟩ := by
  have hop : ∃ op, Φ.operators[k]? = some op := by
    simp only [Frame.binders, Frame.operators, List.getElem?_map, Option.map_eq_some_iff] at hk ⊢
    obtain ⟨x, hx, -⟩ := hk
    exact ⟨x.2, x, hx, rfl⟩
  obtain ⟨op, hop⟩ := hop
  obtain ⟨r, l', d, Γ, ns, ops, a, hd, hocc, hm⟩ := hne
  obtain ⟨Γ', ns', ops', a_op, al, ab, l₀, b₀, h1, h2, h3, h4⟩ := hocc.operatorAt k hop
  exact Ctx.lower_binder hS.planned.haccepted.hranked hop h2 (h1.operand_not_sizeOf hS h2).1
    ⟨r, l', d, Γ, ns, ops, a, hd, hocc, hm⟩ (hfr op l₀ b₀ hop h2)

/-- The fallback of a tied `given` is no size. -/
theorem OccR.fallback_not_sizeOf {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {oe : List Expr}
    {ow : Option Nat} {l : Nat} {fb : Option Expr} {a : Ann} {f : Expr}
    (h : OccR c.prog A d Γ ns ops oe ow (.given l fb) a) (hf : fb = some f) :
    ∀ m u, f ≠ .sizeOf m u := by
  intro m u hm
  obtain ⟨T0, hT0⟩ := occTyped c A L d Γ ns _ a hS h.toOcc (by simp [Expr.IsSizeOf])
  obtain ⟨T', -, hP⟩ := Typed.principal hT0
  cases hP with
  | given hT1 hf' =>
    have := hf' f hf
    rw [hm] at this
    exact this.not_sizeOf trivial

/-- The fallback of a `given` that nothing binds and the request does not give is lower. -/
theorem Ctx.lower_fallback {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {l : Nat} {f : Expr} (hreq : c.req (Φ.instance.path ++ [.label l]) = none)
    (hne : ∃ r l', c.Tied A ⟨Φ, .given l (some f)⟩ r l') :
    c.Lower A ⟨Φ, f⟩ ⟨Φ, .given l (some f)⟩ := by
  have hnt : ¬ (⟨Φ, .given l (some f)⟩ : Place).Term c := by
    simp only [Place.Term]
    rintro ⟨-, ⟨n, hn⟩ | ⟨-, h⟩⟩
    · rw [hreq] at hn; simp at hn
    · simp at h
  refine Ctx.key_lt hne hnt fun r l' ⟨d, Γ, ns, ops, a, hd, hocc, hm⟩ => ?_
  have hm' : a.rank = r ∧ a.layer = l' := hm
  obtain ⟨hl, hfb⟩ := (hocc.ranked hS.planned.haccepted.hranked).given_inv
  obtain ⟨pa, hpa⟩ : ∃ pa, a.parts = [pa] := by
    match hp : a.parts, hl with
    | [x], _ => exact ⟨x, rfl⟩
  have hmem : (f, pa) ∈ (some f).toList.zip a.parts := by simp [hpa]
  have hlt := hfb _ hmem
  have ht := Ctx.tied_of_occ (c := c) (A := A) (π := ⟨Φ, f⟩)
    (hocc.fallback_not_sizeOf hS rfl) hd (OccR.fallback hocc hmem)
  exact ⟨_, _, ht, Or.inl (by simp only at hlt; omega)⟩

/-- The rank and layer of a tied occurrence of a `given` are those of its member. -/
theorem Ctx.tied_given {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {l : Nat} {fb : Option Expr} {r l' : Nat} (h : c.Tied A ⟨Φ, .given l fb⟩ r l') :
    r = (A.member Φ.instance.definition l).rank ∧ l' = (A.member Φ.instance.definition l).layer := by
  obtain ⟨d, Γ, ns, ops, a, hd, hocc, hm⟩ := h
  obtain ⟨-, -, ha, -⟩ := occGivenRoot c A L d Γ ns l fb a hS hocc.toOcc
  have hd' : d = Φ.instance.definition := hd
  subst hd'
  obtain ⟨h1, h2⟩ : a.rank = r ∧ a.layer = l' := hm
  rw [ha] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- The place of the argument that binds a member is lower than the `given` that reads it, when the
argument has a tied occurrence of a lower rank than the member (`Ranked.apply`). -/
theorem Ctx.lower_argument {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {l : Nat} {fb : Option Expr} {t : Thunk} {e' : Expr} {Φ' : Frame}
    (hb : Φ.instance.argument l = some t)
    (hne : ∃ r l', c.Tied A ⟨Φ, .given l fb⟩ r l')
    (hth : ∃ r' l'', c.Tied A ⟨Φ', e'⟩ r' l'' ∧ r' < (A.member Φ.instance.definition l).rank) :
    c.Lower A ⟨Φ', e'⟩ ⟨Φ, .given l fb⟩ := by
  have hnt : ¬ (⟨Φ, .given l fb⟩ : Place).Term c := by
    simp only [Place.Term]
    rintro ⟨h, -⟩
    rw [hb] at h; simp at h
  refine Ctx.key_lt hne hnt fun r l' h => ?_
  obtain ⟨h1, -⟩ := Ctx.tied_given hS h
  obtain ⟨r', l'', ht, hlt⟩ := hth
  exact ⟨r', l'', ht, Or.inl (by omega)⟩

theorem List.mapM_option_mem {α β : Type} {f : α → Option β} :
    ∀ {ks : List α} {ps : List β} {p : β}, ks.mapM f = some ps → p ∈ ps → ∃ k ∈ ks, f k = some p
  | [], ps, p, h, hp => by
    rw [List.mapM_nil] at h
    have : ps = [] := by simpa using h.symm
    subst this; simp at hp
  | k :: ks, ps, p, h, hp => by
    rw [List.mapM_cons] at h
    rcases hfk : f k with _ | b
    · rw [hfk] at h; simp at h
    · rw [hfk] at h
      rcases hr : ks.mapM f with _ | bs
      · rw [hr] at h; simp at h
      · rw [hr] at h
        have h' : b :: bs = ps := by simpa using h
        subst h'
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact ⟨k, by simp, hfk⟩
        · obtain ⟨k', hk', hf⟩ := List.mapM_option_mem hr hp'
          exact ⟨k', by simp [hk'], hf⟩

/-- A place that the key of an instance reads is the expression of a member of its key. -/
theorem keyPlaces_mem {P : Program} {j : Instance} {ps : List Place} {p : Place}
    (h : keyPlaces P j = some ps) (hp : p ∈ ps) :
    ∃ (D : Definition) (k : Nat) (m : MemberDecl), P.definitions[j.definition]? = some D ∧
      k ∈ D.key ∧ D.member k = some m ∧ p = ⟨j.frame k, m.expr⟩ := by
  unfold keyPlaces at h
  rcases hD : P.definitions[j.definition]? with _ | D
  · simp [hD] at h
  · rw [hD] at h
    simp only [Option.bind_some] at h
    obtain ⟨k, hk, hf⟩ := List.mapM_option_mem h hp
    simp only [Option.map_eq_some_iff] at hf
    obtain ⟨m, hm, rfl⟩ := hf
    exact ⟨D, k, m, rfl, hk, hm, rfl⟩

/-- The members of the key of an element of the list that `unique` or `index` reads are lower. -/
theorem Ctx.lower_keyPlace {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {e l : Expr} (he : e = .unique l ∨ e = .index l) {j : Instance} {ps : List Place} {p : Place}
    (hps : keyPlaces c.prog j = some ps) (hp : p ∈ ps)
    (hF : ∀ (x : Expr) (d : Nat) (Γ : Scope) (ns : List Nat) (ops : List (Nat × Nat)) (a : Ann),
      d = Φ.instance.definition → OccR c.prog A d Γ ns ops Φ.operators Φ.owner x a →
      FrameTy c.prog A Φ Γ ns)
    (hj : ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (al : Ann) (E : Elem) (s : Finset Nat),
      FrameTy c.prog A Φ Γ ns → Occ c.prog A d Γ ns l al → Typed c.prog Γ l (.list E) →
      E.instDefs = some s → j.definition ∈ s)
    (hne : ∃ r l', c.Tied A ⟨Φ, e⟩ r l') : c.Lower A p ⟨Φ, e⟩ := by
  have hnt : ¬ (⟨Φ, e⟩ : Place).Term c := by rcases he with rfl | rfl <;> simp [Place.Term]
  obtain ⟨D, k, m, hD, hk, hm, rfl⟩ := keyPlaces_mem hps hp
  refine Ctx.key_lt hne hnt fun r l' ⟨d, Γ, ns, ops, a, hd, hocc, hm'⟩ => ?_
  have hm'' : a.rank = r ∧ a.layer = l' := by rcases he with rfl | rfl <;> exact hm'
  obtain ⟨E, s, hT, hs, hkr⟩ := (hocc.ranked hS.planned.haccepted.hranked).keyed_inv (x := l) he
  have hmemp : l ∈ e.parts := by rcases he with rfl | rfl <;> simp [Expr.parts]
  obtain ⟨pa, hpa, -⟩ := (hocc.ranked hS.planned.haccepted.hranked).exists_part hmemp
  have hn : e.bodyOp? = none := by rcases he with rfl | rfl <;> rfl
  have hg : ¬ e.IsGiven := by rcases he with rfl | rfl <;> simp [Expr.IsGiven]
  have hlow := hkr j.definition (hj d Γ ns pa E s (hF e d Γ ns ops a hd hocc)
    (OccR.part hocc hpa hn hg).toOcc hT.1 hs) D hD k hk
  have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
  have hlab : m.label = k := by simpa using List.find?_some hm
  have hocc' : OccR c.prog A j.definition ⟨j.definition, []⟩ [] []
      (j.frame k).operators (j.frame k).owner m.expr (A.member j.definition m.label) := by
    simp only [Instance.frame, Frame.operators, Frame.bound, Frame.owner, List.map_nil]
    rw [← hlab]
    exact OccR.member hD hmem
  have ht := Ctx.tied_of_occ (c := c) (A := A) (π := ⟨j.frame k, m.expr⟩)
    (hS.member_not_sizeOf hD hm) rfl hocc'
  rw [hlab] at ht
  exact ⟨_, _, ht, Or.inl (by omega)⟩

/-- The size of a unit that a unit reads in the instance of a factor is lower. -/
theorem Ctx.lower_unitSize {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L) {Φ : Frame}
    {fs : List (Expr × Nat × Nat × Int)} {f : Expr × Nat × Nat × Int} (hf : f ∈ fs) {j : Instance}
    (hF : ∀ (x : Expr) (d : Nat) (Γ : Scope) (ns : List Nat) (ops : List (Nat × Nat)) (a : Ann),
      d = Φ.instance.definition → OccR c.prog A d Γ ns ops Φ.operators Φ.owner x a →
      FrameTy c.prog A Φ Γ ns)
    (hj : ∀ (d : Nat) (Γ : Scope) (ns : List Nat) (al : Ann) (E : Elem) (s : Finset Nat),
      FrameTy c.prog A Φ Γ ns → Occ c.prog A d Γ ns f.1 al → Typed c.prog Γ f.1 (.elem E) →
      E.instDefs = some s → j.definition ∈ s)
    (hsz : ∃ (D : Definition) (e : Expr), c.prog.definitions[j.definition]? = some D ∧
      D.size f.2.1 f.2.2.1 = some e)
    (hne : ∃ r l', c.Tied A ⟨Φ, .unit fs⟩ r l') :
    c.Lower A ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩ ⟨Φ, .unit fs⟩ := by
  have hnt : ¬ (⟨Φ, .unit fs⟩ : Place).Term c := by simp [Place.Term]
  refine Ctx.key_lt hne hnt fun r l' ⟨d, Γ, ns, ops, a, hd, hocc, hm'⟩ => ?_
  have hm'' : a.rank = r ∧ a.layer = l' := hm'
  obtain ⟨ss, hss, ht, hu⟩ := (hocc.ranked hS.planned.haccepted.hranked).unit_inv
  obtain ⟨i, hi⟩ := List.getElem_of_mem hf
  obtain ⟨hi', hfi⟩ := hi
  have hmem : (f, ss[i]'(by omega)) ∈ fs.zip ss :=
    List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp [hfi]⟩
  have hmemp : f.1 ∈ (Expr.unit fs).parts := by simp only [Expr.parts]; exact List.mem_map.mpr ⟨f, hf, rfl⟩
  obtain ⟨pa, hpa, -⟩ := (hocc.ranked hS.planned.haccepted.hranked).exists_part hmemp
  obtain ⟨E, hE, hEs⟩ := ht _ hmem
  have hjs := hj d Γ ns pa E _ (hF _ d Γ ns ops a hd hocc)
    (OccR.part hocc hpa (by rfl) (by simp [Expr.IsGiven])).toOcc hE.1 hEs
  have hlt := hu _ hmem _ hjs
  obtain ⟨D, e, hD, he⟩ := hsz
  obtain ⟨t, htb, row, hr, h1, h2, -⟩ := Definition.size_mem he
  have hocc' : OccR c.prog A j.definition ⟨j.definition, []⟩ [] []
      j.sizeFrame.operators j.sizeFrame.owner (.sizeOf f.2.1 f.2.2.1) (.node 0 0 0 0 []) := by
    rw [← h1, ← h2]
    exact OccR.sizeOf hD htb hr
  have htd : c.Tied A ⟨j.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩ (A.unitRank j.definition f.2.1 f.2.2.1) 0 :=
    ⟨j.definition, _, _, _, _, rfl, hocc', ⟨rfl, rfl⟩⟩
  exact ⟨_, _, htd, Or.inl (by simp only at hlt; omega)⟩

/-- A supplied value that holds an amount is no row count. -/
theorem ReqVal.HasAmount.not_rows {rv : ReqVal} {n : ℚ} {fs : List (Key × Nat × Nat × Int)}
    (h : rv.HasAmount n fs) (k : Nat) : rv ≠ .rows k := by
  intro hr; subst hr; cases h

/-- A `given` supplied as a value that holds an amount is no place that reads nothing. -/
theorem Place.not_term_supplied {c : Ctx} {Φ : Frame} {l : Nat} {fb : Option Expr} {rv : ReqVal}
    (hreq : c.req (Φ.instance.path ++ [.label l]) = some rv) (hr : ∀ k, rv ≠ .rows k) :
    ¬ (⟨Φ, .given l fb⟩ : Place).Term c := by
  simp only [Place.Term]
  rintro ⟨-, ⟨n, hn⟩ | ⟨hn, -⟩⟩
  · rw [hreq] at hn
    exact hr n (Option.some.inj hn)
  · rw [hreq] at hn; simp at hn

/-- The size of a unit that a supplied amount names, read in the instance at the path it names, is
lower than the member: the unit ranks lower than the member (`Shape`). -/
theorem Ctx.lower_suppliedSize {c : Ctx} {A : Annotations} {L : Limits} (hS : Setup c A L)
    {Φ : Frame} {l : Nat} {fb : Option Expr} {rv : ReqVal} {j : Instance} {m u dd : Nat}
    {e : Expr} {q : Key} (hreq : c.req (Φ.instance.path ++ [.label l]) = some rv)
    (hn : ∃ (n : ℚ) (fs : List (Key × Nat × Nat × Int)) (k : Int), rv.HasAmount n fs ∧ (q, m, u, k) ∈ fs)
    (hjd : j.definition = dd)
    (he : (c.prog.definitions[dd]?).bind (·.size m u) = some e)
    (hlt : c.evidence.unit dd m u < c.evidence.member Φ.instance.definition l)
    (hne : ∃ r l', c.Tied A ⟨Φ, .given l fb⟩ r l') :
    c.Lower A ⟨j.sizeFrame, .sizeOf m u⟩ ⟨Φ, .given l fb⟩ := by
  obtain ⟨n, fs, k, hA, -⟩ := hn
  have hnt := Place.not_term_supplied (fb := fb) hreq (fun k => hA.not_rows k)
  refine Ctx.key_lt hne hnt fun r l' h => ?_
  obtain ⟨h1, -⟩ := Ctx.tied_given hS h
  obtain ⟨hag1, hag2, -⟩ := hS.agrees
  rw [hag1, hag2] at hlt
  rcases hD : c.prog.definitions[dd]? with _ | D
  · simp [hD] at he
  · rw [hD] at he
    simp only [Option.bind_some] at he
    obtain ⟨t, htb, row, hr, h1', h2', -⟩ := Definition.size_mem he
    have hocc' : OccR c.prog A dd ⟨dd, []⟩ [] []
        j.sizeFrame.operators j.sizeFrame.owner (.sizeOf m u) (.node 0 0 0 0 []) := by
      rw [← h1', ← h2']
      exact OccR.sizeOf hD htb hr
    have htd : c.Tied A ⟨j.sizeFrame, .sizeOf m u⟩ (A.unitRank dd m u) 0 :=
      ⟨dd, _, _, _, _, hjd.symm, hocc', ⟨hjd ▸ rfl, rfl⟩⟩
    exact ⟨_, _, htd, Or.inl (by omega)⟩

/-- A place that reads nothing is lower than a place that does not. -/
theorem Ctx.lower_of_term {c : Ctx} {A : Annotations} {π' π : Place} (h' : π'.Term c)
    (h : ¬ π.Term c) : c.Lower A π' π := by
  unfold Ctx.Lower Ctx.key
  simp [h', h, Prod.Lex.toLex_lt_toLex]

/-- The application that the walk to an instance at a path that a supplied amount names reads is
lower than the `given` that reads it. -/
theorem Ctx.lower_suppliedApp {c : Ctx} {A : Annotations} {Φ : Frame} {l : Nat} {fb : Option Expr}
    {rv : ReqVal} {i : Instance} {l' : Option Nat} {f n : Nat} {args : List (Nat × Expr)} {q : Key}
    (hreq : c.req (Φ.instance.path ++ [.label l]) = some rv)
    (hn : ∃ (n : ℚ) (fs : List (Key × Nat × Nat × Int)), rv.HasAmount n fs ∧ q ∈ fs.map (·.1)) :
    c.Lower A ⟨i.frameOf l', .apply f n args⟩ ⟨Φ, .given l fb⟩ := by
  obtain ⟨k, fs, hA, -⟩ := hn
  exact Ctx.lower_of_term (by simp [Place.Term])
    (Place.not_term_supplied hreq fun k => hA.not_rows k)

/-- The member that the walk reads in the instance of a row member is lower than the `given` that
reads it: the request gives the row count, or the member is a `given` with no fallback and no
argument. -/
theorem Ctx.lower_suppliedRow {c : Ctx} {A : Annotations} {Φ : Frame} {l : Nat} {fb : Option Expr}
    {rv : ReqVal} {i : Instance} {p : Key} {l' : Nat} {m : MemberDecl} {q : Key}
    (hreq : c.req (Φ.instance.path ++ [.label l]) = some rv)
    (hn : ∃ (n : ℚ) (fs : List (Key × Nat × Nat × Int)), rv.HasAmount n fs ∧ q ∈ fs.map (·.1))
    (hp : i.path = p) (harg : i.argument l' = none)
    (hrow : (∃ k, c.req (p ++ [.label l']) = some (.rows k)) ∨
      (c.req (p ++ [.label l']) = none ∧ m.expr = .given l' none))
    (hg : ∃ fb', m.expr = .given l' fb') :
    c.Lower A ⟨i.frame l', m.expr⟩ ⟨Φ, .given l fb⟩ := by
  obtain ⟨k, fs, hA, -⟩ := hn
  refine Ctx.lower_of_term ?_ (Place.not_term_supplied hreq fun k => hA.not_rows k)
  obtain ⟨fb', hfb'⟩ := hg
  simp only [Place.Term, hfb', Instance.frame, Frame.instance]
  refine ⟨harg, ?_⟩
  rw [hp]
  rcases hrow with ⟨k, hk⟩ | ⟨hk, hm⟩
  · exact Or.inl ⟨k, hk⟩
  · rw [hfb'] at hm
    simp only [Expr.given.injEq, true_and] at hm
    exact Or.inr ⟨hk, hm⟩

end Lemma.Ir
