module
public import Proofs.CommonRust
public import Proofs.QuerySimGiven1

/-! The places that a supplied value reads, followed into the target world: an instance at a path is one that the target world may reach at the same key
(`InstanceAt.sim`), and every place that reading the value reads relates to a place that reading a
unit it names may read in the target (`UnitReads`). The outcomes that a supplied value may be: a
violation, a rigid value, a list of rigid values, or the rows. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QuerySimGiven

/-! ## Outcomes -/

theorem raise_hasPresent {c : Ctx} {Φ : Frame} {r : Requirement} (h : (c.raise Φ r).HasPresent) :
    r = .present := by
  obtain ⟨s, hs, hreq⟩ := h
  simp only [Ctx.raise, Outcome.sources, List.mem_singleton] at hs
  subst hs
  exact hreq

/-- Two violations that rules raise are related when a `present` one becomes a `present` one. -/
theorem raise_orel {w : World} (c c' : Ctx) (Φ Φ' : Frame) {r r' : Requirement}
    (h : r = .present → r' = .present) : ORel w (c.raise Φ r) (c'.raise Φ' r') :=
  .violation fun hp => ⟨_, List.mem_singleton_self _, h (raise_hasPresent hp)⟩

theorem ReadsCov.sub {w₁ w₂ : World} {M : Memo} {rs rs' : List Place} (h : ReadsCov w₁ w₂ M rs)
    (hs : ∀ x ∈ rs', x ∈ rs) : ReadsCov w₁ w₂ M rs' :=
  fun r hr => h r (hs r hr)

/-! ## Instances at paths -/

theorem InstanceAt.no_zero {c : Ctx} {M : Memo} {q : Key} {i : Instance} {rs : List Place}
    (h : InstanceAt c M q i rs) : Segment.position 0 ∉ q := by
  induction h with
  | root hq => subst hq; simp
  | app _ _ _ _ hq ih => subst hq; simpa using ih
  | row _ _ _ _ _ _ _ hq ih => subst hq; simpa using ih

/-! ## Facts of the program -/

/-- The only lists that a `given` whose request gives rows may be are the rows: a key the request
supplies is not one the world may yet supply. -/
theorem rows_inv {w : World} (hI : w.ctx.Intake)
    (hO : ∀ Φ l, w.Supplies Φ l → ∃ k, Key.Matches (Φ.keyOf l) k ∧ w.ctx.req k = none)
    {Φ : Frame} {l : Nat} {fb : Option Expr}
    {n : Nat} {D : Definition} {m : MemberDecl} {o : Outcome} {v : Value}
    (h : MayOut w ⟨Φ, .given l fb⟩ o) (ho : o = .val v) (hb : Φ.instance.argument l = none)
    (hr : w.ctx.req (Φ.keyOf l) = some (.rows n))
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hv : v.asList? ≠ none) :
    ∃ dd, (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧
      v = .list (rowsOf w.ctx.prog dd Φ.instance l n) := by
  have hr' : w.ctx.req (Φ.instance.path ++ [.label l]) = some (.rows n) := hr
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ =>
      cases hs with
      | givenBound hb' _ => rw [hb] at hb'; cases hb'
      | givenSupplied _ hD' hm' hr'' hsup =>
        rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        rw [hr'] at hr''
        cases hr''
        rcases ReadsSup.rows_cases hsup with h1 | ⟨dd, hT, h2⟩
        · rw [h1] at ho; exact absurd ho raise_ne_val
        · rw [h2] at ho
          cases ho
          exact ⟨dd, hT, rfl⟩
      | givenFallback _ hr'' _ => rw [hr'] at hr''; cases hr''
      | givenPresent _ hr'' => rw [hr'] at hr''; cases hr''
    | keys hx => rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩ <;> cases hx
    | supplied _ hD' hm' hs _ =>
      exfalso
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      rcases hs with hs | ⟨rv, f, hr'', -, hf, -⟩
      · obtain ⟨k, hk, hok⟩ := hO _ _ hs
        have h0 := no_zero_of_req hI (k := Φ.keyOf l) (by rw [hr]; simp)
        rw [Key.eq_of_matches h0 hk] at hok
        rw [hok] at hr
        cases hr
      · rw [hr] at hr''
        cases hr''
        cases hf
    | openReads => exact absurd ho raise_ne_val
  | free _ _ hv' => exact absurd (hv' v ho).asList_none hv
  | split _ _ _ hv' => exact absurd (hv' v ho).asList_none hv
  | opened _ _ _ _ hv' => exact absurd (hv' v ho).asList_none hv
  | unknown _ hv' => exact absurd (hv' v ho).asList_none hv
  | pick hx _ _ _ _ => simp [Expr.picksFrom?] at hx
  | pickFree hx => simp [Expr.picksFrom?] at hx
  | changing hb => simp [Expr.bodyOp?] at hb

/-- A member that the source may yet supply is at a key that its request does not supply. -/
theorem _root_.Lemma.Ir.SimWorlds.supplies_none {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (Φ : Frame) (l : Nat) (h : w₁.Supplies Φ l) :
    ∃ k, Key.Matches (Φ.keyOf l) k ∧ w₁.ctx.req k = none := by
  obtain ⟨k, hk, ho⟩ := hW.sup₁ Φ l h
  exact ⟨k, hk, (hW.open₁ k ho).1⟩

/-- An instance at a site, at a path with no position `0`, is at the site of its path. -/
theorem ms_of_site {ev : Evidence} {i : Instance} (hs : ev.site i.path = some i.definition)
    (h0 : Segment.position 0 ∉ i.path) : Ren.MS ev i.definition i.path := by
  intro p' hp d' hs'
  rw [Key.eq_of_matches h0 hp, hs] at hs'
  exact (Option.some.inj hs').symm

/-- No list is the member, at a key that the target may yet supply, of an instance at a site of the
source, when the target may yet supply only keys of members with no fallback: a list that a request
can supply has a fallback. -/
theorem no_open_list {w₁ w₂ : World} {O₁ O₂ : Key → Prop} (hW : SimWorlds w₁ w₂ O₁ O₂)
    (hnf : ∀ k, O₂ k → w₂.ctx.evidence.KeyOfNoFallback w₂.ctx.prog k) {i : Instance} {l : Nat}
    {D : Definition} {m : MemberDecl} {E : Elem}
    (hs : w₁.ctx.evidence.site i.path = some i.definition)
    (h0 : Segment.position 0 ∉ i.path ++ [.label l]) (ho : O₂ (i.path ++ [.label l]))
    (hD : w₁.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
    (hT : m.ty = .list E) : False := by
  have hev : w₂.ctx.evidence = w₁.ctx.evidence := Ctx.evidence_eq hW.prog.symm hW.ann.symm
  have hS : Setup w₂.ctx w₂.ctx.ann := ⟨hW.planned, rfl, hW.intake₂⟩
  have hF : Ren.MS w₂.ctx.evidence (i.frame l).instance.definition (i.frame l).instance.path := by
    rw [hev]
    exact ms_of_site hs (fun h => h0 (List.mem_append_left _ h))
  exact Ren.ms_no_list hS hF (Lemma.Ir.QueryFinitePattern.finP_matches_self h0) (hnf _ ho) (hW.open₂ _ ho).2 D m
    (by rw [← hW.prog]; exact hD) hm E hT

/-- In a world that cannot add rows, an open list key can occur only in a frame
whose definition disagrees with that key's site. -/
theorem open_rows_unsited {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hn : ¬ w₂.Rows) {Φ : Frame}
    {l d : Nat} {D : Definition} {m : MemberDecl} {k : Key} (ho : O₂ k)
    (hk : Key.Matches (Φ.keyOf l) k)
    (hD : w₂.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hT : m.ty = .list (.inst {d}) ∨ m.ty = .list (.row d)) :
    ¬ w₂.ctx.evidence.AtSite Φ.instance.definition Φ.instance.path := by
  intro hat
  obtain ⟨_, _, _, _, _, _, eq, hs⟩ := Ren.ms_key_member hat hk (hW.open₂ _ ho).2
  rcases hT with h | h <;> exact hW.nolist₂ hn ho eq hs hD hm h

end QuerySimGiven

open QuerySimGiven

/-- An instance at a path that the source request makes is at the site of its path, and no
argument binds a member of it that no application seals. -/
theorem InstanceAt.siteArgs {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    {M : Memo} (hW : SimWorlds w₁ w₂ O₁ O₂) {q : Key}
    {i : Instance} {rs : List Place} (h : InstanceAt w₁.ctx M q i rs)
    (hM : ∀ r ∈ rs, ∀ o, M r = some o → MayOut w₁ r o) (hmade : w₁.ctx.PathMade q) :
    w₁.ctx.evidence.site q = some i.definition ∧
      ∀ l, ¬ w₁.ctx.evidence.Sealed q l → i.argument l = none := by
  revert hM hmade
  induction h with
  | root hq =>
    intro _ _
    subst hq
    exact ⟨(Ctx.sitesRight _ [] _).mpr Site.root,
      fun l _ => by simp [Instance.argument, Instance.arguments]⟩
  | @app q p i j n l e rs hi he hj hp hq ihi =>
    intro hM hmade
    subst hq
    obtain ⟨hsite, -⟩ := ihi (fun r hr => hM r (List.mem_append_left _ hr))
      (pathMade_prefix hmade rfl)
    obtain ⟨f, args, rfl⟩ := application_apply he
    have hjeq := Lemma.Ir.QueryDepthW.QueryTwo.apply_invC (hM _ (by simp) _ hj)
    refine ⟨?_, ?_⟩
    · rw [hjeq]
      exact (Ctx.sitesRight _ _ _).mpr (Site.app ((Ctx.sitesRight _ _ _).mp hsite) ⟨l, he⟩)
    · intro l' hns
      rw [hjeq]
      by_contra hne
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨a, ha1, -⟩ := Option.map_eq_some_iff.mp ht
      have hmem := List.mem_of_find?_eq_some ha1
      have hl : a.1 = l' := by simpa using List.find?_some ha1
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hmem
      exact hns (Or.inl ⟨p, i.definition, n, f, args, rfl, hsite, ⟨l, he⟩,
        List.mem_map.mpr ⟨a', ha', hl⟩⟩)
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht hf hp hq ihi =>
    intro hM hmade
    subst hq
    obtain ⟨hsite, hargs⟩ := ihi (fun x hx => hM x (by simp [hx])) (pathMade_prefix hmade rfl)
    obtain ⟨n, hn, -, hkn⟩ := hmade p l (k + 1) [] (by simp)
    have hpath : i.path = p := InstanceAt.path_eq hi
    obtain ⟨p', l', d', D', m', hk, hs', hD', hm', hg, -, hseal⟩ :=
      hW.intake₁.legal _ (by rw [hn]; simp)
    obtain ⟨hpp, hl⟩ := List.append_inj' hk (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
    subst hpp hl
    rw [hsite] at hs'
    cases hs'
    rw [hD] at hD'
    cases hD'
    rw [hmm] at hm'
    cases hm'
    obtain ⟨fb, hfb⟩ := given_label hW.planned (by rw [← hW.prog]; exact hD) hmm hg
    have hb : i.argument l = none := hargs l hseal
    have hmM := hM _ (by simp) _ hm
    rw [hfb] at hmM
    obtain ⟨dd, hT, hts⟩ := rows_inv hW.intake₁ hW.supplies_none hmM rfl hb
      (by show w₁.ctx.req (i.path ++ [.label l]) = _; rw [hpath]; exact hn) hD hmm
      (by simp [Value.asList?])
    simp only [Value.list.injEq] at hts
    have ht' : t = .ready (.inst (w₁.ctx.prog.rowInstance i l dd (k + 1))) := by
      rw [hts] at ht
      simp only [rowsOf, List.getElem?_map, List.getElem?_range (by omega : k < n),
        Option.map_some, Option.some.injEq] at ht
      exact ht.symm
    subst ht'
    cases hf
    refine ⟨(Ctx.sitesRight _ _ _).mpr (Site.row ((Ctx.sitesRight _ _ _).mp hsite) hD hmm hg hT
      (by omega)), Lemma.Ir.QueryDepthW.QueryTwo.row_open hD hmm hpath hsite⟩

/-- Capturing the same assignments in related owner frames relates the resulting thunks. -/
theorem capture_related {w : World} {i i' : Instance} (hi : IRel w i i')
    (D : Definition) (args : List (Nat × Nat)) :
    List.Forall₂ (fun a b => a.1 = b.1 ∧ TRel w a.2 b.2)
      (RecursiveRows.capture D i args) (RecursiveRows.capture D i' args) := by
  induction args with
  | nil => exact .nil
  | cons a rest ih =>
    cases h : D.member a.2 with
    | none => simpa [RecursiveRows.capture, h] using ih
    | some m =>
      simp only [RecursiveRows.capture, List.filterMap_cons, h, Option.map_some]
      exact .cons ⟨rfl, .pending (.base hi)⟩ ih

/-- Related owners give related concrete rows, including their captured arguments. -/
theorem row_related_at {w : World} {P : Program} {i i' : Instance} {l d j j' : Nat}
    (hp : P = w.ctx.prog) (hi : IRel w i i')
    (hpath : Key.Gen w (i.path ++ [.label l, .position j]) (i'.path ++ [.label l, .position j'])) :
    IRel w (P.rowInstance i l d j) (w.ctx.prog.rowInstance i' l d j') := by
  subst P
  unfold Program.rowInstance
  rw [IRel.definition hi]
  cases hd : w.ctx.prog.definitions[i.definition]? with
  | none => exact .mk hpath rfl (by simp) (by simp)
  | some D =>
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have rel := capture_related hi D (w.ctx.prog.rowArguments i.definition l)
    have atIdx := Lemma.Ir.AbsStep.idx_of_f2 rel
    exact .mk hpath rel.length_eq (fun k a b h g => (atIdx k a b h g).1)
      (fun k a b h g => (atIdx k a b h g).2)

theorem row_related {w : World} {P : Program} {i i' : Instance} {l d j : Nat}
    (hp : P = w.ctx.prog) (hi : IRel w i i') :
    IRel w (P.rowInstance i l d j) (w.ctx.prog.rowInstance i' l d j) := by
  exact row_related_at hp hi (by
    simpa using Key.Gen.same (s := .position j) (Key.Gen.same (s := .label l) (IRel.path hi)))

/-- A list of concrete rows is followed element for element in a related owner. -/
theorem rows_related {w : World} {P : Program} {i i' : Instance} {l d n : Nat}
    (hp : P = w.ctx.prog) (hi : IRel w i i') :
    ORel w (.val (.list (rowsOf P d i l n))) (.val (.list (rowsOf w.ctx.prog d i' l n))) := by
  refine .val (.list (by simp [rowsOf]) ?_)
  intro k a b ha hb
  simp only [rowsOf, List.getElem?_map, Option.map_eq_some_iff] at ha hb
  obtain ⟨j, hj, rfl⟩ := ha
  obtain ⟨j', hj', rfl⟩ := hb
  rw [hj] at hj'
  cases hj'
  exact .ready (.inst (row_related hp hi))

/-- A concrete instance at a path that the source request makes, read in the source, is one the
target world may reach at the key of the target instance, which the key of the source generalizes
and which matches the path, reading related places; when the target world may yet supply only keys
of members with no fallback, so that the target request gives every list of rows on the path: a
list that a request can supply has a fallback (`no_open_list`). -/
theorem InstanceAt.sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop} {M : Memo} (hW : SimWorlds w₁ w₂ O₁ O₂)
    (hnf : ∀ k, O₂ k → w₂.ctx.evidence.KeyOfNoFallback w₂.ctx.prog k) {q : Key}
    {i : Instance} {rs : List Place} (h : InstanceAt w₁.ctx M q i rs) (ih : ReadsCov w₁ w₂ M rs)
    (hmade : w₁.ctx.PathMade q) (hA : RowAgree w₁ w₂ O₁ O₂ q) :
    ∃ i' rs', AInstanceAt w₂ i'.path i' rs' ∧ IRel w₂ i i' ∧ Key.Matches i'.path q ∧
      ∀ r ∈ rs, ∃ r' ∈ rs', PRel w₂ r r' := by
  have hev : w₂.ctx.evidence = w₁.ctx.evidence := Ctx.evidence_eq hW.prog.symm hW.ann.symm
  revert ih hmade hA
  induction h with
  | root hq =>
    intro _ _ _
    subst hq
    refine ⟨.mk w₂.ctx.prog.root [] [], [], AInstanceAt.root, ?_, List.Forall₂.nil, by simp⟩
    rw [hW.prog]
    exact .same
  | @app q p i j n l e rs hi he hj hp hq ihi =>
    intro ih hmade hA
    subst hq
    obtain ⟨i', rs', hi', hii, hmt, hrs⟩ :=
      ihi (ReadsCov.sub ih fun x hx => List.mem_append_left _ hx)
        (pathMade_prefix hmade rfl) (rowAgree_prefix hA rfl)
    have hcov := (ih ⟨i.frameOf l, e⟩ (by simp) _ hj).2 ⟨i'.frameOf l, e⟩
      ⟨rfl, FRel.ofInstance hii l⟩
    obtain ⟨j', hj', hjj⟩ := Covered.inst hcov
    have he' : w₂.ctx.evidence.application i'.definition n = some (l, e) := by
      rw [IRel.definition hii, hev]; exact he
    have hp' : j'.path = i'.path ++ [.application n] := by
      obtain ⟨f, args, rfl⟩ := application_apply he
      rw [Lemma.Ir.QueryDepthW.QueryTwo.apply_invC hj']
      simp [Instance.frameOf, Frame.positions, Frame.bound, Frame.instance, Instance.path]
    refine ⟨j', rs' ++ [⟨i'.frameOf l, e⟩], ?_, hjj, ?_, ?_⟩
    · rw [hp']
      exact AInstanceAt.app hi' he' hj' hp'
    · rw [hp']
      exact Lemma.Link.QueryGraph.matches_snoc hmt rfl
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r', hr', hpr⟩ := hrs r hr
      exact ⟨r', List.mem_append_left _ hr', hpr⟩
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨⟨i'.frameOf l, e⟩, by simp, rfl, FRel.ofInstance hii l⟩
  | @row q p i r l k D m ts t rs rt hi hD hmm hm ht hf hp hq ihi =>
    intro ih hmade hA
    subst hq
    have hM : ∀ x ∈ rs ++ [⟨i.frame l, m.expr⟩] ++ rt, ∀ o, M x = some o → MayOut w₁ x o :=
      fun x hx o ho => (ih x hx o ho).1
    obtain ⟨i', rs', hi', hii, hmt, hrs⟩ := ihi (ReadsCov.sub ih fun x hx => by simp [hx])
      (pathMade_prefix hmade rfl) (rowAgree_prefix hA rfl)
    obtain ⟨hsite, hargs⟩ := InstanceAt.siteArgs hW hi (fun x hx => hM x (by simp [hx]))
      (pathMade_prefix hmade rfl)
    obtain ⟨n, hn, -, hkn⟩ := hmade p l (k + 1) [] (by simp)
    have hpath : i.path = p := InstanceAt.path_eq hi
    obtain ⟨p', l', d', D', m', hk, hs', hD', hm', hg, -, hseal⟩ :=
      hW.intake₁.legal _ (by rw [hn]; simp)
    obtain ⟨hpp, hl⟩ := List.append_inj' hk (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
    subst hpp hl
    rw [hsite] at hs'
    cases hs'
    rw [hD] at hD'
    cases hD'
    rw [hmm] at hm'
    cases hm'
    obtain ⟨fb, hfb⟩ := given_label hW.planned (by rw [← hW.prog]; exact hD) hmm hg
    have hb : i.argument l = none := hargs l hseal
    have hmM := hM _ (by simp) _ hm
    rw [hfb] at hmM
    obtain ⟨dd, hT, hts⟩ := rows_inv hW.intake₁ hW.supplies_none hmM rfl hb
      (by show w₁.ctx.req (i.path ++ [.label l]) = _; rw [hpath]; exact hn) hD hmm
      (by simp [Value.asList?])
    simp only [Value.list.injEq] at hts
    have ht' : t = .ready (.inst (w₁.ctx.prog.rowInstance i l dd (k + 1))) := by
      rw [hts] at ht
      simp only [rowsOf, List.getElem?_map, List.getElem?_range (by omega : k < n),
        Option.map_some, Option.some.injEq] at ht
      exact ht.symm
    subst ht'
    cases hf
    have hb' : i'.argument l = none := (IRel.argument_none hii l) hb
    have hD2 : w₂.ctx.prog.definitions[i'.definition]? = some D := by
      rw [IRel.definition hii, ← hW.prog]; exact hD
    have hgen : Key.Gen w₂ i.path i'.path := IRel.path hii
    have hreads : ∀ x ∈ rs ++ [⟨i.frame l, m.expr⟩] ++ [], ∃ x' ∈ rs' ++ [⟨i'.frame l, m.expr⟩] ++ [],
        PRel w₂ x x' := by
      intro x hx
      simp only [List.append_nil, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · obtain ⟨x', hx', hpr⟩ := hrs x hx
        exact ⟨x', by simp [hx'], hpr⟩
      · subst hx
        exact ⟨⟨i'.frame l, m.expr⟩, by simp, rfl, .base hii⟩
    rcases (hA p l (k + 1) [] (by simp)).2 with heq | ⟨hn2, ho2⟩
    · -- The target gives the same rows: the same path, the same row.
      have hn2 : w₂.ctx.req (p ++ [.label l]) = some (.rows n) := by rw [← heq]; exact hn
      have hip : i'.path = i.path := Key.Gen.eq_of_req (rest := [.label l]) hW.intake₂ hgen
        (by rw [hpath, hn2]; simp)
      have hn2' : w₂.ctx.req (i'.path ++ [.label l]) = some (.rows n) := by
        rw [hip, hpath]; exact hn2
      have hL : MayOut w₂ ⟨i'.frame l, m.expr⟩ (.val (.list (rowsOf w₂.ctx.prog dd i' l n))) := by
        rw [hfb]
        refine MayOut.step (M := fun _ => none) (rs := [])
          (AStep.step (Step.givenSupplied (rv := .rows n) hb' hD2 hmm hn2' ?_)
            (by rintro ⟨k, hk, -⟩; cases hk) (by intro l b hb; simp [Expr.bodyOp?] at hb))
          (by simp)
        rcases hT with hT | hT
        · rw [hT]; exact ReadsSup.rowsInst rfl
        · rw [hT]; exact ReadsSup.rowsRow
      have hmem : Thunk.ready (.inst (w₂.ctx.prog.rowInstance i' l dd (k + 1))) ∈
          rowsOf w₂.ctx.prog dd i' l n := by
        simp only [rowsOf, List.mem_map, List.mem_range]
        exact ⟨k, by omega, rfl⟩
      refine ⟨w₂.ctx.prog.rowInstance i' l dd (k + 1),
        rs' ++ [⟨i'.frame l, m.expr⟩] ++ [], ?_, ?_, ?_, hreads⟩
      · have := AInstanceAt.row (k := k + 1) hi' hD2 hmm ⟨hb', Or.inl ⟨n, hn2'⟩⟩
          (ElemFrom.list hL rfl hmem) ForceOut.ready rfl
        show AInstanceAt w₂ (i'.path ++ [.label l, .position (k + 1)]) _ _
        simpa [Thunk.reads] using this
      · exact row_related hW.prog hii
      · show Key.Matches (i'.path ++ [.label l, .position (k + 1)])
          (p ++ [.label l, .position (k + 1)])
        rw [show i'.path ++ [Segment.label l, .position (k + 1)] =
            i'.path ++ [.label l] ++ [.position (k + 1)] by simp,
          show p ++ [Segment.label l, .position (k + 1)] =
            p ++ [.label l] ++ [.position (k + 1)] by simp]
        exact Lemma.Link.QueryGraph.matches_snoc (Lemma.Link.QueryGraph.matches_snoc hmt rfl) rfl
    · -- The target may not yet give the rows: a list that a request can supply has a fallback.
      have h0 : Segment.position 0 ∉ i.path ++ [.label l] :=
        no_zero_of_req hW.intake₁ (by rw [hpath, hn]; simp)
      exact (no_open_list hW hnf (by rw [hpath]; exact hsite) h0 (by rw [hpath]; exact ho2) hD hmm
        (E := if m.ty = .list (.inst {dd}) then .inst {dd} else .row dd)
        (by rcases hT with hT | hT <;> simp [hT])).elim

namespace QuerySimGiven

/-! ## The places that reading a supplied value reads -/

/-- What a place read by reading a path relates to in the target: a place that reading a unit at
that path may read. -/
def UnitRead (w₂ : World) (f : Key × Nat × Nat × Int) (r : Place) : Prop :=
  ∃ rs' r', UnitReads w₂ f rs' ∧ r' ∈ rs' ∧ PRel w₂ r r'

theorem PathRead.reads_sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    {M : Memo} (hW : SimWorlds w₁ w₂ O₁ O₂)
    (hnf : ∀ k, O₂ k → w₂.ctx.evidence.KeyOfNoFallback w₂.ctx.prog k) {q : Key}
    {o : Outcome} {rs : List Place} (h : PathRead w₁.ctx M q o rs) (ih : ReadsCov w₁ w₂ M rs)
    (hA : RowAgree w₁ w₂ O₁ O₂ q) (f : Key × Nat × Nat × Int) (hf : f.1 = q) :
    ∀ r ∈ rs, UnitRead w₂ f r := by
  cases h with
  | inst hi hm =>
    obtain ⟨i', rs', hi', hii, hκ, hrs⟩ := InstanceAt.sim hW hnf hi ih hm hA
    rw [← hf] at hκ
    intro r hr
    obtain ⟨r', hr', hpr⟩ := hrs r hr
    exact ⟨_, r', UnitReads.size hκ hi', List.mem_append_left _ hr', hpr⟩
  | @missing p i rest l j D m rs hi hm hD hmm hg hb _ hq _ =>
    obtain ⟨i', rs', hi', hii, hκ, hrs⟩ := InstanceAt.sim hW hnf hi
      (ReadsCov.sub ih fun x hx => List.mem_append_left _ hx) hm
      (rowAgree_prefix hA (x := [.label l, .position j] ++ rest) (by rw [hq]; simp))
    have hD' : w₂.ctx.prog.definitions[i'.definition]? = some D := by
      rw [IRel.definition hii, ← hW.prog]; exact hD
    have hu := UnitReads.list (f := f) (rest := rest) (j := j) (by rw [hf, hq]) hκ hi' hD' hmm
      ⟨(IRel.argument_none hii l) hb, Or.inr hg⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r', hr', hpr⟩ := hrs r hr
      exact ⟨_, r', hu, List.mem_append_left _ hr', hpr⟩
    · simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨_, ⟨i'.frame l, m.expr⟩, hu, by simp, rfl, .base hii⟩

theorem PathsReadW.reads_sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    {M : Memo} (hW : SimWorlds w₁ w₂ O₁ O₂)
    (hnf : ∀ k, O₂ k → w₂.ctx.evidence.KeyOfNoFallback w₂.ctx.prog k) {w : Outcome}
    {ks : List Key} {os : List Outcome} {rj : List Place} (h : PathsReadW w₁.ctx M w ks os rj)
    (ih : ReadsCov w₁ w₂ M rj) (hA : ∀ q ∈ ks, RowAgree w₁ w₂ O₁ O₂ q) :
    ∀ r ∈ rj, ∃ q ∈ ks, ∀ f : Key × Nat × Nat × Int, f.1 = q → UnitRead w₂ f r := by
  revert ih hA
  induction h with
  | nil => intro _ _ r hr; simp at hr
  | @read q rest o os r rr _ hp _ ihr =>
    intro ih hA x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨q, List.mem_cons_self, fun f hf =>
        PathRead.reads_sim hW hnf hp (ReadsCov.sub ih fun y hy => List.mem_append_left _ hy)
          (hA q List.mem_cons_self) f hf x hx⟩
    · obtain ⟨q', hq', hu⟩ := ihr (ReadsCov.sub ih fun y hy => List.mem_append_right _ hy)
        (fun q' hq' => hA q' (List.mem_cons_of_mem _ hq')) x hx
      exact ⟨q', List.mem_cons_of_mem _ hq', hu⟩
  | wrong _ _ ihr =>
    intro ih hA x hx
    obtain ⟨q', hq', hu⟩ := ihr ih (fun q' hq' => hA q' (List.mem_cons_of_mem _ hq')) x hx
    exact ⟨q', List.mem_cons_of_mem _ hq', hu⟩

/-- The instance that a path gives, among the outcomes of the paths, is at the path. -/
theorem PathsReadW.inst_at {c : Ctx} {M : Memo} {w : Outcome} {ks : List Key} {os : List Outcome}
    {rj : List Place} (h : PathsReadW c M w ks os rj) (hw : ∀ v, w ≠ .val v) :
    ∀ (k : Nat) (j : Instance), os[k]? = some (.val (.inst j)) →
      ∃ q rs, ks[k]? = some q ∧ InstanceAt c M q j rs ∧ c.PathMade q ∧ ∀ x ∈ rs, x ∈ rj := by
  induction h with
  | nil => intro k j hk; simp at hk
  | read _ hp _ ih =>
    intro k j hk
    cases k with
    | zero =>
      cases hp with
      | inst hi hm =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Outcome.val.injEq,
          Value.inst.injEq] at hk
        subst hk
        exact ⟨_, _, rfl, hi, hm, fun x hx => List.mem_append_left _ hx⟩
      | missing => simp [Ctx.raise] at hk
    | succ k =>
      obtain ⟨q, rs, hq, hi, hm, hsub⟩ := ih k j (by simpa using hk)
      exact ⟨q, rs, by simpa using hq, hi, hm, fun x hx => List.mem_append_right _ (hsub x hx)⟩
  | wrong _ _ ih =>
    intro k j hk
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      exact absurd hk (hw _)
    | succ k =>
      obtain ⟨q, rs, hq, hi, hm, hsub⟩ := ih k j (by simpa using hk)
      exact ⟨q, rs, by simpa using hq, hi, hm, hsub⟩

/-- The sizes that reading an amount reads relate to places that reading a unit it names may read in
the target. -/
theorem sizes_reads_sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop} {M : Memo} (hW : SimWorlds w₁ w₂ O₁ O₂)
    (hnf : ∀ k, O₂ k → w₂.ctx.evidence.KeyOfNoFallback w₂.ctx.prog k) {w : Outcome}
    {fs : List (Key × Nat × Nat × Int)} {os : List Outcome} {rj : List Place}
    (hj : PathsReadW w₁.ctx M w (fs.map (·.1)) os rj) (hw : ∀ v, w ≠ .val v)
    (ih : ReadsCov w₁ w₂ M rj) (hA : ∀ f ∈ fs, RowAgree w₁ w₂ O₁ O₂ f.1) :
    ∀ r ∈ sizePlaces (fs.map fun f => (f.2.1, f.2.2.1)) os, ∃ f ∈ fs, UnitRead w₂ f r := by
  intro r hr
  obtain ⟨k, nm, j, hnm, hos, rfl⟩ := sizePlaces_mem hr
  rw [List.getElem?_map, Option.map_eq_some_iff] at hnm
  obtain ⟨f, hfk, rfl⟩ := hnm
  obtain ⟨q, rs, hq, hi, hm, hsub⟩ := PathsReadW.inst_at hj hw k j hos
  rw [List.getElem?_map, hfk] at hq
  simp only [Option.map_some, Option.some.injEq] at hq
  subst hq
  have hfm := List.mem_of_getElem? hfk
  obtain ⟨j', rs', hi', hjj, hκ, -⟩ :=
    InstanceAt.sim hW hnf hi (ReadsCov.sub ih hsub) hm (hA f hfm)
  exact ⟨f, hfm, _, ⟨j'.sizeFrame, .sizeOf f.2.1 f.2.2.1⟩,
    UnitReads.size hκ hi', by simp, rfl, .base hjj⟩

mutual

/-- Every place that reading a supplied value reads relates to a place that reading a unit it names
may read in the target. -/
theorem ReadsSup.reads_sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    {M : Memo} (hW : SimWorlds w₁ w₂ O₁ O₂) {Φ : Frame}
    {i : Instance} {l : Nat} {Tm T : Ty} {rv : ReqVal} {rr : List Place} {o : Outcome}
    (hnf : ∀ k, O₂ k → w₂.ctx.evidence.KeyOfNoFallback w₂.ctx.prog k)
    (h : ReadsSup w₁.ctx M Φ i l Tm T rv rr o) (ih : ReadsCov w₁ w₂ M rr)
    (hA : ∀ f, rv.Names f → RowAgree w₁ w₂ O₁ O₂ f.1) :
    ∀ r ∈ rr, ∃ f, rv.Names f ∧ UnitRead w₂ f r := by
  cases h with
  | wrong => intro r hr; simp at hr
  | bool => intro r hr; simp at hr
  | num => intro r hr; simp at hr
  | text => intro r hr; simp at hr
  | amount _ hj _ _ =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨q, hq, hu⟩ := PathsReadW.reads_sim hW hnf hj
        (ReadsCov.sub ih fun x hx => List.mem_append_left _ hx)
        (fun q hq => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
          exact hA f (.amount hf)) r hr
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
      exact ⟨f, .amount hf, hu f rfl⟩
    · obtain ⟨f, hf, hu⟩ := sizes_reads_sim hW hnf hj (fun v => raise_ne_val)
        (ReadsCov.sub ih fun x hx => List.mem_append_left _ hx)
        (fun f hf => hA f (.amount hf)) r hr
      exact ⟨f, .amount hf, hu⟩
  | ratio => intro r hr; simp at hr
  | range _ ha hb _ =>
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨f, hf, hu⟩ := ReadsSup.reads_sim hW hnf ha
        (ReadsCov.sub ih fun x hx => List.mem_append_left _ hx)
        (fun f hf => hA f (.rangeLo hf)) r hr
      exact ⟨f, .rangeLo hf, hu⟩
    · obtain ⟨f, hf, hu⟩ := ReadsSup.reads_sim hW hnf hb
        (ReadsCov.sub ih fun x hx => List.mem_append_right _ hx)
        (fun f hf => hA f (.rangeHi hf)) r hr
      exact ⟨f, .rangeHi hf, hu⟩
  | list _ hi _ =>
    intro r hr
    obtain ⟨x, hx, f, hf, hu⟩ := ReadsItems.reads_sim hW hnf hi ih
      (fun x hx f hf => hA f (.item hx hf)) r hr
    exact ⟨f, .item hx hf, hu⟩
  | rowsInst => intro r hr; simp at hr
  | rowsRow => intro r hr; simp at hr

theorem ReadsItems.reads_sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    {M : Memo} (hW : SimWorlds w₁ w₂ O₁ O₂) {Φ : Frame}
    {i : Instance} {l : Nat} {Tm : Ty} {e : Elem} {items : List ReqVal} {rs : List Place}
    {os : List Outcome}
    (hnf : ∀ k, O₂ k → w₂.ctx.evidence.KeyOfNoFallback w₂.ctx.prog k)
    (h : ReadsItems w₁.ctx M Φ i l Tm e items rs os) (ih : ReadsCov w₁ w₂ M rs)
    (hA : ∀ x ∈ items, ∀ f, x.Names f → RowAgree w₁ w₂ O₁ O₂ f.1) :
    ∀ r ∈ rs, ∃ x ∈ items, ∃ f, x.Names f ∧ UnitRead w₂ f r := by
  cases h with
  | nil => intro r hr; simp at hr
  | cons hx hr =>
    intro r hrm
    rcases List.mem_append.mp hrm with hrm | hrm
    · obtain ⟨f, hf, hu⟩ := ReadsSup.reads_sim hW hnf hx
        (ReadsCov.sub ih fun y hy => List.mem_append_left _ hy)
        (fun f hf => hA _ List.mem_cons_self f hf) r hrm
      exact ⟨_, List.mem_cons_self, f, hf, hu⟩
    · obtain ⟨x, hxm, f, hf, hu⟩ := ReadsItems.reads_sim hW hnf hr
        (ReadsCov.sub ih fun y hy => List.mem_append_right _ hy)
        (fun y hy f hf => hA y (List.mem_cons_of_mem _ hy) f hf) r hrm
      exact ⟨x, List.mem_cons_of_mem _ hxm, f, hf, hu⟩

end

end QuerySimGiven

end Lemma.Ir
