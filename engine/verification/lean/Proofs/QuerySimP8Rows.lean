module
public import Proofs.QuerySimOk
public import Proofs.QuerySimGiven2
public import Proofs.QueryRankWorldPathInv

/-! The rows that reading a unit along a path reads, in a world: an element of a list of rows that
reading a unit reads (`World.RowsRead`) is a row of that list that the request gives, at a position
after its key, or the row that a request may yet give (`rowPath`); and an instance on a path with
no unknown position is at the site of its path. The simulation follows the rows of the source into rows of the target
with these: a row of a list that the source request gives is a row of the list that the target
request gives alike. -/

@[expose] public section

namespace Lemma.Ir

open Classical QuerySimGiven QueryDepthW QueryDepthW.Rank

/-! ## Keys that become the path of the rows that a request may yet give -/

/-- Only the empty key becomes the empty key. -/
theorem p8_gen_nil {w : World} {κ κ' : Key} (h : Key.Gen w κ κ') : κ' = [] → κ = [] := by
  cases h with
  | nil => exact fun _ => rfl
  | same _ => intro e; simp at e
  | row _ _ _ => intro e; simp [rowPath] at e
  | elem _ _ _ => intro e; simp at e

/-- The path of a row that becomes the path of the rows that a request may yet give is the path of
a row of a list that the request does not give. -/
theorem p8_gen_rowPath {w : World} {κ κ' : Key} (h : Key.Gen w κ κ') : κ' = rowPath →
    ∀ a l j, κ = a ++ [.label l, .position j] → w.ctx.req (a ++ [.label l]) = none := by
  cases h with
  | nil => intro e; simp [rowPath] at e
  | @same p p' s h =>
    intro e a l j e2
    obtain ⟨rfl, -⟩ := List.append_inj' (show p' ++ [s] = [] ++ [Segment.position 0] from e) rfl
    rw [p8_gen_nil h rfl] at e2
    have hlen := congrArg List.length e2
    simp at hlen
  | @row p l j _ _ hn =>
    intro _ a l' j' e2
    obtain ⟨rfl, h2⟩ := List.append_inj' e2 rfl
    cases h2
    exact hn
  | elem _ _ _ =>
    intro e
    have hlen := congrArg List.length e
    simp [rowPath] at hlen

/-- A key that ends at a position becomes a key that ends at that position or at the position
`0`. -/
theorem p8_gen_last {w : World} {κ κ' : Key} (h : Key.Gen w κ κ') :
    ∀ a j, κ = a ++ [.position j] →
      ∃ a', κ' = a' ++ [.position j] ∨ κ' = a' ++ [.position 0] := by
  cases h with
  | nil => intro a j e; simp at e
  | @same p p' s h =>
    intro a j e
    obtain ⟨-, h2⟩ := List.append_inj' e rfl
    cases h2
    exact ⟨p', Or.inl rfl⟩
  | row _ _ _ => exact fun _ _ _ => ⟨[], Or.inr rfl⟩
  | @elem p p' s s' j _ _ _ => exact fun _ _ _ => ⟨p' ++ [s'], Or.inr (by simp)⟩

/-! ## The rows of a `given` -/

/-- The lists that a `given` that no argument binds and that reads no fallback may have: their
elements are ready, and an instance among them is a row at its key that the request gives, or the
row that a request may yet give (`rowPath`). -/
theorem p8_given_list {w : World} {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
    {m : MemberDecl}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hat : w.ctx.evidence.AtSite Φ.instance.definition Φ.instance.path)
    (hb : Φ.instance.argument l = none)
    (hrq : (∃ n, w.ctx.req (Φ.keyOf l) = some (.rows n)) ∨ fb = none)
    {v : Value} (h : MayOut w ⟨Φ, .given l fb⟩ (.val v)) {ts : List Thunk}
    (hv : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) :
    ∃ x, t = .ready x ∧ ∀ j, x = .inst j → ∃ dd,
      (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧ j.definition = dd ∧
        ((∃ k n, w.ctx.req (Φ.keyOf l) = some (.rows n) ∧
            j.path = Φ.keyOf l ++ [.position (k + 1)]) ∨
          j.path = rowPath) := by
  have hrig : ¬ v.Rigid := fun h0 => by
    rw [Value.Rigid.asList_none h0] at hv
    cases hv
  generalize ho : Outcome.val v = o at h
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ _ =>
      cases hs with
      | givenBound hb' => rw [hb] at hb'; cases hb'
      | givenSupplied hb' hD' hm' hreq hRS =>
        rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        rcases QuerySimGiven.ReadsSup.out_cases hRS ho.symm with hs0 | ⟨ts', rfl, hts⟩ |
          ⟨n, dd, hrv, hT, rfl⟩
        · exact (hrig hs0).elim
        · simp only [Value.asList?, Option.some.injEq] at hv
          subst hv
          obtain ⟨x, rfl, hx⟩ := hts t ht
          exact ⟨x, rfl, fun j hj => (Lemma.Ir.Value.Rigid.ne_inst hx j hj).elim⟩
        · simp only [Value.asList?, Option.some.injEq] at hv
          subst hv hrv
          simp only [QuerySimGiven.rowsOf, List.mem_map, List.mem_range] at ht
          obtain ⟨k, -, rfl⟩ := ht
          refine ⟨_, rfl, fun j hj => ?_⟩
          cases hj
          exact ⟨dd, hT, rfl, Or.inl ⟨k, n, hreq, by simp [Frame.keyOf, Instance.path, Program.rowInstance]⟩⟩
      | givenFallback hb' hreq hM =>
        rcases hrq with ⟨n, hn⟩ | h0
        · have : w.ctx.req (Φ.keyOf l) = none := hreq
          rw [hn] at this
          cases this
        · cases h0
      | givenPresent => simp [Ctx.raise] at ho
    | supplied hb' hD' hm' hs ho' =>
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      cases ho' with
      | shape => simp [Ctx.raise] at ho
      | rows hT =>
        simp only [Outcome.val.injEq] at ho
        subst ho
        simp only [Value.asList?, Option.some.injEq] at hv
        subst hv
        simp only [List.mem_singleton] at ht
        subst ht
        refine ⟨_, rfl, fun j hj => ?_⟩
        cases hj
        rw [World.possibleRow_eq (Or.inr hat)]
        exact ⟨_, hT, rfl, Or.inr rfl⟩
    | openReads => simp [Ctx.raise] at ho
    | keys hx => rcases hx with ⟨h0, -⟩ | ⟨h0, -⟩ <;> cases h0
  | free _ _ hv => exact (hrig (hv _ ho.symm)).elim
  | split _ _ _ hv => exact (hrig (hv _ ho.symm)).elim
  | opened _ _ _ _ hv => exact (hrig (hv _ ho.symm)).elim
  | unknown _ hv => exact (hrig (hv _ ho.symm)).elim
  | pick hx => simp [Expr.picksFrom?] at hx
  | pickFree _ _ _ hv => exact (hrig (hv _ ho.symm)).elim
  | changing _ _ hv => exact (hrig (hv _ ho.symm)).elim

/-- An element of such a `given` that may be an instance is a row at its key that the request
gives, or the row that a request may yet give, of the definition of a type of rows or instances of
the member. -/
theorem p8_given_elem {w : World} {Φ : Frame} {l : Nat} {fb : Option Expr}
    {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hat : w.ctx.evidence.AtSite Φ.instance.definition Φ.instance.path)
    (hb : Φ.instance.argument l = none)
    (hrq : (∃ n, w.ctx.req (Φ.keyOf l) = some (.rows n)) ∨ fb = none) {t : Thunk}
    (h : ElemFrom w ⟨Φ, .given l fb⟩ t) {j : Instance} (hj : ForceOut w t (.val (.inst j))) :
    ∃ dd, (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧ j.definition = dd ∧
      ((∃ k n, w.ctx.req (Φ.keyOf l) = some (.rows n) ∧
          j.path = Φ.keyOf l ++ [.position (k + 1)]) ∨
        j.path = rowPath) := by
  cases h with
  | list hmo hv ht =>
    obtain ⟨x, rfl, hx⟩ := p8_given_list hD hm hat hb hrq hmo hv ht
    cases hj
    exact hx j rfl
  | pass _ hf _ =>
    simp only [Place.Flows] at hf
    obtain ⟨e, Ψ, ha, -⟩ := hf
    rw [hb] at ha
    cases ha
  | picked hx => simp [Expr.picksFrom?] at hx
  | fallback _ hr _ _ =>
    rcases hrq with ⟨n, hn⟩ | h0
    · rw [hn] at hr
      cases hr
    · cases h0

/-- The member that reading a unit along a path reads is the `given` of its label, and it reads
no fallback: the request gives its rows, at the site of the instance, or it has none. -/
theorem p8_member_given {w : World} (hP : ∃ A, Planned w.ctx.prog A)
    (hI : w.ctx.Intake) {i : Instance} {l : Nat} {D : Definition} {m : MemberDecl}
    (hsite : Segment.position 0 ∉ i.path → w.ctx.evidence.site i.path = some i.definition)
    (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
    (hr : w.RowsRead i l m) :
    ∃ fb, m.expr = .given l fb ∧ ((∃ n, w.ctx.req ((i.frame l).keyOf l) = some (.rows n)) ∨
      fb = none) := by
  rcases hr.2 with ⟨n, hn⟩ | hg
  · have h0 : Segment.position 0 ∉ i.path ++ [.label l] := no_zero_of_req hI (by rw [hn]; simp)
    have hs := hsite (fun h => h0 (List.mem_append_left _ h))
    obtain ⟨p', l', d', D', m', hk, hs', hD', hm', hg, -⟩ := hI.legal _ (by rw [hn]; simp)
    obtain ⟨hpp, hl⟩ := List.append_inj' hk (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
    subst hpp hl
    rw [hs] at hs'
    cases hs'
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    obtain ⟨A, hPl⟩ := hP
    obtain ⟨fb, hfb⟩ := given_label hPl hD hm hg
    exact ⟨fb, hfb, Or.inl ⟨n, hn⟩⟩
  · exact ⟨none, hg, Or.inr rfl⟩

/-- A concrete site witnesses agreement with every site matching the instance path. -/
theorem p8_at_site {w : World} {q : Key} {i : Instance} {rs : List Place}
    (hi : AInstanceAt w q i rs) (hs : w.ctx.evidence.site q = some i.definition) :
    w.ctx.evidence.AtSite i.definition i.path :=
  ms_of_site (by rw [hi.path_eq]; exact hs)
    (by rw [hi.path_eq]; exact (QuerySimBasic.site_label ((Ctx.sitesRight _ _ _).mp hs)).1)

/-- An instance that the world reaches at a key with no unknown position is at the site of the
key. -/
theorem p8_site {w : World} (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake) {q : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w q i rs) (h0 : Segment.position 0 ∉ q) :
    w.ctx.evidence.site q = some i.definition :=
  match h with
  | .root => (Ctx.sitesRight _ [] _).mpr Site.root
  | .app (l := l) hi he hj _ => by
    have hs := p8_site hP hI hi (fun h => h0 (List.mem_append_left _ h))
    obtain ⟨f, args, rfl⟩ := application_apply he
    rw [Lemma.Ir.QueryDepthW.QueryTwo.apply_invC hj]
    exact (Ctx.sitesRight _ _ _).mpr (Site.app ((Ctx.sitesRight _ _ _).mp hs) ⟨l, he⟩)
  | .row (i := i) (l := l) (k := k) hi hD hmm hr ht hF _ => by
    have hpath := hi.path_eq
    have hs := p8_site hP hI hi (fun h => h0 (List.mem_append_left _ h))
    obtain ⟨fb, hfb, hrq⟩ := p8_member_given hP hI (fun _ => by rw [hpath]; exact hs) hD hmm hr
    rw [hfb] at ht
    obtain ⟨dd, hT, hdd, -⟩ := p8_given_elem (Φ := i.frame l) hD hmm (p8_at_site hi hs) hr.1 hrq ht hF
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        exact (h0 (by simp)).elim
      · exact hk
    rw [hdd]
    exact (Ctx.sitesRight _ _ _).mpr (Site.row ((Ctx.sitesRight _ _ _).mp hs) hD hmm
      (by rw [hfb]; trivial) hT hk)
termination_by structural h

/-- The element at a list of rows that reading a unit along a path reads, when it may be an
instance: a ready row of the definition of the member, with the assignments of its owner. -/
theorem p8_row_ready {w : World} (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake) {q : Key} {i r : Instance}
    {rs : List Place} (hi : AInstanceAt w q i rs)
    (hsite : w.ctx.evidence.site q = some i.definition) {l k : Nat} {D : Definition}
    {m : MemberDecl} {t : Thunk} (hD : w.ctx.prog.definitions[i.definition]? = some D)
    (hm : D.member l = some m) (hr : w.RowsRead i l m) (ht : ElemFrom w ⟨i.frame l, m.expr⟩ t)
    (hf : ForceOut w t (.val (.inst r))) (hp : r.path = q ++ [.label l, .position k]) :
    1 ≤ k ∧ ∃ dd, (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧
      r = w.ctx.prog.rowInstance i l dd k ∧ t = .ready (.inst r) := by
  have hpath := hi.path_eq
  obtain ⟨fb, hfb, hrq⟩ := p8_member_given hP hI (fun _ => by rw [hpath]; exact hsite) hD hm hr
  rw [hfb] at ht
  obtain ⟨dd, hT, hdd, hor⟩ := p8_given_elem (Φ := i.frame l) hD hm (p8_at_site hi hsite) hr.1 hrq ht hf
  obtain ⟨x, rfl, hx⟩ := RKP.given_elem (Φ := i.frame l) hD hm hr.1 hrq hT ht
  cases hf
  obtain ⟨ha, -⟩ := hx r rfl
  refine ⟨?_, dd, hT, ?_, rfl⟩
  · rcases hor with ⟨k', n, -, he⟩ | he
    · rw [hp] at he
      have := congrArg List.getLast? he
      simp at this
      omega
    · rw [hp] at he
      have := congrArg List.length he
      simp [rowPath] at this
  · rcases ha with ⟨j, hj⟩ | hj
    · have hlast := congrArg List.getLast? hp
      rw [hj] at hlast
      have hjk : j = k := by simpa [Program.rowInstance, Instance.path] using hlast
      rw [hdd, hjk] at hj
      exact hj
    · rw [hj] at hp
      have := congrArg List.length hp
      simp [rowPath, Instance.path] at this

/-- **A key of an instance has no position `0`.** -/
theorem p8_ainst_no_zero {w : World} (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake) {q : Key} {i : Instance}
    {rs : List Place} (h : AInstanceAt w q i rs) : Segment.position 0 ∉ q :=
  match h with
  | .root => by simp
  | .app hi _ _ _ => by simpa using p8_ainst_no_zero hP hI hi
  | .row hi hD hmm hr ht hf hp => by
    have h0 := p8_ainst_no_zero hP hI hi
    have := (p8_row_ready hP hI hi (p8_site hP hI hi h0) hD hmm hr ht hf hp).1
    simp only [List.mem_append, h0, List.mem_cons, List.not_mem_nil, or_false, false_or,
      reduceCtorEq, Segment.position.injEq]
    omega
termination_by structural h

/-- Every instance reached by a unit path has its own definition at the site. -/
theorem p8_ainst_at_site {w : World} (hP : ∃ A, Planned w.ctx.prog A) (hI : w.ctx.Intake)
    {q : Key} {i : Instance} {rs : List Place} (hi : AInstanceAt w q i rs) :
    w.ctx.evidence.AtSite i.definition i.path :=
  p8_at_site hi (p8_site hP hI hi (p8_ainst_no_zero hP hI hi))

/-- The source program is planned. -/
theorem p8_planned₁ {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) : ∃ A, Planned w₁.ctx.prog A :=
  ⟨_, by rw [hW.prog]; exact hW.planned⟩

/-- The target reads the list that the source reads along a path, at a related instance; the
member is the `given` of its label. -/
theorem p8_rowsRead_sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂)
    {p : Key} {i i' : Instance} {rs : List Place} {l : Nat} {D : Definition} {m : MemberDecl}
    (hi : AInstanceAt w₁ p i rs) (hI : IRel w₂ i i')
    (hD : w₁.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
    (hr : w₁.RowsRead i l m) (hag : LocalAgree w₁ w₂ O₁ O₂ ⟨i.frame l, m.expr⟩) :
    w₂.RowsRead i' l m ∧ ∃ fb, m.expr = .given l fb := by
  have hsite : Segment.position 0 ∉ i.path → w₁.ctx.evidence.site i.path = some i.definition :=
    fun h0 => by
      rw [hi.path_eq] at h0 ⊢
      exact p8_site (p8_planned₁ hW) hW.intake₁ hi h0
  obtain ⟨fb, hfb, hrq⟩ := p8_member_given (p8_planned₁ hW) hW.intake₁ hsite hD hm hr
  have hb' : i'.argument l = none := (IRel.argument_none hI l) hr.1
  refine ⟨⟨hb', ?_⟩, fb, hfb⟩
  rcases hrq with ⟨n, hn⟩ | hf0
  · have hn' : w₁.ctx.req (i.path ++ [.label l]) = some (.rows n) := hn
    have h0 : Segment.position 0 ∉ i.path ++ [.label l] :=
      no_zero_of_req hW.intake₁ (by rw [hn']; simp)
    have hcons : w₁.Consults ⟨i.frame l, m.expr⟩ (i.path ++ [.label l]) :=
      ⟨i.frame l, l, fb, by rw [hfb], hr.1, Or.inl (Lemma.Ir.QueryFinitePattern.finP_matches_self h0)⟩
    rcases (hag.keys _ hcons).2 with heq | ⟨-, ho⟩
    · have hn2 : w₂.ctx.req (i.path ++ [.label l]) = some (.rows n) := by rw [← heq]; exact hn'
      have hip : i'.path = i.path :=
        Key.Gen.eq_of_req (rest := [.label l]) hW.intake₂ (IRel.path hI) (by rw [hn2]; simp)
      exact Or.inl ⟨n, by rw [hip]; exact hn2⟩
    · obtain ⟨p'', l'', d, D'', m'', hk, hs, hD'', hm'', hg0⟩ := hnf.2 _ ho
      obtain ⟨hpp, hl⟩ := List.append_inj' hk (by simp)
      simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
      subst hpp hl
      have hev : w₂.ctx.evidence = w₁.ctx.evidence := Ctx.evidence_eq hW.prog.symm hW.ann.symm
      rw [hev, hsite (fun h => h0 (List.mem_append_left _ h))] at hs
      cases hs
      rw [← hW.prog, hD] at hD''
      cases hD''
      rw [hm] at hm''
      cases hm''
      exact Or.inr hg0
  · subst hf0
    exact Or.inr hfb

/-- A list of rows that the source request gives, at an instance that the source reaches along a
path, the target request gives alike, at the related instance, which is at the same path: a target
that may yet supply only keys of members with no fallback may not yet supply a list
(`no_open_list`). -/
theorem p8_rows_sim {w₁ w₂ : World} {O₁ O₂ : Key → Prop}
    (hW : SimWorlds w₁ w₂ O₁ O₂) (hnf : SimNoFallback w₂ O₂)
    {p : Key} {i i' : Instance} {rs : List Place} {l : Nat} {D : Definition} {m : MemberDecl}
    {fb : Option Expr} {n : Nat} {E : Elem}
    (hi : AInstanceAt w₁ p i rs) (hI : IRel w₂ i i')
    (hD : w₁.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
    (hb : i.argument l = none) (hfb : m.expr = .given l fb)
    (hag : LocalAgree w₁ w₂ O₁ O₂ ⟨i.frame l, m.expr⟩)
    (hn : w₁.ctx.req (i.path ++ [.label l]) = some (.rows n)) (hT : m.ty = .list E) :
    i'.path = i.path ∧ w₂.ctx.req (i'.path ++ [.label l]) = some (.rows n) := by
  have h0 : Segment.position 0 ∉ i.path ++ [.label l] :=
    no_zero_of_req hW.intake₁ (by rw [hn]; simp)
  have hcons : w₁.Consults ⟨i.frame l, m.expr⟩ (i.path ++ [.label l]) :=
    ⟨i.frame l, l, fb, by rw [hfb], hb, Or.inl (Lemma.Ir.QueryFinitePattern.finP_matches_self h0)⟩
  rcases (hag.keys _ hcons).2 with heq | ⟨-, ho⟩
  · have hn2 : w₂.ctx.req (i.path ++ [.label l]) = some (.rows n) := by rw [← heq]; exact hn
    have hip : i'.path = i.path :=
      Key.Gen.eq_of_req (rest := [.label l]) hW.intake₂ (IRel.path hI) (by rw [hn2]; simp)
    exact ⟨hip, by rw [hip]; exact hn2⟩
  · have hsite : w₁.ctx.evidence.site i.path = some i.definition := by
      have h0' : Segment.position 0 ∉ i.path := fun h => h0 (List.mem_append_left _ h)
      rw [hi.path_eq] at h0' ⊢
      exact p8_site (p8_planned₁ hW) hW.intake₁ hi h0'
    exact (no_open_list hW hnf.2 hsite h0 ho hD hm hT).elim

/-- A row that the world reads along a path is at a position of the list whose rows its request
gives, or is the row that a request may yet give, in a world whose requests may give rows; the
member is a list of rows or of instances. -/
theorem p8_row_path {w : World} {i r : Instance} {l : Nat} {fb : Option Expr}
    {D : Definition} {m : MemberDecl} {t : Thunk}
    (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
    (hat : w.ctx.evidence.AtSite i.definition i.path)
    (hr : w.RowsRead i l m) (hfb : m.expr = .given l fb)
    (ht : ElemFrom w ⟨i.frame l, m.expr⟩ t) (hF : ForceOut w t (.val (.inst r))) :
    (∃ E, m.ty = .list E) ∧
      ((∃ k n, w.ctx.req (i.path ++ [.label l]) = some (.rows n) ∧
          r.path = i.path ++ [.label l, .position (k + 1)]) ∨
        r.path = rowPath) := by
  have hrq : (∃ n, w.ctx.req ((i.frame l).keyOf l) = some (.rows n)) ∨ fb = none := by
    rcases hr.2 with hn | hg
    · exact Or.inl hn
    · rw [hfb] at hg
      cases hg
      exact Or.inr rfl
  rw [hfb] at ht
  obtain ⟨dd, hT, -, hp⟩ := p8_given_elem (Φ := i.frame l) hD hm hat hr.1 hrq ht hF
  refine ⟨by rcases hT with h | h <;> exact ⟨_, h⟩, ?_⟩
  rcases hp with ⟨k, n, hn, hp⟩ | hp
  · exact Or.inl ⟨k, n, hn, by simpa [Frame.keyOf, Instance.frame, Frame.instance] using hp⟩
  · exact Or.inr hp

end Lemma.Ir
