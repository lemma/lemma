module
public import Proofs.QuerySimOk
public import Proofs.QueryRankWorldPathInv
public import Proofs.QueryDepthW

/-! The rows that reading a unit along a path reads, in a world (P8 of the simulation,
RFC-violations §7): an element of a list of rows that reading a unit reads (`World.RowsRead`) is a
row of that list, at a position after its key; and an instance on a path with no unknown position
is at the site of its path. The simulation follows the rows of the source into rows of the target
with these. -/

@[expose] public section

namespace Lemma.Ir

open Classical QuerySimGiven QueryDepthW QueryDepthW.Rank

/-- The lists that a `given` that no argument binds and that reads no fallback may have: their
elements are ready, and an instance among them is a row at its key. -/
theorem p8_given_list {w : World} {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition}
    {m : MemberDecl}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hb : Φ.instance.argument l = none)
    (hrq : (∃ n, w.ctx.req (Φ.keyOf l) = some (.rows n)) ∨ fb = none)
    {v : Value} (h : MayOut w ⟨Φ, .given l fb⟩ (.val v)) {ts : List Thunk}
    (hv : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) :
    ∃ x, t = .ready x ∧ ∀ j, x = .inst j → ∃ k dd,
      (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧ j.definition = dd ∧
        j.path = Φ.keyOf l ++ [.position k] := by
  have hrig : ¬ v.Rigid := fun h0 => by
    rw [Value.Rigid.asList_none h0] at hv
    cases hv
  generalize ho : Outcome.val v = o at h
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ _ _ =>
      cases hs with
      | givenBound hb' => rw [hb] at hb'; cases hb'
      | givenSupplied hb' hD' hm' hreq hRS =>
        rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        rcases QuerySimGiven.ReadsSup.out_cases hRS ho.symm with hs0 | ⟨ts', rfl, hts⟩ |
          ⟨n, dd, -, hT, rfl⟩
        · exact (hrig hs0).elim
        · simp only [Value.asList?, Option.some.injEq] at hv
          subst hv
          obtain ⟨x, rfl, hx⟩ := hts t ht
          exact ⟨x, rfl, fun j hj => (TS.rigid_not_inst hx j hj).elim⟩
        · simp only [Value.asList?, Option.some.injEq] at hv
          subst hv
          simp only [QuerySimGiven.rowsOf, List.mem_map, List.mem_range] at ht
          obtain ⟨k, -, rfl⟩ := ht
          refine ⟨_, rfl, fun j hj => ?_⟩
          cases hj
          exact ⟨k + 1, dd, hT, rfl, by simp [Frame.keyOf, Instance.path]⟩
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
      | rows hT hN =>
        simp only [Outcome.val.injEq] at ho
        subst ho
        simp only [Value.asList?, Option.some.injEq] at hv
        subst hv
        simp only [List.mem_singleton] at ht
        subst ht
        refine ⟨_, rfl, fun j hj => ?_⟩
        cases hj
        exact ⟨0, _, hT, rfl, rfl⟩
    | openReads => simp [Ctx.raise] at ho
    | keys hx => rcases hx with ⟨h0, -⟩ | ⟨h0, -⟩ <;> cases h0
  | free _ _ hv => exact (hrig (hv _ ho.symm)).elim
  | split _ _ _ hv => exact (hrig (hv _ ho.symm)).elim
  | opened _ _ _ _ hv => exact (hrig (hv _ ho.symm)).elim
  | unknown _ hv => exact (hrig (hv _ ho.symm)).elim
  | pick hx => simp [Expr.picksFrom?] at hx
  | pickFree _ _ _ hv => exact (hrig (hv _ ho.symm)).elim
  | changing _ _ hv => exact (hrig (hv _ ho.symm)).elim

/-- An element of such a `given` that may be an instance is a row at its key, of the definition of
a type of rows or instances of the member. -/
theorem p8_given_elem {w : World} {Φ : Frame} {l : Nat} {fb : Option Expr}
    {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hb : Φ.instance.argument l = none)
    (hrq : (∃ n, w.ctx.req (Φ.keyOf l) = some (.rows n)) ∨ fb = none) {t : Thunk}
    (h : ElemFrom w ⟨Φ, .given l fb⟩ t) {j : Instance} (hj : ForceOut w t (.val (.inst j))) :
    ∃ k dd, (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧ j.definition = dd ∧
      j.path = Φ.keyOf l ++ [.position k] := by
  cases h with
  | list hmo hv ht =>
    obtain ⟨x, rfl, hx⟩ := p8_given_list hD hm hb hrq hmo hv ht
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
theorem p8_member_given {w : World} (hP : ∃ A L, Planned w.ctx.prog A L)
    (hI : ∃ N, w.ctx.Intake N) {i : Instance} {l : Nat} {D : Definition} {m : MemberDecl}
    (hsite : Segment.position 0 ∉ i.path → w.ctx.evidence.site i.path = some i.definition)
    (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
    (hr : w.RowsRead i l m) :
    ∃ fb, m.expr = .given l fb ∧ ((∃ n, w.ctx.req ((i.frame l).keyOf l) = some (.rows n)) ∨
      fb = none) := by
  rcases hr.2 with ⟨n, hn⟩ | hg
  · have h0 : Segment.position 0 ∉ i.path ++ [.label l] := no_zero_of_req hI (by rw [hn]; simp)
    have hs := hsite (fun h => h0 (List.mem_append_left _ h))
    obtain ⟨N, hN⟩ := hI
    obtain ⟨p', l', d', D', m', hk, hs', hD', hm', hg, -⟩ := hN.1 _ (by rw [hn]; simp)
    obtain ⟨hpp, hl⟩ := List.append_inj' hk (by simp)
    simp only [List.cons.injEq, Segment.label.injEq, and_true] at hl
    subst hpp hl
    rw [hs] at hs'
    cases hs'
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    obtain ⟨A, L, hPl⟩ := hP
    obtain ⟨fb, hfb⟩ := given_label hPl hD hm hg
    exact ⟨fb, hfb, Or.inl ⟨n, hn⟩⟩
  · exact ⟨none, hg, Or.inr rfl⟩

/-- An instance that the world reaches at a key with no unknown position is at the site of the
key. -/
theorem p8_site {w : World} (hP : ∃ A L, Planned w.ctx.prog A L) (hI : ∃ N, w.ctx.Intake N)
    (hO : ∀ k, w.Open k → w.ctx.req k = none) {q : Key} {i : Instance} {rs : List Place}
    (h : AInstanceAt w q i rs) (h0 : Segment.position 0 ∉ q) :
    w.ctx.evidence.site q = some i.definition :=
  match h with
  | .root => (Ctx.sitesRight _ [] _).mpr Site.root
  | .app (l := l) hi he hj _ => by
    have hs := p8_site hP hI hO hi (fun h => h0 (List.mem_append_left _ h))
    obtain ⟨f, args, rfl⟩ := application_apply he
    rw [MayOut.apply_inv hj]
    exact (Ctx.sitesRight _ _ _).mpr (Site.app ((Ctx.sitesRight _ _ _).mp hs) ⟨l, he⟩)
  | .row (i := i) (l := l) (k := k) hi hD hmm hr ht hF _ => by
    have hpath := hi.path_eq
    have hs := p8_site hP hI hO hi (fun h => h0 (List.mem_append_left _ h))
    obtain ⟨fb, hfb, hrq⟩ := p8_member_given hP hI (fun _ => by rw [hpath]; exact hs) hD hmm hr
    rw [hfb] at ht
    obtain ⟨k', dd, hT, hdd, -⟩ := p8_given_elem (Φ := i.frame l) hD hmm hr.1 hrq ht hF
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        exact (h0 (by simp)).elim
      · exact hk
    rw [hdd]
    exact (Ctx.sitesRight _ _ _).mpr (Site.row ((Ctx.sitesRight _ _ _).mp hs) hD hmm
      (by rw [hfb]; trivial) hT hk)
termination_by structural h

/-- The source program is planned. -/
theorem p8_planned₁ {w₁ w₂ : World} (hW : SimWorlds w₁ w₂) : ∃ A L, Planned w₁.ctx.prog A L := by
  obtain ⟨L, hP⟩ := hW.planned
  exact ⟨_, L, by rw [hW.prog]; exact hP⟩

/-- The target reads the list that the source reads along a path, at a related instance; the
member is the `given` of its label. -/
theorem p8_rowsRead_sim {w₁ w₂ : World} (hW : SimWorlds w₁ w₂) (hnf : SimNoFallback w₂)
    {p : Key} {i i' : Instance} {rs : List Place} {l : Nat} {D : Definition} {m : MemberDecl}
    (hi : AInstanceAt w₁ p i rs) (hI : IRel w₂ i i')
    (hD : w₁.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
    (hr : w₁.RowsRead i l m) (hag : LocalAgree w₁ w₂ ⟨i.frame l, m.expr⟩) :
    w₂.RowsRead i' l m ∧ ∃ fb, m.expr = .given l fb := by
  have hO₁ : ∀ k, w₁.Open k → w₁.ctx.req k = none := fun k hk => (hW.open₁ k hk).1
  have hsite : Segment.position 0 ∉ i.path → w₁.ctx.evidence.site i.path = some i.definition :=
    fun h0 => by
      rw [hi.path_eq] at h0 ⊢
      exact p8_site (p8_planned₁ hW) hW.intake₁ hO₁ hi h0
  obtain ⟨fb, hfb, hrq⟩ := p8_member_given (p8_planned₁ hW) hW.intake₁ hsite hD hm hr
  have hb' : i'.argument l = none := (IRel.argument_none hI l).mp hr.1
  refine ⟨⟨hb', ?_⟩, fb, hfb⟩
  rcases hrq with ⟨n, hn⟩ | hf0
  · have hn' : w₁.ctx.req (i.path ++ [.label l]) = some (.rows n) := hn
    have h0 : Segment.position 0 ∉ i.path ++ [.label l] :=
      no_zero_of_req hW.intake₁ (by rw [hn']; simp)
    have hcons : w₁.Consults ⟨i.frame l, m.expr⟩ (i.path ++ [.label l]) :=
      ⟨i.frame l, l, fb, by rw [hfb], hr.1, Or.inl (Key.matches_self h0)⟩
    rcases (hag _ hcons).2 with heq | ⟨-, ho⟩
    · have hn2 : w₂.ctx.req (i.path ++ [.label l]) = some (.rows n) := by rw [← heq]; exact hn'
      have hip : i'.path = i.path :=
        Key.Gen.eq_of_req (rest := [.label l]) hW.intake₂ (IRel.path hI) (by rw [hn2]; simp)
      exact Or.inl ⟨n, by rw [hip]; exact hn2⟩
    · obtain ⟨p'', l'', d, D'', m'', hk, hs, hD'', hm'', hg0⟩ := hnf _ ho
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

/-- A row that the target reads along a path is at a position of the list. -/
theorem p8_row_path {w : World} {i r : Instance} {l : Nat} {fb : Option Expr}
    {D : Definition} {m : MemberDecl} {t : Thunk}
    (hD : w.ctx.prog.definitions[i.definition]? = some D) (hm : D.member l = some m)
    (hr : w.RowsRead i l m) (hfb : m.expr = .given l fb)
    (ht : ElemFrom w ⟨i.frame l, m.expr⟩ t) (hF : ForceOut w t (.val (.inst r))) :
    ∃ k, r.path = i.path ++ [.label l, .position k] := by
  have hrq : (∃ n, w.ctx.req ((i.frame l).keyOf l) = some (.rows n)) ∨ fb = none := by
    rcases hr.2 with hn | hg
    · exact Or.inl hn
    · rw [hfb] at hg
      cases hg
      exact Or.inr rfl
  rw [hfb] at ht
  obtain ⟨k, -, -, -, hp⟩ := p8_given_elem (Φ := i.frame l) hD hm hr.1 hrq ht hF
  exact ⟨k, by simpa [Frame.keyOf, Instance.frame, Frame.instance] using hp⟩

end Lemma.Ir
