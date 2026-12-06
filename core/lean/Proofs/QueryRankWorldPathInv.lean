module
public import Proofs.QueryRankWorldPathBase

/-! Part R, the `given` and path group (prefix `RKP`): what the world gives at a path. The keys that a
key with unknown positions matches; the site of the row a path passes through; the units that a
supplied value names; the instance that an application may be; and the lists that a `given` that
reads no fallback and no argument may have: ready rows with no argument, of the definition of its
type, when its type is a list of rows or instances, and then it reads nothing in the world. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Keys -/

theorem RKP.matches_snoc : ∀ {p q : Key} {s : Segment}, Key.Matches (p ++ [s]) q →
    ∃ q0 y, q = q0 ++ [y] ∧ Key.Matches p q0 ∧ Segment.Matches s y
  | [], q, s, h => by
    cases h with
    | cons hsy hn =>
      cases hn
      exact ⟨[], _, rfl, List.Forall₂.nil, hsy⟩
  | a :: p, q, s, h => by
    cases h with
    | cons hab hr =>
      obtain ⟨q0, y, rfl, hm, hsy⟩ := RKP.matches_snoc hr
      exact ⟨_ :: q0, y, rfl, List.Forall₂.cons hab hm, hsy⟩

theorem RKP.matches_app {p q : Key} {n : Nat} (h : Key.Matches (p ++ [.application n]) q) :
    ∃ q0, q = q0 ++ [.application n] ∧ Key.Matches p q0 := by
  obtain ⟨q0, y, rfl, hm, hy⟩ := RKP.matches_snoc h
  have hy' : Segment.application n = y := by simpa [Segment.Matches] using hy
  subst hy'
  exact ⟨q0, rfl, hm⟩

theorem RKP.matches_row {p q : Key} {l k : Nat}
    (h : Key.Matches (p ++ [.label l, .position k]) q) :
    ∃ q0 j, q = q0 ++ [.label l, .position j] ∧ Key.Matches p q0 := by
  have h' : Key.Matches ((p ++ [.label l]) ++ [.position k]) q := by simpa using h
  obtain ⟨q1, y, rfl, hm1, hy⟩ := RKP.matches_snoc h'
  obtain ⟨q0, x, rfl, hm0, hx⟩ := RKP.matches_snoc hm1
  have hx' : Segment.label l = x := by simpa [Segment.Matches] using hx
  subst hx'
  obtain ⟨j, rfl⟩ : ∃ j, y = .position j := by
    cases k with
    | zero =>
      obtain ⟨j, rfl, -⟩ := hy
      exact ⟨j, rfl⟩
    | succ k =>
      have : Segment.position (k + 1) = y := hy
      exact ⟨k + 1, this.symm⟩
  exact ⟨q0, j, by simp, hm0⟩

/-! ## Sites -/

/-- The path to a row that a site passes through is a site. -/
theorem RKP.site_row_prefix {P : Program} {ev : Evidence} {k : Key} {d : Nat} (h : Site P ev k d) :
    ∀ q l j rest, k = q ++ [.label l, .position j] ++ rest →
      ∃ d', Site P ev (q ++ [.label l, .position j]) d' := by
  induction h with
  | root => intro q l j rest he; simp at he
  | @app p d n f args hs ha ih =>
    intro q l j rest he
    rcases List.eq_nil_or_concat rest with rfl | ⟨rest0, x, rfl⟩
    · have := congrArg List.getLast? he
      simp at this
    · have he' : p ++ [.application n] = (q ++ [.label l, .position j] ++ rest0) ++ [x] := by
        simpa using he
      exact ih q l j rest0 (List.append_inj' he' rfl).1
  | @row p d0 l' f j' D m hs hD hm hg ht hj ih =>
    intro q l j rest he
    rcases List.eq_nil_or_concat rest with rfl | ⟨rest0, x, rfl⟩
    · rw [List.append_nil] at he
      rw [← he]
      exact ⟨f, Site.row hs hD hm hg ht hj⟩
    · rcases List.eq_nil_or_concat rest0 with rfl | ⟨rest1, y, rfl⟩
      · have he' : (p ++ [.label l']) ++ [.position j'] = (q ++ [.label l, .position j]) ++ [x] := by
          simpa using he
        have h1 := (List.append_inj' he' rfl).1
        have := congrArg List.getLast? h1
        simp at this
      · have he' : p ++ [.label l', .position j'] =
            (q ++ [.label l, .position j] ++ rest1) ++ [y, x] := by simpa using he
        exact ih q l j rest1 (List.append_inj' he' rfl).1

/-- The site of a row that a site passes through: the site of its instance, whose member is a
`given` of a list of rows or instances of the definition of the row. -/
theorem RKP.site_row {c : Ctx} {q rest k : Key} {l j dd : Nat}
    (hk : k = q ++ [.label l, .position j] ++ rest) (hs : c.evidence.site k = some dd) :
    ∃ (d0 d' : Nat) (D : Definition) (m : MemberDecl), c.evidence.site q = some d0 ∧
      c.prog.definitions[d0]? = some D ∧ D.member l = some m ∧ m.expr.IsGiven ∧
      (m.ty = .list (.inst {d'}) ∨ m.ty = .list (.row d')) := by
  have hS := (Ctx.sitesRight c k dd).mp hs
  obtain ⟨d', hs'⟩ := RKP.site_row_prefix hS q l j rest hk
  obtain ⟨d0, D, m, hq, hD, hm, hg, ht⟩ := Site.inv_row hs'
  exact ⟨d0, d', D, m, (Ctx.sitesRight c q d0).mpr hq, hD, hm, hg, ht⟩

/-! ## Units that a supplied value names -/

/-- A unit that a value of the shape of a type names is at a site whose definition has it, of a rank
below the member; and the type is no list of rows or instances. -/
theorem RKP.shape_names {c : Ctx} {d l : Nat} {T : Ty} {rv : ReqVal} (h : Shape c d l T rv)
    {f : Key × Nat × Nat × Int} (hf : rv.Names f) :
    (∃ dd e, c.evidence.site f.1 = some dd ∧
      (c.prog.definitions[dd]?).bind (·.size f.2.1 f.2.2.1) = some e ∧
      c.evidence.unit dd f.2.1 f.2.2.1 < c.evidence.member d l) ∧
    ∀ dd, T ≠ .list (.inst {dd}) ∧ T ≠ .list (.row dd) := by
  induction h with
  | boolean => cases hf
  | number => cases hf
  | text => cases hf
  | amount hn hne hu hd =>
    cases hf with
    | amount hfm => exact ⟨hu f hfm, fun dd => ⟨by simp, by simp⟩⟩
  | ratio => cases hf
  | range ha hb iha ihb =>
    refine ⟨?_, fun dd => ⟨by simp, by simp⟩⟩
    cases hf with
    | rangeLo h' => exact (iha h').1
    | rangeHi h' => exact (ihb h').1
  | list he hi ih =>
    refine ⟨?_, fun dd => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · cases hf with
      | item hx h' => exact (ih _ hx h').1
    · cases h0
      exact he
    · cases h0
      exact he
  | rowsInst => cases hf
  | rowsRow => cases hf

/-- A supplied value of a list of rows or instances reads nothing. -/
theorem RKP.readsSup_rowlist_nil {c : Ctx} {M : Memo} {Φ : Frame} {i : Instance} {l : Nat}
    {Tm T : Ty} {rv : ReqVal} {rr : List Place} {o : Outcome}
    (h : ReadsSup c M Φ i l Tm T rv rr o) {dd : Nat}
    (hT : T = .list (.inst {dd}) ∨ T = .list (.row dd)) : rr = [] := by
  cases h with
  | wrong => rfl
  | bool => rfl
  | num => rfl
  | text => rfl
  | amount => rcases hT with h0 | h0 <;> cases h0
  | ratio => rfl
  | range => rcases hT with h0 | h0 <;> cases h0
  | list hs =>
    cases hs with
    | list he => rcases hT with h0 | h0 <;> cases h0 <;> exact he.elim
  | rowsInst => rfl
  | rowsRow => rfl

/-! ## Applications -/

/-- The instance that an application may be is the one it makes. -/
theorem RKP.app_val {Ψ : Frame} {f n : Nat} {args : List (Nat × Expr)} {j : Instance}
    (h : MayOut w ⟨Ψ, .apply f n args⟩ (.val (.inst j))) :
    j = .mk f (Ψ.instance.path ++ [.application n] ++ Ψ.positions.map .position)
      (args.map fun a => (a.1, Thunk.pending a.2 Ψ)) := by
  have hnr : ¬ (Value.inst j).Rigid := fun h0 => TS.rigid_not_inst h0 j rfl
  generalize ho : Outcome.val (.inst j) = o at h
  cases h with
  | step hA _ =>
    cases hA with
    | step hs _ _ _ =>
      cases hs
      simp only [Outcome.val.injEq, Value.inst.injEq] at ho
      exact ho
    | keys hx => rcases hx with ⟨h0, -⟩ | ⟨h0, -⟩ <;> cases h0
  | free _ _ hv => exact (hnr (hv _ ho.symm)).elim
  | split _ _ _ hv => exact (hnr (hv _ ho.symm)).elim
  | unknown _ hv => exact (hnr (hv _ ho.symm)).elim
  | pick hx => simp [Expr.picksFrom?] at hx
  | pickFree _ _ _ hv => exact (hnr (hv _ ho.symm)).elim
  | changing _ _ hv => exact (hnr (hv _ ho.symm)).elim

/-! ## The lists of a `given` that reads no fallback -/

/-- The lists that a `given` that no argument binds and that reads no fallback may have: their
elements are ready, and an instance among them is a row with no argument, of the definition of a
type of rows or instances of the member. -/
theorem RKP.given_list {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hb : Φ.instance.argument l = none)
    (hrq : (∃ n, w.ctx.req (Φ.keyOf l) = some (.rows n)) ∨ fb = none)
    {v : Value} (h : MayOut w ⟨Φ, .given l fb⟩ (.val v)) {ts : List Thunk}
    (hv : v.asList? = some ts) {t : Thunk} (ht : t ∈ ts) :
    ∃ x, t = .ready x ∧ ∀ j, x = .inst j → j.arguments = [] ∧
      ∃ dd, (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) ∧ j.definition = dd := by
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
          exact ⟨rfl, dd, hT, rfl⟩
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
        exact ⟨rfl, _, hT, rfl⟩
    | openReads => simp [Ctx.raise] at ho
    | keys hx => rcases hx with ⟨h0, -⟩ | ⟨h0, -⟩ <;> cases h0
  | free _ _ hv => exact (hrig (hv _ ho.symm)).elim
  | split _ _ _ hv => exact (hrig (hv _ ho.symm)).elim
  | opened _ _ _ _ hv => exact (hrig (hv _ ho.symm)).elim
  | unknown _ hv => exact (hrig (hv _ ho.symm)).elim
  | pick hx => simp [Expr.picksFrom?] at hx
  | pickFree _ _ _ hv => exact (hrig (hv _ ho.symm)).elim
  | changing _ _ hv => exact (hrig (hv _ ho.symm)).elim

/-- A `given` of a list of rows or instances that no argument binds and that reads no fallback reads
nothing in the world. -/
theorem RKP.given_noRead {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hb : Φ.instance.argument l = none)
    (hrq : (∃ n, w.ctx.req (Φ.keyOf l) = some (.rows n)) ∨ fb = none) {dd : Nat}
    (hty : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) {ρ : Place}
    (h : MayRead' w ⟨Φ, .given l fb⟩ ρ) : False := by
  cases h with
  | step hA _ hρ =>
    cases hA with
    | step hs _ _ _ =>
      cases hs with
      | givenBound hb' => rw [hb] at hb'; cases hb'
      | givenSupplied hb' hD' hm' hreq hRS =>
        rw [hD] at hD'
        cases hD'
        rw [hm] at hm'
        cases hm'
        rw [RKP.readsSup_rowlist_nil hRS hty] at hρ
        cases hρ
      | givenFallback hb' hreq hM =>
        rcases hrq with ⟨n, hn⟩ | h0
        · have : w.ctx.req (Φ.keyOf l) = none := hreq
          rw [hn] at this
          cases this
        · cases h0
      | givenPresent => cases hρ
    | supplied => cases hρ
    | openReads hb' hD' hm' hs hsh hf hu =>
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      have h2 := ((RKP.shape_names hsh hf).2 dd)
      rcases hty with h0 | h0
      · exact h2.1 h0
      · exact h2.2 h0
    | keys hx => rcases hx with ⟨h0, -⟩ | ⟨h0, -⟩ <;> cases h0
  | listOf hb' => simp [Expr.bodyOp?] at hb'
  | body hb' => simp [Expr.bodyOp?] at hb'
  | pick hx => simp [Expr.picksFrom?] at hx
  | keyElem hx => rcases hx with h0 | h0 <;> cases h0
  | keyPlace hx => rcases hx with h0 | h0 <;> cases h0
  | supplied hb' hD' hm' hr hsh hf hu hρ =>
    rw [hD] at hD'
    cases hD'
    rw [hm] at hm'
    cases hm'
    have h2 := ((RKP.shape_names hsh hf).2 dd)
    rcases hty with h0 | h0
    · exact h2.1 h0
    · exact h2.2 h0

/-- The elements of such a `given`: ready rows with no argument, of the definition of its type. -/
theorem RKP.given_elem {Φ : Frame} {l : Nat} {fb : Option Expr} {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[Φ.instance.definition]? = some D) (hm : D.member l = some m)
    (hb : Φ.instance.argument l = none)
    (hrq : (∃ n, w.ctx.req (Φ.keyOf l) = some (.rows n)) ∨ fb = none) {dd : Nat}
    (hty : m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd)) {t : Thunk}
    (h : ElemFrom w ⟨Φ, .given l fb⟩ t) :
    ∃ x, t = .ready x ∧ ∀ j, x = .inst j → j.arguments = [] ∧ j.definition = dd := by
  cases h with
  | list hmo hv ht =>
    obtain ⟨x, rfl, hx⟩ := RKP.given_list hD hm hb hrq hmo hv ht
    refine ⟨x, rfl, fun j hj => ?_⟩
    obtain ⟨ha, dd', hty', hd⟩ := hx j hj
    refine ⟨ha, ?_⟩
    rw [hd]
    rcases hty with h0 | h0 <;> rcases hty' with h1 | h1 <;> rw [h0] at h1 <;> simp at h1 <;> omega
  | pass hr _ _ => exact (RKP.given_noRead hD hm hb hrq hty hr).elim
  | picked hx => simp [Expr.picksFrom?] at hx
  | fallback _ hr _ _ =>
    rcases hrq with ⟨n, hn⟩ | h0
    · rw [hn] at hr
      cases hr
    · cases h0

end Rank

end QueryDepthW

end Lemma.Ir
