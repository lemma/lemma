module
public import Proofs.QueryRankWorldAnswerT
public import Proofs.QueryOwner

/-! Part R of the finite world (`sim_plan.md` section F): the places of an answer are good places, in
the widening world and in the accepting world of every `Ch` (`RKA.answer_good_widening`,
`RKA.answer_good_accepting`).

The answer is a derivation of the widening world in which no list may change (`RKA.w0`): every entry
is a step of its rule (`RKA.entries_mayOut`, with D1 for the depth). The rule of a good place reads good
places and gives values below it (`hstep`, the rule of a place of part R), so by the order of the
entries every entry gives a value below its place (`RKA.entries_rk`), and the places of the answer,
reached from the root places (`PlacedIn`), are good (`RKA.answer_good_w0`). Good places of that
world are good places of the widening world of every `Ch` and of the accepting world
(`Proofs/QueryRankWorldAnswerT.lean`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Rank

/-- The widening world in which no list may change. -/
noncomputable abbrev RKA.w0 (c : Ctx) (A : Annotations) (L : Limits) : World :=
  Ctx.wideningCh c A L (fun _ => False)

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}

theorem RKA.twin_ch (Ch : Place → Prop) : RKA.Twin (RKA.w0 c A L) (Ctx.wideningCh c A L Ch) where
  prog := rfl
  rows := rfl
  leaf := fun _ h => h
  leaf2 := fun _ h hn => absurd h hn

theorem RKA.twin_acc (Ch : Place → Prop) : RKA.Twin (RKA.w0 c A L) (Ctx.acceptingCh c A L Ch) where
  prog := rfl
  rows := rfl
  leaf := fun _ h => by
    rcases h with h | ⟨l, fb, D, m, dd, he, hb, hD, hm, hty, hr⟩
    · exact Or.inl h
    · refine Or.inr ⟨l, fb, D, m, dd, he, hb, hD, hm, hty, Or.inr ?_⟩
      rcases hr with ⟨n, hn⟩ | hr
      · exact absurd hn (by simp [Ctx.acceptingCh])
      · exact hr
  leaf2 := fun _ h hn => by
    rcases h with ⟨f, n, args, he⟩ | ⟨l, fb, D, m, dd, he, -, hD, hm, hty, -⟩
    · exact absurd (Or.inl ⟨f, n, args, he⟩) hn
    · rcases hty with hty | hty
      · exact ⟨l, fb, D, m, _, he, hD, hm, hty⟩
      · exact ⟨l, fb, D, m, _, he, hD, hm, hty⟩

/-! ## The entries in the world -/

/-- Every entry of the answer is an outcome of its place in the widening world in which no list may
change. -/
theorem RKA.entries_mayOut (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → MayOut (RKA.w0 c A L) e.place e.outcome := by
  have hA := hT.1
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he
    have hmem := List.mem_of_getElem? he
    have hd : e.outcome.DepthLE (RKA.w0 c A L).depthLimit := by
      exact answer_depth hS hT e hmem
    have hs : AStep (RKA.w0 c A L) (Memo.ofEntries (es.take i)) e.place e.reads e.outcome :=
      .step (hA.2 i e he) (entry_not_element hS hA hT.placedIn hmem) (fun _ _ _ h => h) hd
    refine .step hs fun r _ o' hm => ?_
    obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hm
    have := ih k hk a hka
    rw [hap, hao] at this
    exact this

/-- The step of a good place of the widening world in which no list may change: what it reads is good,
and its value is below it. -/
def RKA.StepHyp (c : Ctx) (A : Annotations) (L : Limits) : Prop :=
  ∀ {M : Memo} {π : Place} {rs : List Place} {o : Outcome},
    Step (RKA.w0 c A L).ctx M π rs o → ¬ π.IsElement → RKStep (RKA.w0 c A L) A M π rs o

/-- Every entry gives a value below its place, and reads good places, when its place is good. -/
theorem RKA.entries_rk (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (hstep : RKA.StepHyp c A L) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → RKOut (RKA.w0 c A L) A e.place e.outcome ∧
      (GoodP (RKA.w0 c A L) A e.place → ∀ r ∈ e.reads, GoodP (RKA.w0 c A L) A r) := by
  have hA := hT.1
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he
    have hmemo : RKMemo (RKA.w0 c A L) A (Memo.ofEntries (es.take i)) e.reads := by
      intro r _ o' hm
      obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hm
      have h1 := RKA.entries_mayOut hS hT k a hka
      have h2 := (ih k hk a hka).1
      rw [hap, hao] at h1 h2
      exact ⟨h1, h2⟩
    have hst := hstep (hA.2 i e he)
      (entry_not_element hS hA hT.placedIn (List.mem_of_getElem? he))
    exact ⟨fun hg => (hst hg hmemo).2, fun hg r hr => ((hst hg hmemo).1 r hr).1⟩

theorem RKA.entry_of_memo {π : Place} {o : Outcome} (h : Memo.ofEntries es π = some o) :
    ∃ (k : Nat) (a : Entry), es[k]? = some a ∧ a.place = π ∧ a.outcome = o := by
  have h' : Memo.ofEntries (es.take es.length) π = some o := by
    rw [List.take_length]
    exact h
  obtain ⟨k, a, -, hka, hp, ho⟩ := Memo.ofEntries_take h'
  exact ⟨k, a, hka, hp, ho⟩

/-- A good place with a value in the answer: the value is below it and is an outcome of the place in
the world. -/
theorem RKA.memo_rk (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (hstep : RKA.StepHyp c A L) {π : Place} {v : Value} (hg : GoodP (RKA.w0 c A L) A π)
    (hv : Memo.ofEntries es π = some (.val v)) :
    GoodV (RKA.w0 c A L) A π v ∧ MayOut (RKA.w0 c A L) π (.val v) := by
  obtain ⟨k, a, hka, hap, hao⟩ := RKA.entry_of_memo hv
  have h1 := (RKA.entries_rk hS hT hstep k a hka).1
  have h2 := RKA.entries_mayOut hS hT k a hka
  rw [hap, hao] at h1 h2
  exact ⟨h1 hg v rfl, h2⟩

/-! ## Good places -/

theorem RKA.goodV_asList {w : World} {κ : Place} {v : Value} {ts : List Thunk}
    (h : GoodV w A κ v) (hv : v.asList? = some ts) : ∀ t ∈ ts, GoodT w A κ t := by
  cases h with
  | list h =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    exact h
  | keyed hi _ =>
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    exact .ready (.inst (hi r hr))
  | _ => simp [Value.asList?] at hv

/-- A good frame extended at a position other than `0` by an element below its list operand. -/
theorem RKA.goodF_extend_pos {w : World} {Φ : Frame} {e l b : Expr} {t : Thunk} {j : Nat}
    (hF : GoodF w A Φ) (hb : e.bodyOp? = some (l, b)) (hj : j ≠ 0) (hgt : GoodT w A ⟨Φ, l⟩ t) :
    GoodF w A (Φ.extend e t j) := by
  rcases Φ with ⟨i, bs, ow⟩
  cases hF with
  | mk hi hbs =>
    refine GoodF.mk hi ?_
    intro k t' j' op hk
    cases k with
    | zero =>
      simp only [Frame.bound, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
      exact GoodB.pos (i := i) (bs := ((t, j), e) :: bs) (ow := ow) (k := 0) hb hj hgt
    | succ k =>
      simp only [Frame.bound, List.getElem?_cons_succ] at hk
      exact GoodB.cons _ (hbs k t' j' op hk)

theorem RKA.member_goodP (hS : Setup c A L) {j : Instance} {D : Definition} {m : MemberDecl}
    (hj : GoodI (RKA.w0 c A L) A j) (hT : InstTyW c.prog A j)
    (hD : c.prog.definitions[j.definition]? = some D) (hm : m ∈ D.members) :
    GoodP (RKA.w0 c A L) A ⟨j.frame m.label, m.expr⟩ := by
  have hns : ∀ m' u, m.expr ≠ .sizeOf m' u := by
    intro m' u h
    have := (hS.planned.haccepted.htyped.2.2 _ D hD).2.1 m hm |>.2.2.2.1
    rw [h] at this
    exact this.not_sizeOf trivial
  have hocc : OccR c.prog A j.definition ⟨j.definition, []⟩ [] []
      (j.frame m.label).operators (j.frame m.label).owner m.expr (A.member j.definition m.label) := by
    simp only [Instance.frame, Frame.operators, Frame.bound, Frame.owner, List.map_nil]
    exact OccR.member hD hm
  have ht := tiedW_of (w := RKA.w0 c A L) (π := ⟨j.frame m.label, m.expr⟩) hns rfl hocc
    (TS.frameW_member hT m.label)
  refine GoodP.mk ⟨_, _, ht⟩ ?_
  rcases j with ⟨d, p, args⟩
  exact GoodF.mk hj (fun k t jj op hk => by simp at hk)

theorem RKA.size_goodP {j : Instance} {D : Definition} {t : Table} {r : UnitRow}
    (hj : GoodI (RKA.w0 c A L) A j) (hT : InstTyW c.prog A j)
    (hD : c.prog.definitions[j.definition]? = some D) (ht : t ∈ D.tables) (hr : r ∈ t.rows) :
    GoodP (RKA.w0 c A L) A ⟨j.sizeFrame, .sizeOf t.measure r.name⟩ := by
  have hocc : OccR c.prog A j.definition ⟨j.definition, []⟩ [] [] j.sizeFrame.operators
      j.sizeFrame.owner (.sizeOf t.measure r.name) (.node 0 0 0 0 []) := OccR.sizeOf hD ht hr
  refine GoodP.mk ⟨_, _, j.definition, _, _, _, _, rfl, hocc, TS.frameW_size hT, ⟨rfl, rfl⟩⟩ ?_
  rcases j with ⟨d, p, args⟩
  exact GoodF.mk hj (fun k t jj op hk => by simp at hk)

theorem RKA.sizeOf_of {e : Expr} (h : e.IsSizeOf) : ∃ m u, e = .sizeOf m u := by
  cases e <;> simp_all [Expr.IsSizeOf]

/-- A part of a good place, in its frame, is good. -/
theorem RKA.part_goodP (hS : Setup c A L) {Φ : Frame} {e p : Expr}
    (hg : GoodP (RKA.w0 c A L) A ⟨Φ, e⟩) (hp : p ∈ e.framedParts) :
    GoodP (RKA.w0 c A L) A ⟨Φ, p⟩ := by
  have H0 : TS.Hyp (RKA.w0 c A L) A L := TS.hyp_widening hS _
  have hR := hS.planned.haccepted.hranked
  unfold Expr.framedParts at hp
  rcases hb : e.bodyOp? with _ | ⟨l, b⟩
  · rw [hb] at hp
    obtain ⟨ht, hF⟩ := hg.inv
    refine GoodP.mk ?_ hF
    by_cases hse : e.IsSizeOf
    · obtain ⟨m, u, rfl⟩ := RKA.sizeOf_of hse
      simp [Expr.parts] at hp
    have hse' : ∀ m u, e ≠ .sizeOf m u := fun m u h => hse (by rw [h]; trivial)
    obtain ⟨r, l', h⟩ := ht
    obtain ⟨d, Γ, ns, ops, a, hd, hocc, hF', -, -⟩ := tiedW_inv hse' h
    by_cases hgv : e.IsGiven
    · obtain ⟨gl, fb, rfl⟩ : ∃ gl fb, e = Expr.given gl fb := by
        cases e <;> first | exact ⟨_, _, rfl⟩ | exact absurd hgv (by simp [Expr.IsGiven])
      cases fb with
      | none => simp [Expr.parts] at hp
      | some f =>
        have hpf : p = f := by simpa [Expr.parts] using hp
        subst hpf
        obtain ⟨hl, -⟩ := (hocc.ranked hR).given_inv
        obtain ⟨pa, hpa⟩ : ∃ pa, a.parts = [pa] := by
          match hq : a.parts, hl with
          | [x], _ => exact ⟨x, rfl⟩
        have hmem : (p, pa) ∈ (some p).toList.zip a.parts := by simp [hpa]
        exact ⟨_, _, tiedW_of (hocc.fallback_not_sizeOf hS rfl) hd (OccR.fallback hocc hmem) hF'⟩
    · obtain ⟨pa, hmem, -⟩ := (hocc.ranked hR).exists_part hp
      exact ⟨_, _, tiedW_of (hocc.part_not_sizeOf hS hp hb hgv) hd (OccR.part hocc hmem hb hgv) hF'⟩
  · rw [hb] at hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact (ranked_operand H0 hg (Or.inl (by simp [hb]))).1

/-- The body of a good list operator at an element of its list, at its position, is good. -/
theorem RKA.element_goodP (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (hstep : RKA.StepHyp c A L) {Φ : Frame} {e l b : Expr} {v : Value} {ts : List Thunk}
    {t : Thunk} {j : Nat} (hg : GoodP (RKA.w0 c A L) A ⟨Φ, e⟩) (hb : e.bodyOp? = some (l, b))
    (hl : Memo.ofEntries es ⟨Φ, l⟩ = some (.val v)) (hv : v.asList? = some ts)
    (ht : ts[j]? = some t) : GoodP (RKA.w0 c A L) A ⟨Φ.extend e t (j + 1), b⟩ := by
  have H0 : TS.Hyp (RKA.w0 c A L) A L := TS.hyp_widening hS _
  have hR := hS.planned.haccepted.hranked
  have hgl := (ranked_operand H0 hg (l := l) (Or.inl (by simp [hb]))).1
  obtain ⟨hgv, hmo⟩ := RKA.memo_rk hS hT hstep hgl hl
  have hgt := RKA.goodV_asList hgv hv t (List.mem_of_getElem? ht)
  obtain ⟨ht0, hF⟩ := hg.inv
  have hse := Expr.not_sizeOf_of_bodyOp hb
  obtain ⟨r, l', h⟩ := ht0
  obtain ⟨d, Γ, ns, ops, a, hd, hocc, hFt, -, -⟩ := tiedW_inv hse h
  have hr := hocc.ranked hR
  have hlen := hr.length_eq
  rw [Expr.parts_of_bodyOp hb] at hlen
  obtain ⟨al, ab, hp⟩ : ∃ al ab, a.parts = [al, ab] := by
    match hp : a.parts, hlen with
    | [x, y], _ => exact ⟨x, y, rfl⟩
  obtain ⟨-, -, E, T₀, hTl, hty, hrb⟩ := hr.body_inv hb hp
  have hP : PlaceTyW c.prog A ⟨Φ, e⟩ d Γ ns a := ⟨hocc.toOcc, hFt⟩
  have hPl : PlaceTyW c.prog A ⟨Φ, l⟩ d Γ ns al := ⟨(OccR.operand hocc hb hp).toOcc, hFt⟩
  have htT := (TS.operand_elems (TS.mayOut_ok H0 hmo) hv hPl hTl).2 t (List.mem_of_getElem? ht)
  have hF' : FrameTyW c.prog A (Φ.extend e t (j + 1)) (Γ.push (.elem E)) (0 :: ns) :=
    TS.frameW_extend_pos hFt htT (TS.elem_wf H0 hP hTl) (Nat.succ_ne_zero j)
  have hocc' : OccR c.prog A d (Γ.push (.elem E)) (0 :: ns) ((al.rank, al.layer) :: ops)
      (Φ.extend e t (j + 1)).operators (Φ.extend e t (j + 1)).owner b ab := by
    have h1 : (Φ.extend e t (j + 1)).operators = e :: Φ.operators := by
      simp [Frame.extend, Frame.operators, Frame.bound]
    have h2 : (Φ.extend e t (j + 1)).owner = Φ.owner := by
      simp [Frame.extend, Frame.owner]
    rw [h1, h2]
    exact OccR.body hocc hb hp hTl hty hrb
  exact GoodP.mk ⟨_, _, tiedW_of (hocc.operand_not_sizeOf hS hb).2 hd hocc' hF'⟩
    (RKA.goodF_extend_pos hF hb (Nat.succ_ne_zero j) hgt)

/-- The values of the places of the answer: below a place, and rigid or of a type. -/
def RKA.ValOK (c : Ctx) (A : Annotations) (L : Limits) (v : Value) : Prop :=
  (∃ κ, GoodV (RKA.w0 c A L) A κ v) ∧ (v.Rigid ∨ ∃ Φ T n, ValTyW c.prog A Φ v T n)

theorem RKA.inst_ok {j : Instance} (h : RKA.ValOK c A L (.inst j)) :
    GoodI (RKA.w0 c A L) A j ∧ InstTyW c.prog A j := by
  obtain ⟨⟨κ, hgv⟩, hty⟩ := h
  refine ⟨by cases hgv with | inst h => exact h, ?_⟩
  rcases hty with hrig | ⟨Φ, T, n, hty⟩
  · exact absurd rfl (TS.rigid_not_inst hrig j)
  · exact TS.valTyW_inst hty

/-- **The places of the answer are good** in the widening world in which no list may change. -/
theorem RKA.answer_good_w0 (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (hstep : RKA.StepHyp c A L) : ∀ e ∈ es, GoodP (RKA.w0 c A L) A e.place := by
  have hA := hT.1
  have I : PlacedInd c es (GoodP (RKA.w0 c A L) A) (RKA.ValOK c A L) := by
    refine
      { root := ?_
        part := ?_
        element := ?_
        read := ?_
        list := ?_
        value := ?_
        ready := ?_
        row := ?_
        inst := ?_
        size := ?_ }
    · intro π hr
      obtain ⟨D, m, hD, hm, rfl⟩ := hr
      have hI : GoodI (RKA.w0 c A L) A c.rootInstance :=
        GoodI.mk (by simp [Key.rows, Key.rowsRev]) (by simp)
      have hIT : InstTyW c.prog A c.rootInstance := InstTyW.mk (by simp) (by simp)
      exact RKA.member_goodP hS hI hIT hD hm
    · intro Φ e p _ hP hp
      exact RKA.part_goodP hS hP hp
    · intro Φ e l b v ts t j _ hP hb hl hv ht
      exact RKA.element_goodP hS hT hstep hP hb hl hv ht
    · intro i e hi hP r hr
      exact (RKA.entries_rk hS hT hstep i e hi).2 hP r hr
    · intro π ts t e Φ hP hv ht he
      have hgt := RKA.goodV_asList (RKA.memo_rk hS hT hstep hP hv).1 rfl t ht
      subst he
      cases hgt with
      | pending h _ => exact h
    · intro π v hP hv
      obtain ⟨hgv, hmo⟩ := RKA.memo_rk hS hT hstep hP hv
      refine ⟨⟨π, hgv⟩, ?_⟩
      by_cases hrig : v.Rigid
      · exact Or.inl hrig
      right
      by_cases hsz : π.expr.IsSizeOf
      · obtain ⟨m, u, hmu⟩ := RKA.sizeOf_of hsz
        rcases π with ⟨Φ, x⟩
        simp only at hmu
        subst hmu
        obtain ⟨q, hq⟩ := sizeOf_value hA hv
        exfalso
        apply hrig
        cases v with
        | num => exact .scalar (by simp [view])
        | amt _ mm => cases mm <;> exact .scalar (by simp [view])
        | _ => simp [numOf] at hq
      · have hse : ∀ m u, π.expr ≠ .sizeOf m u := fun m u h => hsz (by rw [h]; trivial)
        obtain ⟨r, l', h⟩ := hP.inv.1
        obtain ⟨d, Γ, ns, ops, a, -, hocc, hFt, -, -⟩ := tiedW_inv hse h
        obtain ⟨T0, hT0⟩ := occTyped c A L d Γ ns π.expr a hS hocc.toOcc hsz
        exact ⟨π.frame, T0, a.length, TS.mayOut_ok (TS.hyp_widening hS _) hmo v rfl hrig d Γ ns a
          ⟨hocc.toOcc, hFt⟩ T0 hT0⟩
    · intro ts t v hQ ht hr
      subst hr
      obtain ⟨⟨κ, hgv⟩, hty⟩ := hQ
      have hgt : GoodT (RKA.w0 c A L) A κ (.ready v) := by
        cases hgv with
        | list h => exact h _ ht
      refine ⟨⟨κ, by cases hgt with | ready h => exact h⟩, ?_⟩
      rcases hty with hrig | ⟨Φ, T, n, hty⟩
      · exact absurd (Value.Rigid.asList_none hrig) (by simp [Value.asList?])
      · cases hty with
        | scalar ho => exact (RKA.list_ty (P := c.prog) (A := A) (Φ := Φ) (n := 0) (.scalar ho)).elim
        | list _ h => exact Or.inr ⟨Φ, _, _, RKA.ready_inv (h _ ht)⟩
    · intro rows j ks hQ hr
      obtain ⟨⟨κ, hgv⟩, hty⟩ := hQ
      have hI : GoodI (RKA.w0 c A L) A j := by
        cases hgv with
        | keyed hi _ => exact hi _ hr
      have hIT : InstTyW c.prog A j := by
        rcases hty with hrig | ⟨Φ, T, n, hty⟩
        · exact absurd (Value.Rigid.asList_none hrig) (by simp [Value.asList?])
        · cases hty with
          | scalar ho => exact (RKA.keyed_ty (P := c.prog) (A := A) (Φ := Φ) (n := 0) (.scalar ho)).elim
          | keyed _ _ hi _ _ => exact hi _ hr
          | keyedList _ hi _ => exact hi _ hr
      exact ⟨⟨κ, .inst hI⟩, Or.inr ⟨κ.frame, .elem (.inst {j.definition}), 0,
        ValTyW.inst hIT (by simp)⟩⟩
    · intro j D m hQ hD hm
      obtain ⟨hI, hIT⟩ := RKA.inst_ok hQ
      exact RKA.member_goodP hS hI hIT hD hm
    · intro j D t r hQ hD ht hr
      obtain ⟨hI, hIT⟩ := RKA.inst_ok hQ
      exact RKA.size_goodP hI hIT hD ht hr
  exact I.all hA hT.placedIn

/-- **The places of the answer are good in the widening world**, for every `Ch`. -/
theorem RKA.answer_good_widening {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (Ch : Place → Prop) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (hstep : RKA.StepHyp c A L) : ∀ e ∈ es, GoodP (Ctx.wideningCh c A L Ch) A e.place :=
  fun e he => RKA.tP (RKA.twin_ch Ch) (RKA.answer_good_w0 hS hT hstep e he)

/-- **The places of the answer are good in the accepting world**, for every `Ch`. -/
theorem RKA.answer_good_accepting {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry}
    (hS : Setup c A L) (Ch : Place → Prop) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (hstep : RKA.StepHyp c A L) : ∀ e ∈ es, GoodP (Ctx.acceptingCh c A L Ch) A e.place :=
  fun e he => RKA.tP (RKA.twin_acc Ch) (RKA.answer_good_w0 hS hT hstep e he)

end Rank

end QueryDepthW

end Lemma.Ir
