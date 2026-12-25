module

public import Proofs.QueryCutWorld
public import Proofs.QueryPossible
public import Proofs.QueryRank
public import Proofs.PlacedIn

/-! **The place of an entry is a good place of the rounds of `required`** (`entry_round`): it is good in the
world of the requests that a plan may accept, at paths of as many rows as the request of the answer
makes (`twin_deeper`), its frame is clean (`entries_clean`), and it is `Sorted` (`sortedP`): the
answer makes no instance at the row that stands for the rows that a request may yet give.

An answer is followed in the world `seen` of its request, with no late read that gives anything: there
every entry keeps what `Origin` keeps. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace CleanEntry

open QueryDepthW QueryDepthW.Rank QueryDepthW.Family StepPrefix
open Late (CleanF CleanI CleanT CleanV RowOk RowT TyAt)

variable {c : Ctx} {A : Annotations} {es : List Entry}

/-! ## No instance at a row that a request may yet give -/

section Sorted

open FrameOwn Possible

variable {w : World}

theorem goodI_not_starts (hw : ¬ w.Rows) {i : Instance} (h : GoodI w A i) : ¬ Starts i.path := by
  rintro ⟨rest, hp⟩
  exact hw (RKR.goodI_zero h (by rw [hp]; rfl))

mutual

theorem sortedF (hw : ¬ w.Rows) {Φ : Frame} : GoodF w A Φ → HoldF sorted Φ
  | .mk (bs := bs) hi hb => .mk trivial (sortedI hw hi)
      (fun b hb' =>
        let ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb'
        sortedB hw (hb k b.1.1 b.1.2 b.2 hk))
      fun _ _ _ hp => absurd hp (goodI_not_starts hw hi)
termination_by structural h => h

theorem sortedB (hw : ¬ w.Rows) {i : Instance} {bs : List ((Thunk × Nat) × Expr)} {ow : Option Nat}
    {k : Nat} {t : Thunk} {j : Nat} {op : Expr} : GoodB w A i bs ow k t j op → HoldT sorted t
  | .zero _ hg => .pending (sortedP hw hg)
  | .pos _ _ ht => sortedT hw ht
termination_by structural h => h

theorem sortedP (hw : ¬ w.Rows) {π : Place} : GoodP w A π → HoldF sorted π.frame
  | .mk _ hf => sortedF hw hf
termination_by structural h => h

theorem sortedI (hw : ¬ w.Rows) {i : Instance} : GoodI w A i → HoldI sorted i
  | .mk hr hz hs ha => .mk (fun hp => absurd hp (goodI_not_starts hw (.mk hr hz hs ha)))
      fun a h => sortedA hw (ha a h)
termination_by structural h => h

theorem sortedA (hw : ¬ w.Rows) {d : Nat} {p : Key} {x : Nat × Thunk} : GoodA w A d p x → HoldT sorted x.2
  | .mk hg _ => .pending (sortedP hw hg)
termination_by structural h => h

theorem sortedT (hw : ¬ w.Rows) {κ : Place} {t : Thunk} : GoodT w A κ t → HoldT sorted t
  | .ready h => .ready (sortedV hw h)
  | .pending h _ => .pending (sortedP hw h)
termination_by structural h => h

theorem sortedV (hw : ¬ w.Rows) {κ : Place} {v : Value} : GoodV w A κ v → HoldV sorted v
  | .bool => .bool _
  | .num => .num _
  | .amt => .amt _ _
  | .text => .text _
  | .range h1 h2 => .range (sortedV hw h1) (sortedV hw h2)
  | .list h => .list fun t ht => sortedT hw (h t ht)
  | .inst h => .inst (sortedI hw h)
  | .keyed hi hk => .keyed (fun r hr => sortedI hw (hi r hr)) fun r hr p hp => sortedV hw (hk r hr p hp)
termination_by structural h => h

end

end Sorted

/-! ## Good in the world of the requests that a plan may accept -/

theorem rowDepth_none (c : Ctx) : Ctx.rowDepth { c with req := fun _ => none } = 0 := by
  unfold Ctx.rowDepth
  simp

/-- The good places of the world of the requests that widen `c` are good places of that of the requests
that a plan may accept, at paths of as many rows as `c` makes. -/
theorem twin_deeper (c : Ctx) (Ch : Place → Prop) :
    RKA.Twin (RKA.w0 c) ((c.acceptingCh Ch).deeper c.rowDepth) where
  prog := rfl
  rows := by
    show Ctx.rowDepth { c with req := fun _ => none } + 1 + c.rowDepth = c.rowDepth + 1 + 0
    rw [rowDepth_none]
    omega
  gives := fun h => h.elim
  ev := rfl
  leaf := fun _ h => by
    rcases h with h | ⟨l, fb, D, m, dd, he, hb, hD, hm, hty, hr⟩
    · exact Or.inl h
    · refine Or.inr ⟨l, fb, D, m, dd, he, hb, hD, hm, hty, Or.inr ?_⟩
      rcases hr with ⟨n, hn⟩ | hr
      · cases hn
      · exact hr
  leaf2 := fun _ h hn => by
    rcases h with ⟨f, n, args, he⟩ | ⟨l, fb, D, m, dd, he, -, hD, hm, hty, -⟩
    · exact absurd (Or.inl ⟨f, n, args, he⟩) hn
    · rcases hty with hty | hty
      · exact ⟨l, fb, D, m, _, he, hD, hm, hty⟩
      · exact ⟨l, fb, D, m, _, he, hD, hm, hty⟩

/-! ## Clean frames -/

/-- The world of the request `c`, in which late reads give nothing and no place changes. -/
noncomputable def seen (c : Ctx) : Late.World where
  toWorld := RKA.w0 c
  cut := True
  out _ _ := False
  elem _ _ := False

theorem row_ne (p : Key) (l j : Nat) : p ++ [.label l, .position j] ≠ rowPath := by
  intro h
  have := congrArg List.length h
  simp [rowPath] at this

/-- A frame of a place that a rule reads is clean, for a value that the request supplies. -/
theorem sup_clean {M : Memo} {rs pre : List Place} (hpre : ∀ r ∈ pre, r ∈ rs)
    (hgr : ∀ r ∈ rs, Ir.GoodP (RKA.w0 c) A r)
    (hM : ∀ r ∈ rs, ∀ o, M r = some o → Late.Fact (seen c) A r o) {rv : ReqVal} {σ : Place}
    (h : SupVia c M pre rv σ) : CleanF c.prog A σ.frame := by
  have val : ∀ {r : Place} {v : Value}, r ∈ pre → CleanF c.prog A r.frame → M r = some (.val v) →
      CleanV c.prog A v := fun hr hc hm =>
    (hM _ (hpre _ hr) _ hm).clean trivial ⟨hgr _ (hpre _ hr), fun _ => hc⟩ _ rfl
  have inst : ∀ {p : Key} {i : Instance} {rsI : List Place}, InstanceAt c M p i rsI →
      (∀ r ∈ rsI, r ∈ pre) → CleanI c.prog A i := by
    intro p i rsI hi
    induction hi with
    | root => exact fun _ => .mk (by simp)
    | app _ _ hm _ _ ih =>
      intro hrs
      have hi := ih fun r hr => hrs r (List.mem_append_left _ hr)
      exact (val (hrs _ (by simp)) (hi.frameOf _) hm).inst
    | row _ _ _ hm ht hf _ _ ih =>
      intro hrs
      have hi := ih fun r hr => hrs r (by simp [hr])
      have hv := val (hrs _ (by simp)) (hi.frameOf (some _)) hm
      have hct := hv.elem rfl (List.mem_of_getElem? ht)
      cases hf with
      | ready => cases hct with | ready h => exact h.inst
      | pending hm' => cases hct with | pending h => exact (val (hrs _ (by simp)) h hm').inst
  cases h with
  | next hf hq hi hrs hn =>
    have hci := inst hi hrs
    cases hn with
    | app he => exact hci.frameOf _
    | list hD hm => exact hci.frameOf (some _)
    | row hD hm hp hm' ht hσ =>
      exact ((val hp (hci.frameOf (some _)) hm').elem rfl (List.mem_of_getElem? ht)).reads hσ
  | size hf hi hrs => exact (inst hi hrs).frameOf none

/-- **The rule of a good place with a clean frame reads places with a clean frame and gives a clean
value.** -/
theorem step_clean (hS : Setup c A) {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hg : Late.GoodP (seen c) A π) (he : ¬ π.IsElement) (hs : Step c M π rs o)
    (hgr : ∀ r ∈ rs, Ir.GoodP (RKA.w0 c) A r)
    (hM : ∀ r ∈ rs, ∀ o, M r = some o → Late.Fact (seen c) A r o) (hout : MayOut (RKA.w0 c) π o) :
    (∀ r ∈ rs, CleanF c.prog A r.frame) ∧
      ∀ v, o = .val v → RowOk c.prog A π v ∧ CleanV c.prog A v := by
  have H : TS.Hyp (seen c).toWorld A := TS.hyp_widening hS _
  have hcl : CleanF c.prog A π.frame := hg.2 trivial
  by_cases hsup : ∃ l fb rv, π.expr = .given l fb ∧ π.frame.instance.argument l = none ∧
      c.req (π.frame.keyOf l) = some rv
  · obtain ⟨l, fb, rv, hx, hb, hr⟩ := hsup
    obtain ⟨Φ, x⟩ := π
    simp only at hx hb hr
    subst hx
    refine ⟨fun r hr' => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr'
      cases step_readVia hs hk with
      | part hx _ =>
        exact hcl
      | size he => cases he
      | «name» he => cases he
      | binder he => cases he
      | arg he hb' => cases he; rw [hb] at hb'; cases hb'
      | member he => cases he
      | elem he => cases he
      | pick he => rcases he with h | h | ⟨_, h⟩ | h | h <;> cases h
      | keyPlace he => rcases he with h | h <;> cases h
      | unitSize he => cases he
      | supplied _ _ _ _ _ hv => exact sup_clean (fun r h => List.mem_of_mem_take h) hgr hM hv
    · rintro v rfl
      generalize ho : Outcome.val v = o at hs
      cases hs with
      | givenBound hb' => rw [hb] at hb'; cases hb'
      | givenFallback _ hr' => exact absurd (hr.symm.trans hr') (by simp)
      | givenPresent => simp [Ctx.raise] at ho
      | givenSupplied _ _ _ _ hRS =>
        have flat : ∀ {x : Value}, QuerySimGiven.Scalar x → ∀ i, x ≠ .inst i := by
          rintro x hx i rfl
          cases (show (Value.inst i).Rigid from hx) with
        | scalar h => exact h rfl
        rcases QuerySimGiven.ReadsSup.out_cases hRS ho.symm with hs0 | ⟨ts, rfl, hts⟩ | ⟨n, dd, -, -, rfl⟩
        · have hr : v.Rigid := hs0
          exact ⟨⟨fun _ _ i hi => absurd hi (flat hs0 i), fun _ _ ts hts => by
            rw [hr.asList_none] at hts; cases hts⟩, Late.cleanV_rigid hr⟩
        · refine ⟨⟨fun _ _ i hi => (by cases hi), fun _ _ ts' hts' t ht => ?_⟩,
            .mk (fun i hi => (by cases hi)) fun ts' hts' t ht => ?_⟩
          all_goals
            cases hts'
            obtain ⟨x, rfl, hx⟩ := hts t ht
          · exact fun i hi => absurd hi (flat hx i)
          · exact .ready (Late.cleanV_rigid hx)
        · refine ⟨⟨fun _ _ i hi => (by cases hi), fun _ _ ts' hts' t ht => ?_⟩,
            .mk (fun i hi => (by cases hi)) fun ts' hts' t ht => ?_⟩
          all_goals
            cases hts'
            simp only [QuerySimGiven.rowsOf, List.mem_map, List.mem_range] at ht
            obtain ⟨k, hk, rfl⟩ := ht
          · intro i hi
            cases hi
            exact row_ne _ _ _
          · refine .ready (.mk (fun i hi => ?_) fun ts hts => by cases hts)
            cases hi
            refine .mk fun a ha => ?_
            obtain ⟨_, y, _, _, _, eq⟩ := RecursiveRows.captured_origin ha
            rw [eq]
            exact .pending (hcl.inst.frameOf (some y))
  · have hreq : ∀ l fb, π.expr = .given l fb → π.frame.instance.argument l = none →
        (seen c).ctx.req (π.frame.keyOf l) = none := fun l fb hx hb => by
      by_contra hne
      obtain ⟨rv, hrv⟩ := Option.ne_none_iff_exists'.mp hne
      exact hsup ⟨l, fb, rv, hx, hb, hrv⟩
    have hnc : ∀ ρ, ¬ (seen c).Changes ρ := fun ρ h => h
    have hrs : ∀ r ∈ rs, Late.GoodP (seen c) A r := fun r hr' => by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr'
      exact (Late.cut_step_rank (w := seen c) H trivial hreq hg hs hk
        (fun r h => hM r (List.mem_of_mem_take h)) (fun _ _ _ => hnc _) fun _ _ _ => hnc _).1
    refine ⟨fun r h => (hrs r h).2 trivial, ?_⟩
    rintro v rfl
    have ho := Late.step_origin (w := (seen c).toWorld) H hreq hg.1 hs (TS.mayOut_ok H hout)
      fun r hr' o hm => TS.mayOut_ok H (hM r hr' o hm).out
    have ho' : Late.Origin c.prog A (fun r x => r ∈ rs ∧ M r = some (.val x)) π v := ho
    refine ⟨Late.Origin.row (w := (seen c).toWorld) H hcl he
      (fun r x h => (hM r h.1 _ h.2).row trivial (hrs r h.1) (fun _ => hnc _) _ rfl)
      (fun l b u _ h => TS.mayOut_ok H (hM _ h.1 _ h.2).out) ho', ?_⟩
    exact ho'.closed (Late.clean_keeps (w := seen c) H hg (fun r x h => hM r h.1 _ h.2)
      (fun _ _ _ => hnc _) trivial) fun r x h => (hM r h.1 _ h.2).clean trivial (hrs r h.1) _ rfl

/-- What an entry of an answer is, when its place is good with a clean frame. -/
theorem entry_facts (hS : Setup c A) (hT : TotalLaw c es) :
    ∀ (i : Nat) (e : Entry), es[i]? = some e → Late.Fact (seen c) A e.place e.outcome ∧
      (Late.GoodP (seen c) A e.place → ∀ r ∈ e.reads, CleanF c.prog A r.frame) := by
  have hA := hT.1
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e he
    have hmem := List.mem_of_getElem? he
    have hout := RKA.entries_mayOut hS hT i e he
    have hrk := RKA.entries_rk hS hT (stepHyp hS) i e he
    have key : Late.GoodP (seen c) A e.place → (∀ r ∈ e.reads, CleanF c.prog A r.frame) ∧
        ∀ v, e.outcome = .val v → RowOk c.prog A e.place v ∧ CleanV c.prog A v := fun hg =>
      step_clean hS hg (entry_not_element hS hA hT.placedIn hmem) (hA.2 i e he) (hrk.2 hg.1)
        (fun r _ o hm => by
          obtain ⟨k, a, hk, hka, hap, hao⟩ := Memo.ofEntries_take hm
          have := (ih k hk a hka).1
          rwa [hap, hao] at this) hout
    exact ⟨⟨hout, fun hg _ => hrk.1 hg.1, fun hg v hv => ⟨_, hrk.1 hg.1 v hv⟩,
      fun _ hg _ v hv => ((key hg).2 v hv).1, fun _ hg v hv => ((key hg).2 v hv).2⟩, fun hg => (key hg).1⟩

/-- **The frame of the place of every entry of an answer is clean.** -/
theorem entries_clean (hS : Setup c A) (hT : TotalLaw c es) : ∀ e ∈ es, CleanF c.prog A e.place.frame := by
  have hA := hT.1
  have good := RKA.answer_good_w0 hS hT (stepHyp hS)
  have memo : ∀ {π : Place} {v : Value}, CleanF c.prog A π.frame → Memo.ofEntries es π = some (.val v) →
      RowOk c.prog A π v ∧ CleanV c.prog A v := fun hc hm => by
    obtain ⟨k, a, hka, rfl, hao⟩ := RKA.entry_of_memo hm
    have hg : Late.GoodP (seen c) A a.place := ⟨good a (List.mem_of_getElem? hka), fun _ => hc⟩
    have F := (entry_facts hS hT k a hka).1
    exact ⟨F.row trivial hg (fun _ h => h) _ hao, F.clean trivial hg _ hao⟩
  have I : PlacedInd c es (fun π => CleanF c.prog A π.frame) (CleanV c.prog A) := by
    refine
      { root := ?_
        part := fun _ _ _ _ h _ => h
        element := ?_
        read := ?_
        list := ?_
        value := fun _ _ h hm => (memo h hm).2
        ready := ?_
        row := ?_
        inst := fun _ _ _ h _ _ => h.inst.frameOf _
        size := fun _ _ _ _ h _ _ _ => h.inst.frameOf none }
    · rintro π ⟨D, m, -, -, rfl⟩
      exact (CleanI.mk (by simp) : CleanI c.prog A c.rootInstance).frameOf _
    · intro Φ e l b v ts t j _ hP hb hl hv ht
      obtain ⟨h1, h2⟩ := memo (π := ⟨Φ, l⟩) hP hl
      have hm := List.mem_of_getElem? ht
      refine CleanF.extend hP (h2.elem hv hm) fun _ l' b' hb' dd hT => ?_
      rw [hb] at hb'
      cases hb'
      exact h1.2 dd hT ts hv t hm
    · intro i e hi hP r hr
      exact (entry_facts hS hT i e hi).2 ⟨good e (List.mem_of_getElem? hi), fun _ => hP⟩ r hr
    · rintro π ts t e Φ hP hv ht rfl
      exact ((memo hP hv).2.elem rfl ht).reads (by simp [Thunk.reads])
    · rintro ts t v hQ ht rfl
      cases hQ.elem rfl ht with
      | ready h => exact h
    · intro rows j ks hQ hr
      have := hQ.elem rfl (List.mem_map.mpr ⟨_, hr, rfl⟩)
      cases this with
      | ready h => exact h
  exact I.all hA hT.placedIn

/-- **The place of an entry of an answer is a good place of the rounds of `required`**, and its frame is
sorted. -/
theorem entry_round (hS : Setup c c.ann) (hT : TotalLaw c es) {O : Place → Outcome → Prop}
    {E : Place → Thunk → Prop} {e : Entry} (he : e ∈ es) :
    Late.GoodP (Late.round c c.rowDepth O E) c.ann e.place ∧ Possible.Sorted e.place.frame :=
  have hg := RKA.answer_good_w0 hS hT (stepHyp hS) e he
  ⟨⟨RKA.tP (twin_deeper c _) hg, fun _ => entries_clean hS hT e he⟩, sortedP (fun h => h) hg⟩

end CleanEntry

end Lemma.Ir
