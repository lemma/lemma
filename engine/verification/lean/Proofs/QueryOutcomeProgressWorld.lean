module

public import Proofs.QueryOutcomeProgressCond
public import Proofs.Query.RustSearchTotalRest
public import Proofs.QueryWorldTS
public import Proofs.ProgressKeyed
public import Proofs.RankReads
public import Proofs.RankSpec
public import Proofs.Determinism
public import Proofs.Machine.PrefixStep
public import Proofs.PlacedIn

/-! **`WorldProgressTyped` holds** (`worldProgressTyped`), so
`ReachedThrough` follows from the world depth alone (`reachedThrough_of_depth`).

The completion of a step prefix: the memo `compMemo` keeps the prefix and holds, at every other place
read after outcomes of the world, an outcome of the world that the completion can take, and its
extension (`extend`) fills the rest. Over the extension the rule of a good place has a step
(`world_step_total`: the totals of `RustSearchTotal*`, the size of a unit in its frame of sizes
(`occR_sizeOf`), and `unique`/`index`, `total_uniqIndex`, from the keys of typed instances,
`keys_total`); the step reads the place read at the end of the prefix (`Step.read_forced`: the
extension agrees with the memo on the prefix, `step_inMemo`); every place it reads is read after
outcomes of the world (by the position of the read), so its outcome is one the completion can take;
and its outcome is one the completion can take at the place: typed (`step_ok` when not rigid,
`rigidStepTS` when rigid), a positive number at a size (`step_sizeOf_val`), and at a place of the
walk what the rule gives from every memo (`walkPlace_free`, `Step.det`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace OutcomeReach

open Demand QueryDepthW QueryDepthW.TS

variable {w : World} {A : Annotations} {L : Limits}

/-! ## A memo typed everywhere -/

theorem memoTyW_outOKP {M : Memo} (hM : MemoTyW w.ctx.prog A M) {R : Value → Prop} :
    ∀ r o, M r = some o → OutOKP R w A r o := by
  intro r o ho v hv _ d Γ ns a hP T hT
  subst hv
  exact hM r v ho d Γ ns a hP T hT

/-- A value of an element type of instances is an instance. -/
theorem valTyW_inst_of {P : Program} {Φ : Frame} {v : Value} {Es : Elem} {n : Nat}
    {s : Finset Nat} (h : ValTyW P A Φ v (.elem Es) n) (hs : Es.instDefs = some s) :
    ∃ j, v = .inst j := by
  cases h with
  | scalar h =>
    cases Es <;> simp [Elem.instDefs] at hs <;> cases v <;> simp [Value.OfElem] at h
  | inst => exact ⟨_, rfl⟩
  | row => exact ⟨_, rfl⟩

/-! ## `unique` and `index` over a total typed memo -/

/-- **The keys of the elements of a list of instances have reads**, over a total typed memo. -/
theorem keys_total (H : Hyp w A L) {M : Memo} (htot : Total M) (hM : MemoTyW w.ctx.prog A M)
    {Φ : Frame} {Es : Elem} {s : Finset Nat} {ps : List KeyPart} (hs : Es.instDefs = some s)
    (hk : KeyParts w.ctx.prog s ps) :
    ∀ ts : List Thunk, (∀ t ∈ ts, ThunkTyW w.ctx.prog A Φ t (.elem Es) 0) →
      ∃ rs os, Keys w.ctx M ts rs os
  | [], _ => ⟨[], [], Keys.nil⟩
  | t :: rest, hts => by
    obtain ⟨rr, os, hK⟩ :=
      keys_total H htot hM hs hk rest (fun t' h' => hts t' (List.mem_cons_of_mem _ h'))
    obtain ⟨rt, o, hF⟩ : ∃ rt o, Forces M t rt o := by
      cases t with
      | ready v => exact ⟨[], _, Forces.ready⟩
      | pending e Ψ =>
        obtain ⟨o, ho⟩ := htot ⟨Ψ, e⟩
        exact ⟨_, o, Forces.pending ho⟩
    cases o with
    | violation S hS => exact ⟨_, _, Keys.none hF (fun v h => by cases h) hK⟩
    | val v =>
      have hrt : ∀ r ∈ rt, ∀ o', M r = some o' → OutOKP (fun _ => True) w A r o' :=
        fun r _ => memoTyW_outOKP hM r
      have hv := (forces_ok hF hrt (hts t (by simp))).2 v rfl trivial
      obtain ⟨j, rfl⟩ := valTyW_inst_of hv hs
      obtain ⟨-, hjd⟩ := inst_fact hv
      obtain ⟨D, hD, -, hkpD⟩ := hk.2 _ (hjd s hs)
      unfold Definition.keyParts at hkpD
      obtain ⟨places, hpl⟩ := ProgressKeyed.mapM_member_places (j := j) _ hkpD
      have hplc : keyPlaces w.ctx.prog j = some places := by simp [keyPlaces, hD, hpl]
      obtain ⟨oks, hG⟩ := gets_exists fun p _ => htot p
      exact ⟨_, _, Keys.cons hF hplc hG hK⟩

/-- **`unique` and `index` have a step over a total typed memo** at a well-typed place. -/
theorem total_uniqIndex (H : Hyp w A L) {M : Memo} (htot : Total M)
    (hM : MemoTyW w.ctx.prog A M) {Φ : Frame} {e l : Expr} (he : e = .unique l ∨ e = .index l)
    {d : Nat} {Γ : Scope} {ns : List Nat} {a : Ann}
    (hP : PlaceTyW w.ctx.prog A ⟨Φ, e⟩ d Γ ns a) : ∃ rs o, Step w.ctx M ⟨Φ, e⟩ rs o := by
  have hpe : e.parts = [l] := by rcases he with rfl | rfl <;> rfl
  have hb0 : e.bodyOp? = none := by rcases he with rfl | rfl <;> rfl
  have hg : ¬ e.IsGiven := by rcases he with rfl | rfl <;> simp [Expr.IsGiven]
  obtain ⟨al, -, hal⟩ := occ_one H hP.1 hpe hb0 hg
  obtain ⟨T, hT⟩ := infra.occTyped w.ctx A L d Γ ns _ a H.setup hP.1
    (by rcases he with rfl | rfl <;> simp [Expr.IsSizeOf])
  obtain ⟨T0, -, hP0⟩ := Typed.principal hT
  obtain ⟨Es, s, ps, hlT, hs, hk⟩ : ∃ Es s ps, Typed w.ctx.prog Γ l (.list Es) ∧
      Es.instDefs = some s ∧ KeyParts w.ctx.prog s ps := by
    rcases he with rfl | rfl
    · cases hP0 with
      | unique hl hs hk => exact ⟨_, _, _, hl, hs, hk⟩
    · cases hP0 with
      | index hl hs hk _ => exact ⟨_, _, _, hl, hs, hk⟩
  obtain ⟨o, ho⟩ := htot ⟨Φ, l⟩
  cases o with
  | violation S hS =>
    rcases he with rfl | rfl
    · exact ⟨_, _, Step.uniqueNone ho (fun v h => by cases h)⟩
    · exact ⟨_, _, Step.indexNone ho (fun v h => by cases h)⟩
  | val v =>
    have hv := hM _ v ho d Γ ns al ⟨hal, hP.2⟩ _ hlT
    obtain ⟨ts, hts⟩ : ∃ ts, v.asList? = some ts := VSh.of_valTyW hv
    have hel := (valTyW_elems hv hts).2
    obtain ⟨rs, os, hK⟩ := keys_total H htot hM hs hk ts (fun t ht => hel t ht)
    have hex : ∀ idx, ∃ o, strict os (keyedOut w.ctx Φ idx) = some o := fun idx => by
      apply strict_exists
      intro vs hm
      obtain ⟨rows, hflat, -, hall⟩ :=
        (keys_ok H hK (fun r _ o' h' => memoTyW_outOKP hM r o' h') Φ).1 vs hm
      have hpr : w.ctx.prog.parseRows vs.length vs = some rows := by
        subst hflat
        exact FKeyed.parseRows_flat w.ctx.prog rows _ (FKeyed.length_flat rows)
          (fun r hr => (hall r hr).1)
      exact ProgressKeyed.keyedOut_isSome hpr
    rcases he with rfl | rfl
    · obtain ⟨o, h⟩ := hex false
      exact ⟨_, _, Step.unique ho hts hK h⟩
    · obtain ⟨o, h⟩ := hex true
      exact ⟨_, _, Step.index ho hts hK h⟩

/-! ## The size of a unit -/

/-- A tied occurrence of the size of a unit is the size of a unit of its definition, owned by no
member, in a scope with no binder. -/
theorem occR_sizeOf {c : Ctx} (hS : Setup c A L) {d : Nat} {Γ : Scope} {ns : List Nat}
    {ops : List (Nat × Nat)} {oe : List Expr} {ow : Option Nat} {m u : Nat} {a : Ann}
    (h : OccR c.prog A d Γ ns ops oe ow (.sizeOf m u) a) :
    ow = none ∧ Γ = ⟨d, []⟩ ∧ ∃ (D : Definition) (t : Table) (r : UnitRow),
      c.prog.definitions[d]? = some D ∧ t ∈ D.tables ∧ r ∈ t.rows ∧ t.measure = m ∧
        r.name = u := by
  generalize hx : Expr.sizeOf m u = x at h
  cases h with
  | member hD hm =>
    have ht := ((hS.planned.haccepted.htyped.2.2 _ _ hD).2.1 _ hm).2.2.2.1
    rw [← hx] at ht
    exact absurd trivial ht.not_sizeOf
  | size hD ht hr =>
    have hT := ((hS.planned.haccepted.htyped.2.2 _ _ hD).2.2 _ ht _ hr).1
    rw [← hx] at hT
    exact absurd trivial hT.not_sizeOf
  | sizeOf hD ht hr =>
    simp only [Expr.sizeOf.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨rfl, rfl, _, _, _, hD, ht, hr, rfl, rfl⟩
  | part ho hp hn hg => exact absurd hx.symm (ho.part_not_sizeOf hS.structural (List.of_mem_zip hp).1 hn hg m u)
  | operand ho hb => exact absurd hx.symm ((ho.operand_not_sizeOf hS.structural hb).1 m u)
  | body ho hb => exact absurd hx.symm ((ho.operand_not_sizeOf hS.structural hb).2 m u)
  | fallback ho hp =>
    have hf := (List.of_mem_zip hp).1
    exact absurd hx.symm (ho.fallback_not_sizeOf hS.structural (by
      revert hf
      cases ‹Option Expr› <;> simp [eq_comm]) m u)

/-! ## The step over a total typed memo -/

/-- **The rule of a tied, well-typed place that is no unknown element has a step over a total memo
typed in the world**, with the numbers of literals, positive sizes and the walk. -/
theorem world_step_total (H : Hyp w A L) {M : Memo} (htot : Total M)
    (hM : MemoTyW w.ctx.prog A M) (hlit : LitMemo M) (hsize : SizeMemo M) (hW : WalkRules w.ctx M)
    {π : Place} {d : Nat} {Γ : Scope} {ns : List Nat} {ops : List (Nat × Nat)} {a : Ann}
    (hd : d = π.frame.instance.definition)
    (hocc : OccR w.ctx.prog A d Γ ns ops π.frame.operators π.frame.owner π.expr a)
    (hF : FrameTyW w.ctx.prog A π.frame Γ ns) : ∃ rs o, Step w.ctx M π rs o := by
  have hP : PlaceTyW w.ctx.prog A π d Γ ns a := ⟨hocc.toOcc, hF⟩
  have G : ∀ {Φ e}, π = ⟨Φ, e⟩ → (∀ op es, e ≠ .prim op es) → (∀ fs, e ≠ .unit fs) →
      ¬ e.IsSizeOf → StepReads w.ctx M (fun _ => True) Φ e Γ := by
    intro Φ e hπ hp hu hs
    subst hπ
    exact worldReads H htot hM (fun op es he => absurd he (hp op es))
      (fun fs he => absurd he (hu fs)) hP hs
  obtain ⟨Φ, e⟩ := π
  cases e with
  | boolean => exact total_leaf htot trivial
  | number => exact total_leaf htot trivial
  | text => exact total_leaf htot trivial
  | self => exact total_leaf htot trivial
  | list => exact total_leaf htot trivial
  | violate => exact total_leaf htot trivial
  | «name» => exact total_read H htot hM hP trivial
  | binder => exact total_read H htot hM hP trivial
  | project => exact total_read H htot hM hP trivial
  | apply => exact total_apply trivial
  | given => exact total_given H htot hsize hW hP
  | unit => exact total_unit H htot hM hsize hP trivial
  | prim => exact total_prim H htot hM hlit hP trivial
  | range => exact total_prim H htot hM hlit hP trivial
  | lower => exact total_prim H htot hM hlit hP trivial
  | upper => exact total_prim H htot hM hlit hP trivial
  | member => exact total_prim H htot hM hlit hP trivial
  | «and» =>
    obtain ⟨rs, o, h, -⟩ := stepG_logic (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | «or» =>
    obtain ⟨rs, o, h, -⟩ := stepG_logic (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | choose =>
    obtain ⟨rs, o, h, -⟩ := stepG_logic (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | append =>
    obtain ⟨rs, o, h, -⟩ := stepG_logic (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | map =>
    obtain ⟨rs, o, h, -⟩ := stepG_iter (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | filter =>
    obtain ⟨rs, o, h, -⟩ := stepG_iter (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | sort =>
    obtain ⟨rs, o, h, -⟩ := stepG_iter (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | find =>
    obtain ⟨rs, o, h, -⟩ := stepG_seek (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | any =>
    obtain ⟨rs, o, h, -⟩ := stepG_seek (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | all =>
    obtain ⟨rs, o, h, -⟩ := stepG_seek (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | first =>
    obtain ⟨rs, o, h, -⟩ := stepG_seek (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | last =>
    obtain ⟨rs, o, h, -⟩ := stepG_seek (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | top =>
    obtain ⟨rs, o, h, -⟩ := stepG_seek (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | sum =>
    obtain ⟨rs, o, h, -⟩ := stepG_fold (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | product =>
    obtain ⟨rs, o, h, -⟩ := stepG_fold (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf])) trivial
    exact ⟨rs, o, h⟩
  | lookup =>
    obtain ⟨rs, o, h, -⟩ :=
      ProgressKeyed.stepG_lookup (G rfl (by simp) (by simp) (by simp [Expr.IsSizeOf]))
    exact ⟨rs, o, h⟩
  | unique => exact total_uniqIndex H htot hM (Or.inl rfl) hP
  | index => exact total_uniqIndex H htot hM (Or.inr rfl) hP
  | sizeOf m u =>
    obtain ⟨hown, hΓ, D, t, r, hD, ht, hr, rfl, rfl⟩ := occR_sizeOf H.setup hocc
    subst hΓ
    obtain ⟨i, bs, ow⟩ := Φ
    simp only [Frame.instance] at hd
    subst hd
    cases hF with
    | mk hw hi hd' hl hn hb hz =>
    simp only [Frame.bound, List.length_nil] at hl
    have hl0 : bs = [] := List.eq_nil_of_length_eq_zero hl
    simp only [Frame.owner] at hown
    subst hl0 hown
    have hj : InstTyW w.ctx.prog A i := hi
    have hsz := Definition.size_of_mem (H.setup.planned.haccepted.htyped.2.2 _ D hD).1 ht hr
    have hT := ((H.setup.planned.haccepted.htyped.2.2 _ D hD).2.2 t ht r hr).1
    exact total_sizeOf (j := i) htot ⟨D, r.size, hD, hsz⟩ fun D' e' hD' he' v hv => by
      rw [hD] at hD'
      cases hD'
      rw [hsz] at he'
      cases he'
      exact magnitude_of_sizeTyW (hM _ v hv _ _ _ _ ⟨Occ.size hD ht hr, frameW_size hj⟩ _ hT)

/-! ## The memo of the completion -/

/-- The memo of the completion of a step prefix `pre` over `M`: `M` on `pre`, and an outcome of the
world that the completion can take at every other place read after outcomes of the world that has
one. -/
noncomputable def compMemo (w : World) (A : Annotations) (π : Place) (pre : List Place) (M : Memo) :
    Memo := fun r =>
  if r ∈ pre then M r
  else if h : ReadsAfter w π r ∧ ∃ o, TypedOut w A r o then some (Classical.choose h.2) else none

theorem compMemo_typed {π : Place} {pre : List Place} {M : Memo}
    (hpre : ∀ r ∈ pre, ∀ o, M r = some o → TypedOut w A r o) :
    ∀ r o, compMemo w A π pre M r = some o → TypedOut w A r o := by
  intro r o h
  unfold compMemo at h
  split_ifs at h with h1 h2
  · exact hpre r h1 o h
  · cases h
    exact Classical.choose_spec h2.2

/-- **Every typed progress of the world holds** (`WorldProgressTyped`). -/
theorem worldProgressTyped : WorldProgressTyped w A := by
  intro π hπ he hc hout
  obtain ⟨L, H⟩ := reached_hyp hπ
  have hg := reached_good hπ
  obtain ⟨⟨r0, l0, d, Γ, ns, ops, a, hd, hocc, hF, -⟩, -⟩ := hg
  have hP : PlaceTyW w.ctx.prog A π d Γ ns a := ⟨hocc.toOcc, hF⟩
  -- the completion over the extension of `compMemo`
  have comp : ∀ (pre : List Place) (M : Memo), (∀ r ∈ pre, ∃ o, M r = some o) →
      (∀ r ∈ pre, ∀ o, M r = some o → TypedOut w A r o) →
      ∃ rs' o', Step w.ctx (extend w.ctx (compMemo w A π pre M)) π rs' o' ∧
        (∀ r ∈ rs', ∀ o'', extend w.ctx (compMemo w A π pre M) r = some o'' →
          TypedOut w A r o'') ∧ OutOk w A π o' := by
    intro pre M hdef hpre
    have hN := compMemo_typed (π := π) hpre
    have htot := extend_total w.ctx (compMemo w A π pre M)
    have hM : MemoTyW w.ctx.prog A (extend w.ctx (compMemo w A π pre M)) :=
      memoTyW_of_outAll fun ρ v hv => extend_typed (Q := fun _ => True) H
        (fun ρ v hv _ => (hN ρ _ hv).2.1 v rfl) ρ v hv trivial
    have hlit : LitMemo (extend w.ctx (compMemo w A π pre M)) := by
      intro Φ q o ho
      rcases extend_cases w.ctx _ ho with h' | ⟨-, rfl⟩
      · exact mayOut_number (hN _ _ h').1 rfl
      · exact fill_lit w.ctx Φ q
    have hsize : SizeMemo (extend w.ctx (compMemo w A π pre M)) := by
      intro Φ m u v hv
      rcases extend_cases w.ctx _ hv with h' | ⟨-, h'⟩
      · exact (hN _ _ h').2.2.1 m u v rfl rfl
      · rw [fill_size] at h'
        simp [Ctx.raise] at h'
    have hW := walkRules_extend w.ctx (N := compMemo w A π pre M)
      (fun ρ o h hw => (hN ρ o h).2.2.2 hw)
    obtain ⟨rs', o', hs'⟩ := world_step_total H htot hM hlit hsize hW hd hocc hF
    -- every read of the step has an outcome in `compMemo`
    have hin : ∀ (i : Nat) (r : Place), rs'[i]? = some r → ∃ o, compMemo w A π pre M r = some o := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro r hr
        by_cases hrp : r ∈ pre
        · obtain ⟨o, ho⟩ := hdef r hrp
          exact ⟨o, by simp [compMemo, hrp, ho]⟩
        · have hra : ReadsAfter w π r := ⟨he, hc, _, rs', o', i, hs', hr, fun j hj r' o'' hrj hM' => by
            obtain ⟨o0, h0⟩ := ih j hj r' hrj
            rw [extend_of w.ctx h0] at hM'
            cases hM'
            exact (hN _ _ h0).1⟩
          have hex : ReadsAfter w π r ∧ ∃ o, TypedOut w A r o := ⟨hra, hout r hra⟩
          exact ⟨Classical.choose hex.2, by simp [compMemo, hrp, hex]⟩
    have hty : ∀ r ∈ rs', ∀ o'', extend w.ctx (compMemo w A π pre M) r = some o'' →
        TypedOut w A r o'' := by
      intro r hr o'' hM'
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
      obtain ⟨o0, h0⟩ := hin i r hi
      rw [extend_of w.ctx h0] at hM'
      cases hM'
      exact hN _ _ h0
    refine ⟨rs', o', hs', hty, ?_, ?_, ?_⟩
    · intro v hv
      subst hv
      by_cases hr : v.Rigid
      · exact rigidStepTS H _ π rs' v hs' he hr hM hlit
      · have hok := (step_ok H hs' he (fun r hr' o hM' => fun v hv _ => (hty r hr' o hM').2.1 v hv)).2
        intro d' Γ' ns' a' hP' T hT
        exact hok v rfl hr d' Γ' ns' a' hP' T hT
    · intro m u v he' hv
      obtain ⟨Φ, e⟩ := π
      simp only at he'
      subst he'
      subst hv
      exact typed_size_factor H (reached_good hπ) hs' (fun r hr get => (hty r hr _ get).2.1 v rfl)
    · intro hw M0
      obtain ⟨o0, hf⟩ := walkPlace_free hw
      have e0 := (Step.det (fun _ _ _ a b => Option.some.inj (a.symm.trans b)) hs' (hf.2.2 _)).2
      rw [e0]
      exact hf.2.2 M0
  refine ⟨?_, ?_⟩
  · obtain ⟨rs', o', h, -⟩ := comp [] (fun _ => none) (by simp) (by simp)
    exact ⟨_, _, _, h⟩
  · intro M rs o k hs hpre
    have hdef : ∀ r ∈ rs.take k, ∃ o, M r = some o := fun r hr =>
      step_inMemo hs r (List.mem_of_mem_take hr)
    have hpre' : ∀ r ∈ rs.take k, ∀ o', M r = some o' → TypedOut w A r o' := by
      intro r hr o' hM
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
      rw [List.getElem?_take] at hj
      split_ifs at hj with hjk
      exact hpre j hjk r o' hj hM
    obtain ⟨rs', o', h', hty, hok⟩ := comp (rs.take k) M hdef hpre'
    refine ⟨_, rs', o', h', hty, fun σ hσ => ?_, hok⟩
    obtain ⟨hlt, hσ'⟩ := List.getElem?_eq_some_iff.mp hσ
    have hsplit : rs = rs.take k ++ σ :: rs.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k rs]
      rw [List.drop_eq_getElem_cons hlt, hσ']
    rw [hsplit] at hs
    refine Step.read_forced hs h' (fun r hr => ?_)
    obtain ⟨o0, h0⟩ := hdef r hr
    rw [h0]
    have hc0 : compMemo w A π (rs.take k) M r = some o0 := by simp [compMemo, hr, h0]
    exact (extend_of w.ctx hc0).symm

/-- **`ReachedThrough` from the world depth** (`WorldProgressTyped`: `worldProgressTyped`;
`CondTyped`: `condTyped`). -/
theorem reachedThrough_of_depth (hD : WorldDepth w A) : ReachedThrough w A :=
  reachedThrough_of_progress worldProgressTyped hD

end OutcomeReach

end Lemma.Ir
