module
public import Specification.Link.Query

/-! `Answering` follows from the refinements of the functions of the Rust (theorem 0).

The Rust is proven to refine the laws (`NewRefines`, `PlanRefines`, `IntakeRefines`, `EvalRefines`,
`SweepRefines`, `TotalRefines`, `ExplainRefines`, `QueryRefines`, `MustRefines`), the Rust data exist for the representable data
(`EncodeExists`), the working precision of the Rust is faithful (`Faithful δRust`, proven in
`Proofs.Math`), an answer is determined by the context (`Determinism`, proven in
`Proofs.Determinism`), and every place of the answer of `sweep` is one of the answer of `total`
(`SweepInTotal`, proven in `Proofs.SweepInTotal`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

theorem okOpt_eq_some {α : Type} {r : Result α} {x : α} : okOpt r = some x ↔ r = .ok x := by
  unfold okOpt
  rw [← Result.match.isOk]
  cases h : r.match <;> simp

theorem forall₂_exists_left {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hr⟩ := ih hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- The data of a context that stand for the context, and the context that `Ctx::new` makes of
them and what `Prepared::new` makes of their program and annotations. -/
theorem ctx_ready (hn : NewRefines) (hE : EncodeExists) {c : Ctx} (hc : c.Representable) :
    ∃ (d : CtxData) (ctx : eval.context.Ctx), encodeCtx c = some d ∧ runCtx d = some ctx ∧
      CtxRep ctx d.heap c ∧ WfCtx ctx d.heap ∧ InitialHeap d.heap := by
  classical
  obtain ⟨d0, hd0, hi0⟩ := hE.2.1 c hc
  have hex : ∃ d, CtxDataRep d c ∧ InitialHeap d.heap := ⟨d0, hd0, hi0⟩
  have henc : encodeCtx c = some hex.choose := by
    unfold encodeCtx
    rw [dite_eq_left hex]
  obtain ⟨p, ctx, hp, hnew, hrep, hwf⟩ := hn hex.choose c hex.choose_spec.1 hc
  have hrun : runCtx hex.choose = some ctx := by
    unfold runCtx
    rw [okOpt_eq_some.mpr hp]
    exact okOpt_eq_some.mpr hnew
  exact ⟨hex.choose, ctx, henc, hrun, hrep, hwf, hex.choose_spec.2⟩

theorem decodeMemo_spec {c : Ctx} {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {m : eval.outcome.Memo} (h : ∃ es, MemoRep c nodes heap m es) :
    MemoRep c nodes heap m (decodeMemo c nodes heap m) := by
  classical
  unfold decodeMemo
  rw [dite_eq_left h]
  exact h.choose_spec

theorem decodeExplained_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {xs : alloc.vec.Vec eval.outcome.Explained}
    (h : ∃ es, List.Forall₂ (ExplainedRep nodes heap) xs.val es) :
    List.Forall₂ (ExplainedRep nodes heap) xs.val (decodeExplained nodes heap xs) := by
  classical
  unfold decodeExplained
  rw [dite_eq_left h]
  exact h.choose_spec

theorem rustAnswer_eq {run : eval.context.Ctx → eval.heap.Heap →
      Result (eval.outcome.Memo × eval.heap.Heap)} {c : Ctx} {d : CtxData}
    {ctx : eval.context.Ctx} {memo : eval.outcome.Memo} {heap' : eval.heap.Heap}
    (hd : encodeCtx c = some d) (hr : runCtx d = some ctx) (he : run ctx d.heap = .ok (memo, heap')) :
    rustAnswer run c = decodeMemo c ctx.program.exprs.nodes.val heap' memo := by
  unfold rustAnswer
  rw [hd]
  simp only
  rw [hr]
  simp only
  rw [okOpt_eq_some.mpr he]

theorem decodeReports_spec {rs : alloc.vec.Vec plan.reports.Report} {xs : List Report}
    (h : List.Forall₂ ReportRep rs.val xs) :
    List.Forall₂ ReportRep rs.val (decodeReports rs) := by
  classical
  unfold decodeReports
  rw [dite_eq_left ⟨xs, h⟩]
  exact (Exists.choose_spec (⟨xs, h⟩ : ∃ xs, List.Forall₂ ReportRep rs.val xs))

/-- Every place that has an entry in an answer for the swept places has one in an answer for every
place of the request. -/
def SweepInTotal : Prop :=
  ∀ (c : Ctx) (A : Annotations) (L : Limits) (es T : List Entry), Setup c A L →
    SweepLaw c (c.prog.bound A L.rows) es → TotalLaw c (c.prog.bound A L.rows) T →
    ∀ π, HasEntry es π → HasEntry T π

/-- The functions of the Rust meet `Answering`, when the Rust meets the laws of the functions. -/
theorem answering_of_refines (hn : NewRefines) (hp : PlanRefines) (hi : IntakeRefines)
    (he : EvalRefines) (hs : SweepRefines) (ht : TotalRefines) (hx : ExplainRefines)
    (hq : QueryRefines) (hm : MustRefines) (hE : EncodeExists) (hf : Faithful δRust) (hdet : ∀ c, Determinism c)
    (hst : SweepInTotal) : Answering rustFunctions := by
  classical
  -- eval and sweep
  have hEval : ∀ (c : Ctx) (L : Limits), c.δ = δRust → c.Representable → Setup c c.ann L →
      EvalLaw c (c.prog.bound c.ann L.rows) (rustAnswer eval.eval c) := by
    intro c L hδ hc hS
    obtain ⟨d, ctx, hd, hr, hrep, hwf, hinit⟩ := ctx_ready hn hE hc
    obtain ⟨memo, heap', hev, _, hex, hlaw⟩ := he ctx d.heap c L hrep hwf hinit hc hδ hS
    rw [rustAnswer_eq hd hr hev]
    exact hlaw _ (decodeMemo_spec hex)
  have hSweep : ∀ (c : Ctx) (L : Limits), c.δ = δRust → c.Representable → Setup c c.ann L →
      SweepLaw c (c.prog.bound c.ann L.rows) (rustAnswer eval.sweep c) := by
    intro c L hδ hc hS
    obtain ⟨d, ctx, hd, hr, hrep, hwf, hinit⟩ := ctx_ready hn hE hc
    obtain ⟨memo, heap', hev, _, hex, hlaw⟩ := hs ctx d.heap c L hrep hwf hinit hc hδ hS
    rw [rustAnswer_eq hd hr hev]
    exact hlaw _ (decodeMemo_spec hex)
  have hTotal : ∀ (c : Ctx) (L : Limits), c.δ = δRust → c.Representable → Setup c c.ann L →
      TotalLaw c (c.prog.bound c.ann L.rows) (rustAnswer eval.total c) := by
    intro c L hδ hc hS
    obtain ⟨d, ctx, hd, hr, hrep, hwf, hinit⟩ := ctx_ready hn hE hc
    obtain ⟨memo, heap', hev, _, hex, hlaw⟩ := ht ctx d.heap c L hrep hwf hinit hc hδ hS
    rw [rustAnswer_eq hd hr hev]
    exact hlaw _ (decodeMemo_spec hex)
  -- explain: on a place of the answer of total
  have hExplain : ∀ (c : Ctx) (L : Limits) (π : Place), c.δ = δRust → c.Representable →
      Setup c c.ann L → HasEntry (rustAnswer eval.total c) π →
      ExplainLaw c π (rustExplain c π) ∧ Entries.Agree (rustExplain c π) (rustAnswer eval.total c) ∧
        Entries.Agree (rustExplain c π) (rustAnswer eval.sweep c) ∧
        Entries.Agree (rustExplain c π) (rustAnswer eval.eval c) := by
    intro c L π hδ hc hS hTo
    have hT' := hTotal c L hδ hc hS
    have hSw' := hSweep c L hδ hc hS
    have hEv := hEval c L hδ hc hS
    obtain ⟨d, ctx, hd, hr, hrep, hwf, hinit⟩ := ctx_ready hn hE hc
    obtain ⟨memo, heap1, hev, hwfh, hex, hlaw⟩ := ht ctx d.heap c L hrep hwf hinit hc hδ hS
    have hans : rustAnswer eval.total c =
        decodeMemo c ctx.program.exprs.nodes.val heap1 memo := rustAnswer_eq hd hr hev
    have hmem := decodeMemo_spec hex
    rw [← hans] at hmem
    obtain ⟨e, he1, he2⟩ := id hTo
    obtain ⟨e', he'1, he'2⟩ := forall₂_exists_left hmem.1 he1
    have hpl : ∃ e ∈ memo.entries.val,
        PlaceRep ctx.program.exprs.nodes.val heap1 e.place π :=
      ⟨e', he'1, he2 ▸ he'2.1⟩
    obtain ⟨xs, heap2, hexp, _, hex2, hlaw2⟩ := hx ctx d.heap heap1 c L memo
      (rustAnswer eval.total c) hpl.choose.place π hrep hwf hinit hc hδ hS hev hwfh hmem
      hpl.choose_spec.2 hTo
    have hX : rustExplain c π = decodeExplained ctx.program.exprs.nodes.val heap2 xs := by
      unfold rustExplain
      rw [hd]
      simp only
      rw [hr]
      simp only
      rw [okOpt_eq_some.mpr hev]
      simp only
      rw [dite_eq_left hpl, okOpt_eq_some.mpr hexp]
    have hlawX := hlaw2 _ (decodeExplained_spec hex2)
    rw [hX]
    exact ⟨hlawX, fun e he e' he' h => hdet c _ _ hlawX.1 hT'.1 e he e' he' h,
      fun e he e' he' h => hdet c _ _ hlawX.1 hSw'.1 e he e' he' h,
      fun e he e' he' h => hdet c _ _ hlawX.1 hEv.1 e he e' he' h⟩
  -- query and must: on a place of the answer of total, with the limits that stand for the limits
  have hPlace : ∀ (c : Ctx) (L : Limits) (π : Place), c.δ = δRust → c.Representable →
      L.Representable → Setup c c.ann L → HasEntry (rustAnswer eval.total c) π →
      ∃ (d : CtxData) (ctx : eval.context.Ctx) (rl : plan.reports.Limits)
        (memo : eval.outcome.Memo) (heap1 : eval.heap.Heap)
        (hpl : ∃ e ∈ memo.entries.val, PlaceRep ctx.program.exprs.nodes.val heap1 e.place π),
        encodeCtx c = some d ∧ runCtx d = some ctx ∧ encodeLimits L = some rl ∧
        CtxRep ctx d.heap c ∧ WfCtx ctx d.heap ∧ InitialHeap d.heap ∧ LimitsRep rl L ∧
        eval.total ctx d.heap = .ok (memo, heap1) ∧ WfHeap ctx.program.exprs.nodes.val heap1 ∧
        MemoRep c ctx.program.exprs.nodes.val heap1 memo (rustAnswer eval.total c) ∧
        PlaceRep ctx.program.exprs.nodes.val heap1 hpl.choose.place π := by
    intro c L π hδ hc hL hS hTo
    obtain ⟨d, ctx, hd, hr, hrep, hwf, hinit⟩ := ctx_ready hn hE hc
    obtain ⟨rl0, hrl0⟩ := hE.2.2 L hL
    have hexl : ∃ rl, LimitsRep rl L := ⟨rl0, hrl0⟩
    have henc : encodeLimits L = some hexl.choose := by
      unfold encodeLimits
      rw [dite_eq_left hexl]
    obtain ⟨memo, heap1, hev, hwfh, hex, -⟩ := ht ctx d.heap c L hrep hwf hinit hc hδ hS
    have hans : rustAnswer eval.total c =
        decodeMemo c ctx.program.exprs.nodes.val heap1 memo := rustAnswer_eq hd hr hev
    have hmem := decodeMemo_spec hex
    rw [← hans] at hmem
    obtain ⟨e, he1, he2⟩ := id hTo
    obtain ⟨e', he'1, he'2⟩ := forall₂_exists_left hmem.1 he1
    have hpl : ∃ e ∈ memo.entries.val,
        PlaceRep ctx.program.exprs.nodes.val heap1 e.place π :=
      ⟨e', he'1, he2 ▸ he'2.1⟩
    exact ⟨d, ctx, hexl.choose, memo, heap1, hpl, hd, hr, henc, hrep, hwf, hinit,
      hexl.choose_spec, hev, hwfh, hmem, hpl.choose_spec.2⟩
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- plan
    intro P A L hP hA hL
    obtain ⟨d0, hd0, -⟩ := hE.1 P A L hP hA hL
    have hex : ∃ d, PlanRep d P A L := ⟨d0, hd0⟩
    obtain ⟨r, hr, hcase⟩ := hp hex.choose P A L hex.choose_spec hP hA hL
    have henc : encodePlan P A L = some hex.choose := by
      unfold encodePlan
      rw [dite_eq_left hex]
    have hplan : rustFunctions.plan P A L = rustPlan P A L := rfl
    rw [hplan]
    cases r with
    | Ok u =>
      cases u
      have h1 : rustPlan P A L = .ok () := by
        unfold rustPlan
        rw [henc]
        simp only
        rw [okOpt_eq_some.mpr hr]
      rw [h1]
      exact ⟨⟨fun _ => hcase.1, fun _ => rfl⟩, fun rs h => nomatch h⟩
    | Err rs =>
      obtain ⟨hnp, ⟨xs, hxs⟩, hrest⟩ := hcase
      have h1 : rustPlan P A L = .error (decodeReports rs) := by
        unfold rustPlan
        rw [henc]
        simp only
        rw [okOpt_eq_some.mpr hr]
      rw [h1]
      refine ⟨⟨fun h => (nomatch h), fun h => absurd h hnp⟩, ?_⟩
      intro rs' h
      cases h
      exact hrest _ (decodeReports_spec hxs)
  · -- intake
    intro c L hc hL hPl
    obtain ⟨d, ctx, hd, hr, hrep, hwf, hinit⟩ := ctx_ready hn hE hc
    obtain ⟨rl0, hrl0⟩ := hE.2.2 L hL
    have hex : ∃ rl, LimitsRep rl L := ⟨rl0, hrl0⟩
    have henc : encodeLimits L = some hex.choose := by
      unfold encodeLimits
      rw [dite_eq_left hex]
    obtain ⟨b, heap', hint, hiff⟩ := hi ctx d.heap c hex.choose L hrep hwf hc hex.choose_spec hL hPl
    have : rustFunctions.intake c L = rustIntake c L := rfl
    rw [this]
    unfold rustIntake
    rw [hd, henc]
    simp only
    rw [hr]
    simp only
    rw [okOpt_eq_some.mpr hint]
    exact hiff
  · -- eval
    intro c A L hδ hc hS
    obtain rfl := hS.ann
    exact hEval c L hδ hc hS
  · -- sweep
    intro c A L hδ hc hS
    obtain rfl := hS.ann
    exact hSweep c L hδ hc hS
  · -- sweep agrees with eval
    intro c A L hδ hc hS
    obtain rfl := hS.ann
    exact fun e he e' he' h => hdet c _ _ (hSweep c L hδ hc hS).1 (hEval c L hδ hc hS).1 e he e' he' h
  · -- explain, on a place of the answer of sweep
    intro c A L π hδ hc hS hSw
    obtain rfl := hS.ann
    have hTo : HasEntry (rustAnswer eval.total c) π :=
      hst c c.ann L _ _ hS (hSweep c L hδ hc hS) (hTotal c L hδ hc hS) π hSw
    have h := hExplain c L π hδ hc hS hTo
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  · -- total
    intro c A L hδ hc hS
    obtain rfl := hS.ann
    exact hTotal c L hδ hc hS
  · -- total agrees with sweep
    intro c A L hδ hc hS
    obtain rfl := hS.ann
    exact fun e he e' he' h =>
      hdet c _ _ (hTotal c L hδ hc hS).1 (hSweep c L hδ hc hS).1 e he e' he' h
  · -- explain, on a place of the answer of total
    intro c A L π hδ hc hS hTo
    obtain rfl := hS.ann
    exact hExplain c L π hδ hc hS hTo
  · -- query, on a place of the answer of total
    intro c A L π hδ hc hL hS hTo
    obtain rfl := hS.ann
    obtain ⟨d, ctx, rl, memo, heap1, hpl, hd, hr, henc, hrep, hwf, hinit, hrl, hev, hwfh, hmem,
      hpr⟩ := hPlace c L π hδ hc hL hS hTo
    obtain ⟨gn, gk, heap2, hqe, hN, hK⟩ := hq ctx d.heap heap1 c L rl memo
      (rustAnswer eval.total c) hpl.choose.place π hrep hwf hinit hc hδ hS hrl hL hev hwfh hmem hpr
      hTo
    have hQ : rustFunctions.query c c.ann L π = (decodeGraph gn, decodeGraph gk) := by
      change rustQuery c L π = _
      unfold rustQuery
      rw [hd, henc]
      simp only
      rw [hr]
      simp only
      rw [okOpt_eq_some.mpr hev]
      simp only
      rw [dite_eq_left hpl, okOpt_eq_some.mpr hqe]
    rw [hQ]
    exact ⟨hN, hK⟩
  · -- must, on a place of the answer of total
    intro c A L π hδ hc hL hS hTo
    obtain rfl := hS.ann
    obtain ⟨d, ctx, rl, memo, heap1, hpl, hd, hr, henc, hrep, hwf, hinit, hrl, hev, hwfh, hmem,
      hpr⟩ := hPlace c L π hδ hc hL hS hTo
    obtain ⟨mk, heap2, hme, hcase⟩ := hm ctx d.heap heap1 c L rl memo
      (rustAnswer eval.total c) hpl.choose.place π hrep hwf hinit hc hδ hS hrl hL hev hwfh hmem hpr
      hTo
    have hM : rustFunctions.must c c.ann L π = (match mk with
        | .All => .all
        | .Keys ks => .keys (decodeKeys heap2 ks)) := by
      change rustMust c L π = _
      unfold rustMust
      rw [hd, henc]
      simp only
      rw [hr]
      simp only
      rw [okOpt_eq_some.mpr hev]
      simp only
      rw [dite_eq_left hpl, okOpt_eq_some.mpr hme]
      cases mk <;> rfl
    rw [hM]
    cases mk with
    | All => exact hcase
    | Keys ks =>
      obtain ⟨hex, hall⟩ := hcase
      have hdec : List.Forall₂ (fun i k => PathRep heap2 i.val k) ks.val (decodeKeys heap2 ks) := by
        unfold decodeKeys
        rw [dite_eq_left hex]
        exact hex.choose_spec
      exact hall _ hdec

end Lemma.Link
