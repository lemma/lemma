module
public import Specification.Link.Functions

/-! `Answering` follows from the refinements of the functions of the Rust (theorem 0).

The Rust is proven to refine the laws (`NewRefines`, `PlanRefines`, `IntakeRefines`, `EvalRefines`,
`SweepRefines`, `ExplainRefines`), the Rust data exist for the representable data (`EncodeExists`),
the working precision of the Rust is faithful (`Faithful δRust`, proven in `Proofs.Math`), and an
answer is determined by the context (`Determinism`, proven in `Proofs.Determinism`). -/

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

/-- The data of a context that stand for the context, and the context that `Ctx::new` makes. -/
theorem ctx_ready (hn : NewRefines) (hE : EncodeExists) {c : Ctx} (hc : c.Representable) :
    ∃ (d : CtxData) (ctx : eval.context.Ctx), encodeCtx c = some d ∧ runCtx d = some ctx ∧
      CtxRep ctx d.heap c ∧ WfCtx ctx d.heap ∧ InitialHeap d.heap := by
  classical
  obtain ⟨d0, hd0, hi0⟩ := hE.2.1 c hc
  have hex : ∃ d, CtxDataRep d c ∧ InitialHeap d.heap := ⟨d0, hd0, hi0⟩
  have henc : encodeCtx c = some hex.choose := by
    unfold encodeCtx
    rw [dite_eq_left hex]
  obtain ⟨ctx, hnew, hrep, hwf⟩ := hn hex.choose c hex.choose_spec.1 hc
  exact ⟨hex.choose, ctx, henc, okOpt_eq_some.mpr hnew, hrep, hwf, hex.choose_spec.2⟩

theorem decodeMemo_spec {nodes : List ir.program.Node} {cells : List eval.heap.Cell}
    {m : eval.outcome.Memo} (h : ∃ es, MemoRep nodes cells m es) :
    MemoRep nodes cells m (decodeMemo nodes cells m) := by
  classical
  unfold decodeMemo
  rw [dite_eq_left h]
  exact h.choose_spec

theorem rustAnswer_eq {run : eval.context.Ctx → eval.heap.Heap →
      Result (eval.outcome.Memo × eval.heap.Heap)} {c : Ctx} {d : CtxData}
    {ctx : eval.context.Ctx} {memo : eval.outcome.Memo} {heap' : eval.heap.Heap}
    (hd : encodeCtx c = some d) (hr : runCtx d = some ctx) (he : run ctx d.heap = .ok (memo, heap')) :
    rustAnswer run c = decodeMemo ctx.program.exprs.nodes.val heap'.cells.val memo := by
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

/-- The functions of the Rust meet `Answering`, when the Rust meets the laws of the functions. -/
theorem answering_of_refines (hn : NewRefines) (hp : PlanRefines) (hi : IntakeRefines)
    (he : EvalRefines) (hs : SweepRefines) (hx : ExplainRefines) (hE : EncodeExists)
    (hf : Faithful δRust) (hdet : ∀ c, Determinism c) : Answering rustFunctions := by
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
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · -- explain
    intro c A L π hδ hc hS hSw
    obtain rfl := hS.ann
    have hSw' := hSweep c L hδ hc hS
    have hEv := hEval c L hδ hc hS
    obtain ⟨d, ctx, hd, hr, hrep, hwf, hinit⟩ := ctx_ready hn hE hc
    obtain ⟨memo, heap1, hev, hwfh, hex, hlaw⟩ := hs ctx d.heap c L hrep hwf hinit hc hδ hS
    have hans : rustAnswer eval.sweep c =
        decodeMemo ctx.program.exprs.nodes.val heap1.cells.val memo := rustAnswer_eq hd hr hev
    have hF : rustFunctions.sweep c c.ann L = rustAnswer eval.sweep c := rfl
    have hmem := decodeMemo_spec hex
    rw [← hans] at hmem
    -- the place has an entry of the answer of sweep, so a place of the memo stands for it
    have hsw : HasEntry (rustAnswer eval.sweep c) π := hSw
    obtain ⟨e, he1, he2⟩ := id hsw
    obtain ⟨e', he'1, he'2⟩ := forall₂_exists_left hmem he1
    have hpl : ∃ e ∈ memo.entries.val,
        PlaceRep ctx.program.exprs.nodes.val heap1.cells.val e.place π :=
      ⟨e', he'1, he2 ▸ he'2.1⟩
    obtain ⟨memo', heap2, hexp, _, hex2, hlaw2⟩ := hx ctx d.heap heap1 c L memo
      (rustAnswer eval.sweep c) hpl.choose.place π hrep hwf hinit hc hδ hS hev hwfh hmem
      hpl.choose_spec.2 hsw
    have hX : rustFunctions.explain c c.ann L π =
        decodeMemo ctx.program.exprs.nodes.val heap2.cells.val memo' := by
      show rustExplain c π = _
      unfold rustExplain
      rw [hd]
      simp only
      rw [hr]
      simp only
      rw [okOpt_eq_some.mpr hev]
      simp only
      rw [dite_eq_left hpl, okOpt_eq_some.mpr hexp]
    have hlawX := hlaw2 _ (decodeMemo_spec hex2)
    have hEq1 : rustFunctions.sweep c c.ann L = rustAnswer eval.sweep c := rfl
    have hEq2 : rustFunctions.eval c c.ann L = rustAnswer eval.eval c := rfl
    rw [hX, hEq1, hEq2]
    exact ⟨hlawX, fun e he e' he' h => hdet c _ _ hlawX.1 hSw'.1 e he e' he' h,
      fun e he e' he' h => hdet c _ _ hlawX.1 hEv.1 e he e' he' h⟩

end Lemma.Link
