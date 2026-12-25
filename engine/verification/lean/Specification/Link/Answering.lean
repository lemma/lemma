module
public import Specification.Link.Query

/-! `Answering` follows from the refinements of the functions of the Rust (theorem 0).

The Rust is proven to refine the laws (`NewRefines`, `PlanRefines`, `ListsRefines`, `IntakeRefines`,
`EvalRefines`, `SweepRefines`, `TotalRefines`, `ExplainRefines`, `QueryRefines`, `RequiredRefines`), the
Rust data exist for the representable data (`EncodeExists`), the working precision of the Rust is
faithful (`Faithful δRust`, proven in `Proofs.Math`), an answer is determined by the context
(`Determinism`, proven in `Proofs.Determinism`), and every request of a plan has an answer of each
law (`AnswersExist`, proven in `Proofs`). -/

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

/-- What a call on a context starts from, for a program that is accepted: data that stand for the
context, whose `Prepared::new` and `Ctx::new` return, on a machine that has room for the program; or the
call stops, and then the work of the request or of planning asks more indices than the machine has. -/
theorem ctx_start (hn : NewRefines) (hE : EncodeExists) {c : Ctx} (hc : c.Representable)
    (hacc : Accepted c.prog c.ann) :
    (∃ (d : CtxData) (ctx : eval.context.Ctx), encodeCtx c = some d ∧ runCtx d = some (.Ok ctx) ∧
      c.Fits ∧ CtxRep ctx d.heap c ∧ WfCtx ctx d.heap ∧ InitialHeap c d.heap) ∨
    ¬ 64 * max c.requestWork (planWork c.prog c.ann) < 2 ^ Usize.numBits ∧
      (encodeCtx c = none ∨ ∃ d, encodeCtx c = some d ∧ runCtx d = some (.Err .Index)) := by
  classical
  by_cases hex : ∃ d : CtxData, CtxDataRep d c ∧ InitialHeap c d.heap ∧
      PlanSized d.program d.annotations c.prog c.ann
  · have henc : encodeCtx c = some hex.choose := by
      unfold encodeCtx
      rw [dite_eq_left hex]
    obtain ⟨hdata, hinit, hsized⟩ := hex.choose_spec
    obtain ⟨r, hp, hr⟩ := hn hex.choose c hdata hc hacc
    cases r with
    | Ok p =>
      obtain ⟨hfits, ctx, hnew, hrep, hwf⟩ := hr
      refine .inl ⟨hex.choose, ctx, henc, ?_, hfits, hrep, hwf, hinit⟩
      unfold runCtx
      rw [okOpt_eq_some.mpr hp]
      simp only
      rw [okOpt_eq_some.mpr hnew]
      rfl
    | Err s =>
      obtain ⟨rfl, hbig⟩ := hr
      have hw : planWork c.prog c.ann ≤ max c.requestWork (planWork c.prog c.ann) :=
        Nat.le_max_right _ _
      refine .inr ⟨fun h => hbig hsized (by omega), .inr ⟨hex.choose, henc, ?_⟩⟩
      unfold runCtx
      rw [okOpt_eq_some.mpr hp]
  · refine .inr ⟨fun h => ?_, .inl ?_⟩
    · have hr : c.requestWork ≤ max c.requestWork (planWork c.prog c.ann) := Nat.le_max_left _ _
      have hw : planWork c.prog c.ann ≤ max c.requestWork (planWork c.prog c.ann) :=
        Nat.le_max_right _ _
      obtain ⟨hP, hA⟩ := fits_of_planWork hc.1 hc.2.1 (by rw [wordLimit_bits]; omega)
      exact hex (hE.2 c ⟨hP, hA, hc.2.2⟩ (by omega))
    · unfold encodeCtx
      rw [dite_eq_right hex]

/-- The data of a plan: some that stand for the program and hold nothing else, or the work of planning
asks more indices than the machine has. -/
theorem plan_start (hE : EncodeExists) {P : Program} {A : Annotations} (hP : P.Representable)
    (hA : Annotations.Representable P A) :
    (∃ d : PlanData, encodePlan P A = some d ∧ PlanRep d P A ∧
      PlanSized d.program d.annotations P A) ∨
    encodePlan P A = none ∧ ¬ 64 * planWork P A < 2 ^ Usize.numBits := by
  classical
  by_cases hex : ∃ d : PlanData, PlanRep d P A ∧ PlanSized d.program d.annotations P A
  · refine .inl ⟨hex.choose, ?_, hex.choose_spec⟩
    unfold encodePlan
    rw [dite_eq_left hex]
  · refine .inr ⟨?_, fun h => ?_⟩
    · unfold encodePlan
      rw [dite_eq_right hex]
    · obtain ⟨hP', hA'⟩ := fits_of_planWork hP hA (by rw [wordLimit_bits]; exact h)
      obtain ⟨d, hd, hs, -⟩ := hE.1 P A hP' hA'
      exact hex ⟨d, hd, hs⟩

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

theorem decodeReports_spec {rs : alloc.vec.Vec plan.reports.Report} {xs : List Report}
    (h : List.Forall₂ ReportRep rs.val xs) :
    List.Forall₂ ReportRep rs.val (decodeReports rs) := by
  classical
  unfold decodeReports
  rw [dite_eq_left ⟨xs, h⟩]
  exact (Exists.choose_spec (⟨xs, h⟩ : ∃ xs, List.Forall₂ ReportRep rs.val xs))

/-! ## Runs -/

/-- A run that returned what the law says meets the contract of a call with any events. -/
theorem returned_meets {β : Type} {b : β} {law : β → Prop} {events : List Execution.Event}
    (hlaw : law b) : (Execution.Run.returned b).Meets rustMachine events law :=
  ⟨(fun h => nomatch h), (fun b hb => by cases hb; exact hlaw), (fun cause hc => nomatch hc),
    fun _ _ => ⟨_, rfl⟩⟩

/-- A function that does not stop and returns what the law says meets the contract of a call with
any events. -/
theorem runOk_meets {α β : Type} {r : Result α} {a : α} {f : α → β} {law : β → Prop}
    {events : List Execution.Event} (hr : r = .ok a) (hlaw : law (f a)) :
    (runOk r f).Meets rustMachine events law := by
  unfold runOk
  rw [okOpt_eq_some.mpr hr]
  exact returned_meets hlaw

/-- A stop for the indices of a work that the machine has not the indices for meets the contract. -/
theorem stopped_meets {β : Type} {work : Nat} {law : β → Prop}
    (hbig : ¬ 64 * work < 2 ^ Usize.numBits) :
    (Execution.Run.stopped (.index (64 * work)) : Execution.Run β).Meets rustMachine
      (Execution.demand work) law := by
  refine ⟨(fun h => nomatch h), (fun b hb => nomatch hb), ?_, ?_⟩
  · intro cause hc
    cases hc
    refine ⟨[], .index (64 * work), [], rfl, ite_eq_right hbig, ?_⟩
    intro pre a post hpre
    simp at hpre
  · intro _ hs
    exact absurd (hs.1.1 (64 * work) (by simp [Execution.demand])) hbig

/-- A function that may stop and returns for an amount of work (`Returns`) meets the contract of a
call that asks the indices of the work. -/
theorem runStop_meets {α β : Type} {work : Nat}
    {r : Result (core.result.Result α eval.storage.Stop × eval.heap.Heap)}
    {res : core.result.Result α eval.storage.Stop} {h : eval.heap.Heap}
    {f : α → eval.heap.Heap → β} {good : α → Prop} {law : β → Prop}
    (hr : r = .ok (res, h)) (hret : Returns work res good) (hlaw : ∀ a, good a → law (f a h)) :
    (runStop work r f).Meets rustMachine (Execution.demand work) law := by
  unfold runStop
  rw [okOpt_eq_some.mpr hr]
  cases res with
  | Ok a =>
    exact ⟨(fun h => nomatch h), (fun b hb => by cases hb; exact hlaw a hret.1),
      (fun cause hc => nomatch hc), fun _ _ => ⟨_, rfl⟩⟩
  | Err s =>
    obtain ⟨⟨rfl, hbig⟩, -⟩ := hret
    exact stopped_meets hbig

/-- What a function that may stop returned, when its run returned. -/
theorem runStop_returned {α β : Type} {work : Nat}
    {res : core.result.Result α eval.storage.Stop} {h : eval.heap.Heap}
    {f : α → eval.heap.Heap → β} {b : β}
    (hb : runStop work (.ok (res, h)) f = .returned b) : ∃ a, res = .Ok a ∧ b = f a h := by
  unfold runStop at hb
  rw [okOpt_eq_some.mpr rfl] at hb
  cases res with
  | Ok a =>
    cases hb
    exact ⟨a, rfl, rfl⟩
  | Err s => cases s <;> cases hb

/-- Every request of a plan has an answer of each law. -/
def AnswersExist : Prop :=
  ∀ c : Ctx, c.Representable → c.δ = δRust → Setup c c.ann →
    (∃ es, EvalLaw c es) ∧ (∃ es, SweepLaw c es) ∧ (∃ es, TotalLaw c es)

/-- The run of a function that makes a memo meets the contract of its law, for the work of an
answer of the law. -/
theorem rustAnswer_meets {W : Works}
    {run : eval.context.Ctx → eval.heap.Heap →
      Result (core.result.Result eval.outcome.Memo eval.storage.Stop × eval.heap.Heap)}
    {law : Ctx → List Entry → Prop} (hn : NewRefines) (hE : EncodeExists)
    (hW : ∀ c es, max c.requestWork (planWork c.prog c.ann) ≤ W.answer c es)
    (hA : AnswerRefines W run law) {c : Ctx} (hδ : c.δ = δRust) (hc : c.Representable)
    (hS : Setup c c.ann) (hex : ∃ es, law c es) :
    ∃ es, law c es ∧
      (rustAnswer W run law c).Meets rustMachine (Execution.demand (W.answer c es)) (law c) := by
  classical
  refine ⟨hex.choose, hex.choose_spec, ?_⟩
  have hw : answerWork W c law = W.answer c hex.choose := by
    unfold answerWork
    rw [dite_eq_left hex]
  unfold rustAnswer
  rcases ctx_start hn hE hc hS.planned.toAccepted with
    ⟨d, ctx, hd, hr, hfits, hrep, hwf, hinit⟩ | ⟨hbig, hnone⟩
  · obtain ⟨r, heap', hrun, hret⟩ :=
      hA ctx d.heap c hex.choose hrep hwf hinit hfits hδ hS hex.choose_spec
    rw [hd]
    simp only
    rw [hr]
    simp only
    rw [hw]
    exact runStop_meets hrun hret fun memo hg => hg.2.2 _ (decodeMemo_spec hg.2.1)
  · have stop := stopped_meets (law := law c) (work := W.answer c hex.choose) fun h =>
      hbig (lt_of_le_of_lt (Nat.mul_le_mul_left 64 (hW c _)) h)
    rcases hnone with hd | ⟨d, hd, hr⟩
    · rw [hd]
      simp only
      rw [hw]
      exact stop
    · rw [hd]
      simp only
      rw [hr]
      simp only
      rw [hw]
      exact stop

/-- What `total` of the Rust returned: the memo of the answer, in the heap that it returns, with an
entry for every place of the answer. -/
theorem rustTotal_returned {W : Works} (hn : NewRefines) (hE : EncodeExists)
    (ht : TotalRefines W) {c : Ctx} (hδ : c.δ = δRust) (hc : c.Representable)
    (hS : Setup c c.ann) (hex : ∃ es, TotalLaw c es) {ts : List Entry} {π : Place}
    (hts : rustAnswer W eval.total TotalLaw c = .returned ts) (hπ : HasEntry ts π) :
    ∃ (d : CtxData) (ctx : eval.context.Ctx) (memo : eval.outcome.Memo) (heap1 : eval.heap.Heap)
      (hpl : ∃ e ∈ memo.entries.val, PlaceRep ctx.program.exprs.nodes.val heap1 e.place π),
      encodeCtx c = some d ∧ runCtx d = some (.Ok ctx) ∧ c.Fits ∧
      CtxRep ctx d.heap c ∧ WfCtx ctx d.heap ∧ InitialHeap c d.heap ∧
      eval.total ctx d.heap = .ok (.Ok memo, heap1) ∧ WfHeap ctx.program.exprs.nodes.val heap1 ∧
      ts = decodeMemo c ctx.program.exprs.nodes.val heap1 memo ∧
      MemoRep c ctx.program.exprs.nodes.val heap1 memo ts ∧
      PlaceRep ctx.program.exprs.nodes.val heap1 hpl.choose.place π := by
  classical
  unfold rustAnswer at hts
  obtain ⟨d, ctx, hd, hr, hfits, hrep, hwf, hinit⟩ : ∃ (d : CtxData) (ctx : eval.context.Ctx),
      encodeCtx c = some d ∧ runCtx d = some (.Ok ctx) ∧ c.Fits ∧ CtxRep ctx d.heap c ∧
        WfCtx ctx d.heap ∧ InitialHeap c d.heap := by
    rcases ctx_start hn hE hc hS.planned.toAccepted with h | ⟨-, hd | ⟨d, hd, hr⟩⟩
    · exact h
    · rw [hd] at hts
      cases hts
    · rw [hd] at hts
      simp only at hts
      rw [hr] at hts
      cases hts
  obtain ⟨r, heap1, hrun, hret⟩ :=
    ht ctx d.heap c hex.choose hrep hwf hinit hfits hδ hS hex.choose_spec
  rw [hd] at hts
  simp only at hts
  rw [hr] at hts
  simp only at hts
  rw [hrun] at hts
  obtain ⟨memo, rfl, rfl⟩ := runStop_returned hts
  obtain ⟨hwfh, hexm, -⟩ := hret.1
  have hmem := decodeMemo_spec hexm
  obtain ⟨e, he1, he2⟩ := id hπ
  obtain ⟨e', he'1, he'2⟩ := forall₂_exists_left hmem.1 he1
  have hpl : ∃ e ∈ memo.entries.val,
      PlaceRep ctx.program.exprs.nodes.val heap1 e.place π :=
    ⟨e', he'1, he2 ▸ he'2.1⟩
  exact ⟨d, ctx, memo, heap1, hpl, hd, hr, hfits, hrep, hwf, hinit, hrun, hwfh, rfl, hmem,
    hpl.choose_spec.2⟩

/-- The functions of the Rust meet `Answering`, when the Rust meets the laws of the functions. -/
theorem answering_of_refines {W : Works} (hn : NewRefines) (hp : PlanRefines) (hl : ListsRefines)
    (hi : IntakeRefines) (he : EvalRefines W) (hs : SweepRefines W) (ht : TotalRefines W)
    (hx : ExplainRefines W) (hq : QueryRefines W) (hm : RequiredRefines W) (hE : EncodeExists)
    (hWp : ∀ P A, W.plan P A = planWork P A)
    (hWr : ∀ c, W.request c = max c.requestWork (planWork c.prog c.ann))
    (hW : ∀ c es, max c.requestWork (planWork c.prog c.ann) ≤ W.answer c es)
    (hf : Faithful δRust) (hdet : ∀ c, Determinism c) (hex : AnswersExist) :
    Answering (rustFunctions W) W := by
  classical
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_⟩
  · -- plan
    intro P A hP hA
    change (rustPlan W P A).Meets _ _ _
    unfold rustPlan
    rw [hWp]
    rcases plan_start hE hP hA with ⟨d, hd, hrep, hsized⟩ | ⟨hd, hbig⟩
    swap
    · rw [hd]
      exact stopped_meets hbig
    obtain ⟨r, hr, hcase⟩ := hp d P A hrep hP hA
    rw [hd]
    simp only
    unfold runPlan
    rw [okOpt_eq_some.mpr hr]
    rcases r with r | s
    swap
    · obtain ⟨rfl, hbig⟩ := hcase
      exact stopped_meets (hbig hsized)
    refine returned_meets ?_
    cases r with
    | Ok u =>
      cases u
      exact ⟨⟨fun _ => hcase.1, fun _ => rfl⟩, fun rs h => nomatch h⟩
    | Err rs =>
      obtain ⟨hnp, ⟨xs, hxs⟩, hrest⟩ := hcase
      refine ⟨⟨fun h => (nomatch h), fun h => absurd h hnp⟩, ?_⟩
      intro rs' h
      cases h
      exact hrest _ (decodeReports_spec hxs)
  · -- the list check
    intro P A hP hA hacc
    change (rustLists W P A).Meets _ _ _
    unfold rustLists
    rw [hWp]
    rcases plan_start hE hP hA with ⟨d, hd, hrep, hsized⟩ | ⟨hd, hbig⟩
    swap
    · rw [hd]
      exact stopped_meets hbig
    obtain ⟨r, hr, hcase⟩ := hl d P A hrep hP hA hacc
    rw [hd]
    simp only
    unfold runPlan
    rw [okOpt_eq_some.mpr hr]
    rcases r with found | s
    swap
    · obtain ⟨rfl, hbig⟩ := hcase
      exact stopped_meets (hbig hsized)
    refine returned_meets ?_
    rw [Option.isNone_iff_eq_none]
    exact hcase.1
  · -- intake
    intro c hc hPl
    change (rustIntake W c).Meets _ _ _
    unfold rustIntake
    rw [hWr]
    rcases ctx_start hn hE hc hPl.toAccepted with
      ⟨d, ctx, hd, hr, hfits, hrep, hwf, -⟩ | ⟨hbig, hd | ⟨d, hd, hr⟩⟩
    · obtain ⟨b, hint, hiff⟩ := hi ctx d.heap c hrep hwf hfits hPl
      rw [hd]
      simp only
      rw [hr]
      simp only
      exact runOk_meets hint hiff
    · rw [hd]
      exact stopped_meets hbig
    · rw [hd]
      simp only
      rw [hr]
      exact stopped_meets hbig
  · -- eval, sweep and total
    intro c A hδ hc hS
    obtain rfl := hS.ann
    obtain ⟨xe, xs, xt⟩ := hex c hc hδ hS
    have hEv := rustAnswer_meets hn hE hW he hδ hc hS xe
    have hSw := rustAnswer_meets hn hE hW hs hδ hc hS xs
    have hTo := rustAnswer_meets hn hE hW ht hδ hc hS xt
    refine ⟨hEv, hSw, hTo, ?_, ?_⟩
    · intro es ss h1 h2
      obtain ⟨_, _, m1⟩ := hEv
      obtain ⟨_, _, m2⟩ := hSw
      exact fun e he e' he' h =>
        hdet c _ _ (m2.sound _ h2).1 (m1.sound _ h1).1 e he e' he' h
    · intro ss ts h1 h2
      obtain ⟨_, _, m1⟩ := hSw
      obtain ⟨_, _, m2⟩ := hTo
      exact fun e he e' he' h =>
        hdet c _ _ (m2.sound _ h2).1 (m1.sound _ h1).1 e he e' he' h
  · -- explain, query and required, on a place of the answer of total
    intro c A ts π hδ hc hS hts hπ
    obtain rfl := hS.ann
    obtain ⟨-, -, xt⟩ := hex c hc hδ hS
    have hlawT : TotalLaw c ts := by
      obtain ⟨_, _, m⟩ := rustAnswer_meets hn hE hW ht hδ hc hS xt
      exact m.sound _ hts
    obtain ⟨d, ctx, memo, heap1, hpl, hd, hr, hfits, hrep, hwf, hinit, hev, hwfh, hdec, hmem, hpr⟩ :=
      rustTotal_returned hn hE ht hδ hc hS xt hts hπ
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨r, heap2, hexp, hret⟩ := hx ctx d.heap heap1 c memo ts hpl.choose.place π hrep hwf
        hinit hfits hδ hS hev hwfh hmem hpr hπ
      change (rustExplain W c π).Meets _ _ _
      unfold rustExplain
      rw [hd]
      simp only
      rw [hr]
      simp only
      rw [okOpt_eq_some.mpr hev]
      simp only
      rw [dite_eq_left hpl, ← hdec]
      refine runStop_meets hexp hret fun xs hg => ?_
      have hlawX := hg.2.2 _ (decodeExplained_spec hg.2.1)
      exact ⟨hlawX.1, fun e he e' he' h => hdet c _ _ hlawX.1.1 hlawT.1 e he e' he' h, hlawX.2⟩
    · obtain ⟨r, heap2, hqe, hret⟩ := hq ctx d.heap heap1 c memo ts hpl.choose.place π hrep hwf
        hinit hfits hδ hS hev hwfh hmem hpr hπ
      change (rustQuery W c c.ann π).Meets _ _ _
      unfold rustQuery onTotal
      rw [hd]
      simp only
      rw [hr]
      simp only
      rw [okOpt_eq_some.mpr hev]
      simp only
      rw [dite_eq_left hpl]
      exact runStop_meets hqe hret fun g hg => hg
    · obtain ⟨r, heap2, hme, hret⟩ := hm ctx d.heap heap1 c memo ts hpl.choose.place π hrep hwf
        hinit hfits hδ hS hev hwfh hmem hpr hπ
      change (rustRequired W c c.ann π).Meets _ _ _
      unfold rustRequired onTotal
      rw [hd]
      simp only
      rw [hr]
      simp only
      rw [okOpt_eq_some.mpr hev]
      simp only
      rw [dite_eq_left hpl]
      refine runStop_meets hme hret fun mk hg => ?_
      cases mk with
      | All => exact hg
      | Keys ks =>
        obtain ⟨hexk, hall⟩ := hg
        have hdk : List.Forall₂ (fun i k => PathRep heap2 i.val k) ks.val (decodeKeys heap2 ks) := by
          unfold decodeKeys
          rw [dite_eq_left hexk]
          exact hexk.choose_spec
        exact hall _ hdk

end Lemma.Link
