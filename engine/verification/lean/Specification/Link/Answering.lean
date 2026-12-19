module
public import Specification.Link.Query

/-! `Answering` follows from the refinements of the functions of the Rust (theorem 0).

The Rust is proven to refine the laws (`NewRefines`, `PlanRefines`, `ListsRefines`, `IntakeRefines`,
`EvalRefines`, `SweepRefines`, `TotalRefines`, `ExplainRefines`, `QueryRefines`, `MustRefines`), the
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

/-- The data of a context that stand for the context, and the context that `Ctx::new` makes of
them and what `Prepared::new` makes of their program and annotations. -/
theorem ctx_ready (hn : NewRefines) {c : Ctx} (hc : c.Representable)
    (hex : ∃ d, CtxDataRep d c ∧ InitialHeap c d.heap) :
    ∃ (d : CtxData) (ctx : eval.context.Ctx), encodeCtx c = some d ∧ runCtx d = some ctx ∧
      CtxRep ctx d.heap c ∧ WfCtx ctx d.heap ∧ InitialHeap c d.heap := by
  classical
  have henc : encodeCtx c = some hex.choose := by
    unfold encodeCtx
    rw [dite_eq_left hex]
  obtain ⟨p, ctx, hp, hnew, hrep, hwf⟩ := hn hex.choose c hex.choose_spec.1 hc
  have hrun : runCtx hex.choose = some ctx := by
    unfold runCtx
    rw [okOpt_eq_some.mpr hp]
    exact okOpt_eq_some.mpr hnew
  exact ⟨hex.choose, ctx, henc, hrun, hrep, hwf, hex.choose_spec.2⟩

/-- A request that no Rust data stand for has no encoding, and its work is more than the machine has
the indices for. -/
theorem encode_none (hE : EncodeExists) {c : Ctx} (hc : c.Representable)
    (hex : ¬ ∃ d, CtxDataRep d c ∧ InitialHeap c d.heap) :
    encodeCtx c = none ∧ ¬ 64 * c.requestWork < 2 ^ Usize.numBits := by
  classical
  refine ⟨?_, fun h => hex (hE.2 c hc h)⟩
  unfold encodeCtx
  rw [dite_eq_right hex]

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

/-- A function that does not stop and returns what the law says meets the contract of a call with
any events. -/
theorem runOk_meets {α β : Type} {r : Result α} {a : α} {f : α → β} {law : β → Prop}
    {events : List Execution.Event} (hr : r = .ok a) (hlaw : law (f a)) :
    (runOk r f).Meets rustMachine events law := by
  unfold runOk
  rw [okOpt_eq_some.mpr hr]
  exact ⟨(fun h => nomatch h), (fun b hb => by cases hb; exact hlaw), (fun cause hc => nomatch hc),
    fun _ _ => ⟨_, rfl⟩⟩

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
    obtain ⟨⟨rfl, hbig⟩, hcomp⟩ := hret
    refine ⟨(fun h => nomatch h), (fun b hb => nomatch hb), ?_, ?_⟩
    · intro cause hc
      cases hc
      refine ⟨[], .index (64 * work), [], rfl, ?_, ?_⟩
      · exact ite_eq_right hbig
      · intro pre a post hpre
        simp at hpre
    · intro _ hs
      obtain ⟨a, ha⟩ := hcomp (hs.1.1 (64 * work) (by simp [Execution.demand]))
      cases ha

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
    (hW : ∀ c es, c.requestWork ≤ W.answer c es) (hA : AnswerRefines W run law) {c : Ctx} (hδ : c.δ = δRust) (hc : c.Representable)
    (hS : Setup c c.ann) (hex : ∃ es, law c es) :
    ∃ es, law c es ∧
      (rustAnswer W run law c).Meets rustMachine (Execution.demand (W.answer c es)) (law c) := by
  classical
  refine ⟨hex.choose, hex.choose_spec, ?_⟩
  have hw : answerWork W c law = W.answer c hex.choose := by
    unfold answerWork
    rw [dite_eq_left hex]
  by_cases henc : ∃ d, CtxDataRep d c ∧ InitialHeap c d.heap
  swap
  · obtain ⟨hnone, hbig⟩ := encode_none hE hc henc
    unfold rustAnswer
    rw [hnone]
    simp only
    rw [hw]
    exact stopped_meets fun h => hbig (lt_of_le_of_lt (Nat.mul_le_mul_left 64 (hW c _)) h)
  obtain ⟨d, ctx, hd, hr, hrep, hwf, hinit⟩ := ctx_ready hn hc henc
  obtain ⟨r, heap', hrun, hret⟩ := hA ctx d.heap c hex.choose hrep hwf hinit hc hδ hS hex.choose_spec
  unfold rustAnswer
  rw [hd]
  simp only
  rw [hr]
  simp only
  rw [hw]
  exact runStop_meets hrun hret fun memo hg => hg.2.2 _ (decodeMemo_spec hg.2.1)

/-- What `total` of the Rust returned: the memo of the answer, in the heap that it returns, with an
entry for every place of the answer. -/
theorem rustTotal_returned {W : Works} (hn : NewRefines) (hE : EncodeExists)
    (ht : TotalRefines W) {c : Ctx} (hδ : c.δ = δRust) (hc : c.Representable)
    (hS : Setup c c.ann) (hex : ∃ es, TotalLaw c es) {ts : List Entry} {π : Place}
    (hts : rustAnswer W eval.total TotalLaw c = .returned ts) (hπ : HasEntry ts π) :
    ∃ (d : CtxData) (ctx : eval.context.Ctx) (memo : eval.outcome.Memo) (heap1 : eval.heap.Heap)
      (hpl : ∃ e ∈ memo.entries.val, PlaceRep ctx.program.exprs.nodes.val heap1 e.place π),
      encodeCtx c = some d ∧ runCtx d = some ctx ∧
      CtxRep ctx d.heap c ∧ WfCtx ctx d.heap ∧ InitialHeap c d.heap ∧
      eval.total ctx d.heap = .ok (.Ok memo, heap1) ∧ WfHeap ctx.program.exprs.nodes.val heap1 ∧
      ts = decodeMemo c ctx.program.exprs.nodes.val heap1 memo ∧
      MemoRep c ctx.program.exprs.nodes.val heap1 memo ts ∧
      PlaceRep ctx.program.exprs.nodes.val heap1 hpl.choose.place π := by
  classical
  have henc : ∃ d, CtxDataRep d c ∧ InitialHeap c d.heap := by
    by_contra h
    unfold rustAnswer at hts
    rw [(encode_none hE hc h).1] at hts
    cases hts
  obtain ⟨d, ctx, hd, hr, hrep, hwf, hinit⟩ := ctx_ready hn hc henc
  obtain ⟨r, heap1, hrun, hret⟩ := ht ctx d.heap c hex.choose hrep hwf hinit hc hδ hS hex.choose_spec
  unfold rustAnswer at hts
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
  exact ⟨d, ctx, memo, heap1, hpl, hd, hr, hrep, hwf, hinit, hrun, hwfh, rfl, hmem,
    hpl.choose_spec.2⟩

/-- The functions of the Rust meet `Answering`, when the Rust meets the laws of the functions. -/
theorem answering_of_refines {W : Works} (hn : NewRefines) (hp : PlanRefines) (hl : ListsRefines)
    (hi : IntakeRefines) (he : EvalRefines W) (hs : SweepRefines W) (ht : TotalRefines W)
    (hx : ExplainRefines W) (hq : QueryRefines W) (hm : MustRefines W) (hE : EncodeExists)
    (hWr : ∀ c, W.request c = c.requestWork) (hW : ∀ c es, c.requestWork ≤ W.answer c es)
    (hf : Faithful δRust) (hdet : ∀ c, Determinism c) (hex : AnswersExist) :
    Answering (rustFunctions W) W := by
  classical
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_⟩
  · -- plan
    intro P A hP hA
    obtain ⟨d0, hd0, -⟩ := hE.1 P A hP hA
    have hexd : ∃ d, PlanRep d P A := ⟨d0, hd0⟩
    obtain ⟨r, hr, hcase⟩ := hp hexd.choose P A hexd.choose_spec hP hA
    have henc : encodePlan P A = some hexd.choose := by
      unfold encodePlan
      rw [dite_eq_left hexd]
    change (rustPlan P A).Meets _ _ _
    unfold rustPlan
    rw [henc]
    simp only
    refine runOk_meets hr ?_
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
    obtain ⟨d0, hd0, -⟩ := hE.1 P A hP hA
    have hexd : ∃ d, PlanRep d P A := ⟨d0, hd0⟩
    obtain ⟨r, hr, hiff⟩ := hl hexd.choose P A hexd.choose_spec hP hA hacc
    have henc : encodePlan P A = some hexd.choose := by
      unfold encodePlan
      rw [dite_eq_left hexd]
    change (rustLists P A).Meets _ _ _
    unfold rustLists
    rw [henc]
    simp only
    refine runOk_meets hr ?_
    rw [Option.isNone_iff_eq_none]
    exact hiff
  · -- intake
    intro c hc hPl
    change (rustIntake W c).Meets _ _ _
    unfold rustIntake
    by_cases henc : ∃ d, CtxDataRep d c ∧ InitialHeap c d.heap
    swap
    · obtain ⟨hnone, hbig⟩ := encode_none hE hc henc
      rw [hnone]
      exact stopped_meets (by rw [hWr]; exact hbig)
    obtain ⟨d, ctx, hd, hr, hrep, hwf, hinit⟩ := ctx_ready hn hc henc
    obtain ⟨b, hint, hiff⟩ := hi ctx d.heap c hrep hwf hc hPl
    rw [hd]
    simp only
    rw [hr]
    simp only
    exact runOk_meets hint hiff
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
  · -- explain, query and must, on a place of the answer of total
    intro c A ts π hδ hc hS hts hπ
    obtain rfl := hS.ann
    obtain ⟨-, -, xt⟩ := hex c hc hδ hS
    have hlawT : TotalLaw c ts := by
      obtain ⟨_, _, m⟩ := rustAnswer_meets hn hE hW ht hδ hc hS xt
      exact m.sound _ hts
    obtain ⟨d, ctx, memo, heap1, hpl, hd, hr, hrep, hwf, hinit, hev, hwfh, hdec, hmem, hpr⟩ :=
      rustTotal_returned hn hE ht hδ hc hS xt hts hπ
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨r, heap2, hexp, hret⟩ := hx ctx d.heap heap1 c memo ts hpl.choose.place π hrep hwf
        hinit hc hδ hS hev hwfh hmem hpr hπ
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
      exact ⟨hlawX, fun e he e' he' h => hdet c _ _ hlawX.1 hlawT.1 e he e' he' h⟩
    · obtain ⟨r, heap2, hqe, hret⟩ := hq ctx d.heap heap1 c memo ts hpl.choose.place π hrep hwf
        hinit hc hδ hS hev hwfh hmem hpr hπ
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
        hinit hc hδ hS hev hwfh hmem hpr hπ
      change (rustMust W c c.ann π).Meets _ _ _
      unfold rustMust onTotal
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
