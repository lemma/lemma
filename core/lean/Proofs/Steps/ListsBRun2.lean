module
public import Proofs.Steps.ListsBRun

/-! Package S3 part B: `step_elementwise` in its cases (`ew_run`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.Lists

open Lemma.Ir
open Classical

/-- The tail of the rule, as the proofs for the four kinds give it, for the values `xs` of the elements
that satisfy `S` (what the answer says of them: their types). -/
def EWTailSpec (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (place : eval.outcome.Place)
    (kind : eval.steps_lists.Kind) (F : List Thunk → List Value → Option Outcome)
    (g : Nat → Nat) (S : List Value → Prop) : Prop :=
  ∀ (ts vs : alloc.vec.Vec Usize) (reads1 : alloc.vec.Vec eval.outcome.Place)
    (ts' : List Thunk) (xs : List Value),
    List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap.cells.val) (ids ts) ts' →
    List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap.cells.val) (ids vs) xs →
    ts'.length ≤ 2 ^ 30 → xs.length = ts'.length → S xs →
    (F ts' xs = none ∧ ∃ e', ewTail ctx heap place kind ts vs reads1 = .fail e') ∨
    (∃ o', F ts' xs = some o' ∧
      ewTail ctx heap place kind ts vs reads1 ⦃ r =>
        ∃ o heap3, r = (eval.outcome.Stepped.Done reads1 o, heap3) ∧
          OutcomeRep ctx.program.exprs.nodes.val heap3.cells.val o o' ∧
          Grew ctx.program.exprs.nodes.val heap heap3 (g xs.length) ⦄)

/-- The result of a rule: it ends in a panic that no `Step` of an extension of the memo can avoid
(`N`), or it ends with a result of `post`. -/
def Out {α : Type} (x : Result α) (N : Prop) (post : α → Prop) : Prop :=
  (N ∧ ∃ e, x = .fail e) ∨ x ⦃ post ⦄

theorem out_bind {α β : Type} {X : Result α} {K : α → Result β} {N : Prop} {P : α → Prop}
    {post : β → Prop} (hX : X ⦃ P ⦄) (hK : ∀ a, P a → Out (K a) N post) :
    Out (Std.bind X K) N post := by
  obtain ⟨a, ha, hP⟩ := spec_imp_exists hX
  rw [ha, Std.bind_ok]
  exact hK a hP

theorem out_bind_fail {α β : Type} {X : Result α} {K : α → Result β} {N : Prop}
    {post : β → Prop} (hN : N) {e : Error} (hX : X = .fail e) : Out (Std.bind X K) N post := by
  left
  refine ⟨hN, e, ?_⟩
  rw [hX]
  simp

theorem out_ok {α : Type} {a : α} {N : Prop} {post : α → Prop} (h : post a) :
    Out (ok a) N post := .inr ((spec_ok _).mpr h)

theorem out_fail {α : Type} {e : Error} {N : Prop} {post : α → Prop} (hN : N) :
    Out (.fail e : Result α) N post := .inl ⟨hN, e, rfl⟩

theorem lb_spec_of_ok {α : Type} {x : Result α} {a : α} {Q : α → Prop} (h : x = ok a) (hq : Q a) :
    x ⦃ Q ⦄ := by
  rw [h]; exact (spec_ok _).mpr hq

theorem lb_element_reads_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (memo : eval.outcome.Memo) (es : List Entry) (place : eval.outcome.Place) (v n expr : Usize)
    (Φ : Frame) (op xe : Expr) (x : Value) (ts' : List Ir.Thunk)
    (hmemo : MemoRep nodes heap.cells.val memo es) (hwf : WfHeap nodes heap.cells.val)
    (hprog : WfExprs nodes) (hroom : ListRoom heap)
    (hΦ : FrameRep nodes heap.cells.val place.frame.val Φ)
    (hop : ExprRep nodes place.expr.val op) (hxe : ExprRep nodes expr.val xe)
    (hv : ValueRep nodes heap.cells.val v.val x) (hts : x.asList? = some ts')
    (hn : n.val = ts'.length) (hn30 : ts'.length ≤ 2 ^ 30) :
    eval.steps_lists.element_reads heap memo place v n expr ⦃ r =>
      ElemReadsPost nodes heap es op Φ ts' xe r ⦄ := by
  unfold eval.steps_lists.element_reads
  exact lb_element_reads_loop_spec heap memo es place v n expr Φ op xe x ts' hmemo hwf hprog hroom
    hΦ hop hxe hv hts hn hn30 (alloc.vec.Vec.new Usize) (alloc.vec.Vec.new eval.outcome.Place)
    (alloc.vec.Vec.new eval.outcome.Outcome) 0#usize (by simp) (by simp [ids])
    (by simp) ⟨[], by simp, .nil⟩

theorem ewPost_need {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {memo : Memo} {Φ : Frame} {e l body : Expr}
    {F : List Thunk → List Value → Option Outcome} {q : eval.outcome.Place}
    (hext : HeapExtends heap heap') (hwf : WfHeap nodes heap'.cells.val) (hsm : CellsSmall heap')
    (h : (∃ πq, PlaceRep nodes heap'.cells.val q πq) ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 3 ∧
      ∀ πq, PlaceRep nodes heap'.cells.val q πq → ∀ (M' : Memo) rs' o',
        (∀ x v, memo x = some v → M' x = some v) → EWRule M' Φ e l body F rs' o' →
        ∃ pre post, rs' = pre ++ πq :: post ∧ memo πq = none ∧ ∀ r ∈ pre, memo r ≠ none) :
    EWPost nodes heap memo Φ e l body F (eval.outcome.Stepped.Need q, heap') :=
  ⟨hext, hwf, hsm, h⟩

theorem ewPost_done {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {memo : Memo} {Φ : Frame} {e l body : Expr}
    {F : List Thunk → List Value → Option Outcome} {rs : alloc.vec.Vec eval.outcome.Place}
    {o : eval.outcome.Outcome}
    (hext : HeapExtends heap heap') (hwf : WfHeap nodes heap'.cells.val) (hsm : CellsSmall heap')
    (h : ∃ rs' o', DoneRep nodes heap'.cells.val rs o rs' o' ∧
      EWRule memo Φ e l body F rs' o' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs'.dedup.length o'.listLen +
        2 * pairsMade memo rs' ⟨Φ, e⟩ o') :
    EWPost nodes heap memo Φ e l body F (eval.outcome.Stepped.Done rs o, heap') :=
  ⟨hext, hwf, hsm, h⟩

theorem ew_run {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c L memo es)
    (place : eval.outcome.Place) (Φ : Frame) (e l body : Expr) (xl xb : Usize)
    (kind : eval.steps_lists.Kind) (F : List Thunk → List Value → Option Outcome)
    (g : Nat → Nat)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap.cells.val place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val e)
    (hl : ExprRep ctx.program.exprs.nodes.val xl.val l)
    (hb : ExprRep ctx.program.exprs.nodes.val xb.val body)
    (hg : ∀ n, g n ≤ 3 * n + 2) (S : List Value → Prop) (hTail : EWTailSpec ctx heap place kind F g S)
    (hS : ∀ x ts' os' xs, Memo.ofEntries es ⟨Φ, l⟩ = some (.val x) → x.asList? = some ts' →
      Gets (Memo.ofEntries es) (elementPlaces e Φ ts' body) os' →
      os'.mapM Outcome.value? = some xs → S xs) :
    Out (eval.steps_lists.step_elementwise ctx heap memo place xl xb kind)
      (EWNoStep (Memo.ofEntries es) Φ e l body F)
      (EWPost ctx.program.exprs.nodes.val heap (Memo.ofEntries es) Φ e l body F) := by
  obtain ⟨hmemo, hwf, hprog⟩ := lb_stepEnv_parts hE
  have hroom := listRoom_of_env hE
  have hP := lb_pureEnv_self hE
  have hsm : CellsSmall heap := hE.2.2.2.2.2.2.2.2
  have hg0 : Grew ctx.program.exprs.nodes.val heap heap 0 := Grew.refl hwf
  unfold eval.steps_lists.step_elementwise
  have hlo := list_operand_spec heap memo es place.frame xl Φ l hmemo hwf hprog hΦ hl hroom
  rcases hlo with ⟨v, hv, hn, e', he⟩ | hlo
  · refine out_bind_fail ?_ he
    intro M' hext rs' o' h
    rcases h with ⟨ts, os, v', hl', hv', hg', ho, hrs⟩ | ⟨o'', hl', hn', ho, hrs⟩
    · have := hext _ _ hv
      rw [this] at hl'
      have := Outcome.val.inj (Option.some.inj hl')
      subst this
      rw [hn] at hv'
      cases hv'
    · have := hext _ _ hv
      rw [this] at hl'
      exact hn' v (Option.some.inj hl').symm
  · refine out_bind hlo ?_
    rintro ⟨lr, heap1⟩ ⟨hh1, hmatch⟩
    have hh' : heap = heap1 := hh1.symm
    subst hh'
    cases lr with
    | Need p =>
      cases hm : Memo.ofEntries es ⟨Φ, l⟩ with
      | none =>
        rw [hm] at hmatch
        refine out_ok (ewPost_need hg0.1 hwf hsm ⟨⟨_, hmatch⟩, by omega, ?_⟩)
        intro πq hπq M' rs' o' hext hrule
        have := Lists.placeFun hπq hmatch
        subst this
        obtain ⟨post, hrs⟩ := ew_inv_first hrule
        exact ⟨[], post, by simp [hrs], hm, by simp⟩
      | some om => rw [hm] at hmatch; cases om <;> exact hmatch.elim
    | Pass p o =>
      cases hm : Memo.ofEntries es ⟨Φ, l⟩ with
      | none => rw [hm] at hmatch; exact hmatch.elim
      | some om =>
        cases om with
        | val x => rw [hm] at hmatch; exact hmatch.elim
        | violation ss hs =>
          rw [hm] at hmatch
          refine out_bind (lb_one_read p) ?_
          intro rs hrs
          refine out_ok (ewPost_done hg0.1 hwf hsm ⟨[⟨Φ, l⟩], .violation ss hs, ?_, ?_, ?_⟩)
          · refine ⟨?_, hmatch.2⟩
            have hrs' : rs.val = [p] := hrs
            rw [hrs']
            exact .cons hmatch.1 .nil
          · exact .inr ⟨.violation ss hs, hm, (fun v h => nomatch h), rfl, rfl⟩
          · omega
    | Elements p v n =>
      cases hm : Memo.ofEntries es ⟨Φ, l⟩ with
      | none => rw [hm] at hmatch; exact hmatch.elim
      | some om =>
        cases om with
        | violation ss hs => rw [hm] at hmatch; exact hmatch.elim
        | val x =>
          rw [hm] at hmatch
          obtain ⟨hpp, hvx, ts', hts, hn', hn30⟩ := hmatch
          refine out_bind (lb_element_reads_spec heap memo es place v n xb Φ e body x ts' hmemo
            hwf hprog hroom hΦ hop hb hvx hts hn' hn30) ?_
          rintro ⟨er, heap2⟩ hpost
          cases er with
          | Need q =>
            obtain ⟨hgrew, j, hj, hqr, hnone, os', hgets⟩ := hpost
            refine out_ok (ewPost_need hgrew.1 hgrew.2.1 (hgrew.2.2.2 hsm)
              ⟨⟨_, hqr⟩, by have := hgrew.2.2.1; omega, ?_⟩)
            intro πq hπq M' rs' o' hext hrule
            have := Lists.placeFun hπq hqr
            subst this
            obtain ⟨os2, hg2, ho2, hrs2⟩ := ew_inv_val hext hm hts hrule
            refine ⟨⟨Φ, l⟩ :: (elementPlaces e Φ ts' body).take j,
              (elementPlaces e Φ ts' body).drop (j + 1), ?_, hnone, ?_⟩
            · rw [hrs2, List.cons_append]
              exact congrArg _ (lb_elementPlaces_split e Φ ts' body j hj)
            · intro r hr
              rcases List.mem_cons.mp hr with rfl | hr
              · rw [hm]; simp
              · exact s1_gets_mem hgets hr
          | Got ts elements os =>
            obtain ⟨hh2, hts2, hel2, os', hos', hgets⟩ := hpost
            have hh2' : heap = heap2 := hh2.symm
            subst hh2'
            refine out_bind (lb_one_read p) ?_
            intro reads hreads
            have hreads' : reads.val = [p] := hreads
            have hell : elements.val.length = ts'.length := by
              have := hel2.length_eq
              simpa [lb_elementPlaces_length] using this
            have hcap : reads.val.length + elements.val.length ≤ Usize.max := by
              rw [hreads', hell]
              have : Usize.max ≥ 2 ^ 31 := by scalar_tac
              simp
              omega
            refine out_bind (lb_ew_loop_spec elements reads hcap) ?_
            intro reads1 hreads1
            have hreads1' : reads1.val = [p] ++ elements.val := by rw [hreads1, hreads']
            have hplaces : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap.cells.val)
                reads1.val (⟨Φ, l⟩ :: elementPlaces e Φ ts' body) := by
              rw [hreads1']
              exact .cons hpp hel2
            have hosl : os'.length = ts'.length := by
              have := s1_gets_length hgets
              simpa [lb_elementPlaces_length] using this
            obtain ⟨sr, hsr, hspec⟩ := pure_strict ctx heap c (alloc.vec.Vec.deref os) os' hP
              (by rw [deref_val]; exact hos')
            refine out_bind (lb_spec_of_ok hsr (rfl : sr = sr)) ?_
            intro sr' hsr'
            subst hsr'
            cases sr with
            | Violation o =>
              obtain ⟨hnall, hor⟩ := hspec
              cases hnd : Outcome.needed os' with
              | none => rw [hnd] at hor; exact hor.elim
              | some o'' =>
                rw [hnd] at hor
                refine out_ok (ewPost_done (List.prefix_refl _) hwf hsm
                  ⟨⟨Φ, l⟩ :: elementPlaces e Φ ts' body, o'', ⟨hplaces, hor⟩, ?_, ?_⟩)
                · refine .inl ⟨ts', os', x, hm, hts, hgets, ?_, rfl⟩
                  rw [lb_strict_needed hnall, hnd]
                · omega
            | Values vs =>
              obtain ⟨xs, hxs, hvs⟩ := hspec
              have hxl : xs.length = ts'.length := by
                rw [lb_mapM_value_length hxs, hosl]
              show Out (ewTail ctx heap place kind ts vs reads1) _ _
              rcases hTail ts vs reads1 ts' xs hts2 hvs hn30 hxl (hS x ts' os' xs hm hts hgets hxs) with ⟨hF, e', he'⟩ |
                ⟨o', hF, hspec2⟩
              · refine .inl ⟨?_, e', he'⟩
                intro M' hext rs' o'' hrule
                obtain ⟨os2, hg2, ho2, hrs2⟩ := ew_inv_val hext hm hts hrule
                have hg3 : Gets (Memo.ofEntries es) (elementPlaces e Φ ts' body) os2 :=
                  lb_gets_of_ext hext hg2 (fun r hr => s1_gets_mem hgets hr)
                have := s1_gets_fun hg3 hgets
                subst this
                rw [lb_strict_values hxs, hF] at ho2
                cases ho2
              · refine .inr (spec_mono hspec2 ?_)
                rintro r ⟨o, heap3, hr, hor, hgr⟩
                subst hr
                refine ewPost_done hgr.1 hgr.2.1 (hgr.2.2.2 hsm)
                  ⟨⟨Φ, l⟩ :: elementPlaces e Φ ts' body, o', ⟨placesMono hgr.1 hplaces, hor⟩, ?_, ?_⟩
                · refine .inl ⟨ts', os', x, hm, hts, hgets, ?_, rfl⟩
                  rw [lb_strict_values hxs, hF]
                · have h1 := hgr.2.2.1
                  have h2 := hg xs.length
                  have h3 := lb_reads_dedup_length e Φ ts' l body
                  rw [h3]
                  have h4 : 4 * ts'.length ≤ 4 * max (ts'.length + 1) o'.listLen := by omega
                  omega

end Lemma.Link.Lists
