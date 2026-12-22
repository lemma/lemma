module
public import Proofs.Steps.ListsBRun

/-! `step_elementwise` in its cases (`ew_run`). -/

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
    List.Forall₂ (ThunkRep ctx.program.exprs.nodes.val heap) (ids ts) ts' →
    List.Forall₂ (ValueRep ctx.program.exprs.nodes.val heap) (ids vs) xs →
    ts'.length ≤ stepRoom → xs.length = ts'.length → S xs →
    (F ts' xs = none ∧ ∃ e', ewTail ctx heap place kind ts vs reads1 = .fail e') ∨
    (∃ o', F ts' xs = some o' ∧
      ewTail ctx heap place kind ts vs reads1 ⦃ r =>
        ∃ o heap3, r = (eval.outcome.Stepped.Done reads1 o, heap3) ∧
          OutcomeRep ctx.program.exprs.nodes.val heap3 o o' ∧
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

theorem lb_spec_of_ok {α : Type} {x : Result α} {a : α} {Q : α → Prop} (h : x = ok a) (hq : Q a) :
    x ⦃ Q ⦄ := by
  rw [h]; exact (spec_ok _).mpr hq

theorem ewPost_need {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {memo : Memo} {Φ : Frame} {e l body : Expr}
    {F : List Thunk → List Value → Option Outcome} {q : eval.outcome.Place} {k : Usize}
    (hext : HeapExtends heap heap') (hwf : WfHeap nodes heap') (hsm : CellsSmall heap')
    (h : (∃ πq, PlaceRep nodes heap' q πq) ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 3 ∧
      ∀ πq, PlaceRep nodes heap' q πq → ∀ (M' : Memo) rs' o',
        (∀ x v, memo x = some v → M' x = some v) → EWRule M' Φ e l body F rs' o' →
        ∃ pre post, rs' = pre ++ πq :: post ∧ memo πq = none ∧ ∀ r ∈ pre, memo r ≠ none) :
    EWPost nodes heap memo Φ e l body F (eval.outcome.Stepped.Need q k, heap') :=
  ⟨hext, hwf, hsm, h⟩

theorem ewPost_done {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    {memo : Memo} {Φ : Frame} {e l body : Expr}
    {F : List Thunk → List Value → Option Outcome} {rs : alloc.vec.Vec eval.outcome.Place}
    {o : eval.outcome.Outcome}
    (hext : HeapExtends heap heap') (hwf : WfHeap nodes heap') (hsm : CellsSmall heap')
    (h : ∃ rs' o', DoneRep nodes heap' rs o rs' o' ∧
      EWRule memo Φ e l body F rs' o' ∧
      heap'.cells.val.length ≤ heap.cells.val.length + 16 + 4 * max rs'.dedup.length o'.listLen) :
    EWPost nodes heap memo Φ e l body F (eval.outcome.Stepped.Done rs o, heap') :=
  ⟨hext, hwf, hsm, h⟩

theorem ew_run {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (hE : StepEnv ctx heap c memo es)
    (place : eval.outcome.Place) (Φ : Frame) (e l body : Expr) (xl xb : Usize)
    (kind : eval.steps_lists.Kind) (F : List Thunk → List Value → Option Outcome)
    (g : Nat → Nat)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hop : ExprRep ctx.program.exprs.nodes.val place.expr.val e)
    (hl : ExprRep ctx.program.exprs.nodes.val xl.val l)
    (hb : ExprRep ctx.program.exprs.nodes.val xb.val body)
    (hg : ∀ n, g n ≤ 4 * n + 3) (S : List Value → Prop) (hTail : EWTailSpec ctx heap place kind F g S)
    (hS : ∀ x ts' os' xs, Memo.ofEntries es ⟨Φ, l⟩ = some (.val x) → x.asList? = some ts' →
      Gets (Memo.ofEntries es) (elementPlaces e Φ ts' body) os' →
      os'.mapM Outcome.value? = some xs → S xs) :
    Out (eval.steps_lists.step_elementwise ctx heap memo place { l := xl, expr := xb } kind 0#usize)
      (EWNoStep (Memo.ofEntries es) Φ e l body F)
      (EWPost ctx.program.exprs.nodes.val heap (Memo.ofEntries es) Φ e l body F) := by
  obtain ⟨hmemo, hwf, hprog⟩ := stepEnv_parts hE
  have hroom := listRoom_of_env hE
  have hP := pureEnv_self' hE
  have hsm : CellsSmall heap := hE.2.2.2.2.2.2.2.2
  have hg0 : Grew ctx.program.exprs.nodes.val heap heap 0 := Grew.refl hwf
  unfold eval.steps_lists.step_elementwise eval.steps_lists.read_bodies
  rw [Std.bind_assoc]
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
        simp only [uncurry,Std.bind_ok]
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
          obtain ⟨rs,read,hrs⟩ := direct_one_read p
          simp only [read,uncurry,Std.bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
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
          obtain ⟨_,scan,fm,heap2,rfl,hpost⟩ := spec_imp_exists (lb_first_missing_loop_spec
            heap memo es place { v, n } { l := xl, expr := xb } Φ e body x ts'
            hmemo hwf hprog hroom hΦ hop hb hvx hts hn' hn30 0#usize)
          simp only [eval.steps_lists.body_stop,scan,Std.bind_ok,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch]
          cases fm with
          | Err qk =>
            obtain ⟨q, j⟩ := qk
            obtain ⟨hgrew, -, hj, hqr, hnone, hpre⟩ := hpost
            simp only [uncurry,Std.bind_ok]
            refine out_ok (ewPost_need hgrew.1 hgrew.2.1 (hgrew.2.2.2 hsm)
              ⟨⟨_, hqr⟩, by have := hgrew.2.2.1; omega, ?_⟩)
            intro πq hπq M' rs' o' hext hrule
            have := Lists.placeFun hπq hqr
            subst this
            obtain ⟨os2, hg2, ho2, hrs2⟩ := ew_inv_val hext hm hts hrule
            refine ⟨⟨Φ, l⟩ :: (elementPlaces e Φ ts' body).take j.val,
              (elementPlaces e Φ ts' body).drop (j.val + 1), ?_, hnone, ?_⟩
            · rw [hrs2, List.cons_append]
              exact congrArg _ (lb_elementPlaces_split e Φ ts' body j.val hj)
            · intro r hr
              rcases List.mem_cons.mp hr with rfl | hr
              · rw [hm]; simp
              · obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr
                have hi' : i < j.val := by simp at hi; omega
                have hil : i < ts'.length := by omega
                have : r = ⟨Φ.extend e ts'[i] (i + 1), body⟩ := by
                  rw [← hri, List.getElem_take]
                  have := lb_elementPlaces_get' e Φ ts' body i hil
                  rw [List.getElem?_eq_getElem (by rw [lb_elementPlaces_length]; exact hil)] at this
                  exact Option.some.inj this
                rw [this]
                exact hpre i hil (Nat.zero_le _) hi'
          | Ok stop =>
            obtain ⟨eq,hh2,hall⟩ := hpost
            subst stop heap2
            obtain ⟨rv,hrv,hrv'⟩ := spec_imp_exists (lb_one_read p)
            unfold eval.steps_lists.one_read eval.copies.one_place alloc.vec.Vec.with_capacity at hrv
            have start : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap)
                rv.val [⟨Φ, l⟩] := by
              rw [hrv']; exact .cons hpp .nil
            have readAll := lb_fill_elements_loop_spec heap memo es place v n xb Φ e body x ts'
              hmemo hwf hprog hroom hΦ hop hb hvx hts (by omega) hn30
              (fun j hj _ => hall j hj (Nat.zero_le _)) true [⟨Φ,l⟩] (by simp)
              (alloc.vec.Vec.new _) rv (alloc.vec.Vec.new _) 0#usize
              (by simp) (by simp [ids]) (by simpa using start) ⟨[], by simp, .nil⟩
            obtain ⟨⟨heap3,ts,reads1,os⟩,hre,hh3,hts2,hplaces,os',hos',hgets⟩ :=
              spec_imp_exists readAll
            dsimp only at hh3 hts2 hplaces hos' hgets
            subst heap3
            simp only [hn',List.take_length,ite_true] at hts2
            rw [hn', List.take_of_length_le (by rw [lb_elementPlaces_length])] at hplaces hgets
            obtain ⟨capacity,inc,_⟩ := HeapSpec.usize_add_ok (x := n) (y := 1#usize)
              (by have := hroom.slack; show n.val + 1 ≤ Usize.max; omega)
            simp only [inc,plan.occurrences.Direct.Insts.Lemma_irPlanPremisesTableBuffer.fresh,
              Std.bind_ok,uncurry,hrv,eval.steps_lists.fill_elements,hre,core.option.Option.is_none,
              Option.isNone_none,ite_true]
            have hosl : os'.length = ts'.length := by
              have := Lemma.Ir.Gets.length_eq hgets
              simpa [lb_elementPlaces_length] using this
            obtain ⟨sr, heapS, hsr, hgS, hspec⟩ := s1_spec_exists_pair
              (s1_strict hwf (s1_pure_room hP) (alloc.vec.Vec.deref os)
                (by rw [deref_val]; exact hos'))
            refine out_bind (lb_spec_of_ok hsr (rfl : (sr, heapS) = (sr, heapS))) ?_
            intro sr' hsr'
            subst hsr'
            cases sr with
            | Violation o =>
              obtain ⟨hnall, hor⟩ := hspec
              cases hnd : Outcome.combined os' with
              | none => rw [hnd] at hor; exact hor.elim
              | some o'' =>
                rw [hnd] at hor
                refine out_ok (ewPost_done hgS.1 hgS.2.1 (hgS.2.2.2 hsm)
                  ⟨⟨Φ, l⟩ :: elementPlaces e Φ ts' body, o'',
                    ⟨placesMono hgS.1 hplaces, hor⟩, ?_, ?_⟩)
                · refine .inl ⟨ts', os', x, hm, hts, hgets, ?_, rfl⟩
                  rw [strict_needed hnall, hnd]
                · have := hgS.2.2.1
                  omega
            | Values vs =>
              have hS : heap = heapS := (s1_strict_values_heap hsr).symm
              subst hS
              obtain ⟨xs, hxs, hvs⟩ := hspec
              have hxl : xs.length = ts'.length := by
                rw [Lemma.Link.s1_mapM_value_length hxs, hosl]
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
                rw [strict_values hxs, hF] at ho2
                cases ho2
              · refine .inr (spec_mono hspec2 ?_)
                rintro r ⟨o, heap3, hr, hor, hgr⟩
                subst hr
                refine ewPost_done hgr.1 hgr.2.1 (hgr.2.2.2 hsm)
                  ⟨⟨Φ, l⟩ :: elementPlaces e Φ ts' body, o', ⟨placesMono hgr.1 hplaces, hor⟩, ?_, ?_⟩
                · refine .inl ⟨ts', os', x, hm, hts, hgets, ?_, rfl⟩
                  rw [strict_values hxs, hF]
                · have h1 := hgr.2.2.1
                  have h2 := hg xs.length
                  have h3 := lb_reads_dedup_length e Φ ts' l body
                  rw [h3]
                  have h4 : 4 * ts'.length ≤ 4 * max (ts'.length + 1) o'.listLen := by omega
                  omega

end Lemma.Link.Lists
