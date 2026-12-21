module
public import Proofs.Plan.TypeReturn
public import Proofs.Plan.TypingMachineStep
public import Proofs.Plan.TypingMachineMeasure
public import Proofs.Plan.TypingMachineAct

/-! The loop of `Typer::least`: its invariant and one iteration. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir Lemma.Proofs Lemma.Ir.Typing

namespace Lemma.Link

/-- The state of the loop: the typer, the stack, the number of active frames, the answer. -/
abbrev TMState := plan.typing.Typer × alloc.vec.Vec plan.typing.Frame × Usize ×
  Option ir.syntax.Ty

/-- The invariant of the loop for the request `e0` in the scope `bs0`: the typer is right and
either no frame is active and the answer is right, or the active frames are the first `top` of the
stack and are a stack of frames of the request. -/
def TMInv (rp : ir.program.Program) (P : Program) (D : Nat) (e0 : Expr) (bs0 : List Ty)
    (q : TMState) : Prop :=
  TyperOk rp P D q.1 ∧ TMScCnt P D e0 bs0 q.1.scopes.val ∧ TMMemoDist q.1 ∧
  ((q.2.2.1.val = 0 ∧ TMRes P ⟨D, bs0⟩ e0 q.2.2.2) ∨
   ∃ (rs : List plan.typing.Frame) (e : Expr) (bs : List Ty) (junk : List plan.typing.Frame),
     TMStack rp P D q.1.scopes.val e0 bs0 rs e bs ∧ TMAct q.1 rs ∧ q.2.1.val = rs.reverse ++ junk ∧
       q.2.2.1.val = rs.length)

/-- The weight of the active frames. -/
def TMMeasure (q : TMState) : Nat := tmMu ((q.2.1.val.take q.2.2.1.val).reverse)

theorem TMStack.cons_of {rp : ir.program.Program} {P : Program} {D : Nat}
    {s : List plan.typing.ScopeNode} {e0 : Expr} {bs0 : List Ty} {rs : List plan.typing.Frame}
    {e : Expr} {bs : List Ty} (h : TMStack rp P D s e0 bs0 rs e bs) :
    ∃ f rest, rs = f :: rest := by
  cases h with
  | one => exact ⟨_, _, rfl⟩
  | up => exact ⟨_, _, rfl⟩

theorem TMMeasure_of {q : TMState} (rs : List plan.typing.Frame) (junk : List plan.typing.Frame)
    (h1 : q.2.1.val = rs.reverse ++ junk) (h2 : q.2.2.1.val = rs.length) :
    TMMeasure q = tmMu rs := by
  unfold TMMeasure
  rw [h1, h2, List.take_left' (by simp)]
  simp

theorem usize_add_one (a : Usize) (h : a.val + 1 ≤ Usize.max) :
    ∃ b, a + 1#usize = ok b ∧ b.val = a.val + 1 := by
  have h' : (a + 1#usize) ⦃ b => b.val = a.val + 1 ⦄ := by
    step as ⟨b, hb⟩
    simpa using hb
  exact Lemma.Proofs.spec_imp_exists h'

/-- The request of the top frame is not in the memo: the frame for it is pushed. -/
theorem tm_tail_push {rp : ir.program.Program} {P : Program} {D : Nat} {e0 : Expr}
    {bs0 : List Ty} {self self1 : plan.typing.Typer} {stack stack' : alloc.vec.Vec plan.typing.Frame}
    {top top1 : Usize} {answer : Option ir.syntax.Ty} {f g : plan.typing.Frame}
    {rest : List plan.typing.Frame} {junk junk' : List plan.typing.Frame} {e e' : Expr}
    {bs bs' : List Ty} (hT1 : TyperOk rp P D self1) (hcnt1 : TMScCnt P D e0 bs0 self1.scopes.val)
    (hd1 : TMMemoDist self1) (hact : TMAct self1 (g :: f :: rest))
    (hst : TMStack rp P D self1.scopes.val e0 bs0 (f :: rest) e bs)
    (hg : TMFrame rp P D self1.scopes.val g e' bs') (hl : TMLink P D f e bs e' bs')
    (hlt : g.expr.val < f.expr.val) (hgf : g.failed = false) (hgk : g.kids.val = [])
    (hold : stack.val = (f :: rest).reverse ++ junk) (htop : top.val = rest.length + 1)
    (hnew : stack'.val = (g :: f :: rest).reverse ++ junk') (htop1 : top1.val = rest.length + 2)
    (hfTop : TMFrame rp P D self1.scopes.val f e bs) :
    TMInv rp P D e0 bs0 (self1, stack', top1, answer) ∧
      TMMeasure (self1, stack', top1, answer) < TMMeasure (self, stack, top, answer) := by
  refine ⟨⟨hT1, hcnt1, hd1, Or.inr ⟨g :: f :: rest, e', bs', junk', .up hg hl hst, hact, hnew,
    by simp [htop1]⟩⟩, ?_⟩
  rw [TMMeasure_of (q := (self1, stack', top1, answer)) (g :: f :: rest) junk' hnew
      (by simp [htop1]),
    TMMeasure_of (q := (self, stack, top, answer)) (f :: rest) junk hold (by simp [htop])]
  refine tmMu_push hlt ?_ (tmR_pos hfTop)
  have : g.parts.val ≤ Usize.max := by scalar_tac
  simp only [tmR, hgf, hgk, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.sub_zero, tmB]
  omega

/-- The request of the top frame is in the memo: the top frame gets the kid. -/
theorem tm_tail_hit {rp : ir.program.Program} {P : Program} {D : Nat} {e0 : Expr}
    {bs0 : List Ty} {self self1 : plan.typing.Typer} {stack stack' : alloc.vec.Vec plan.typing.Frame}
    {top : Usize} {answer : Option ir.syntax.Ty} {f f2 : plan.typing.Frame}
    {rest : List plan.typing.Frame} {junk : List plan.typing.Frame} {e : Expr} {bs : List Ty}
    (hT1 : TyperOk rp P D self1) (hcnt1 : TMScCnt P D e0 bs0 self1.scopes.val)
    (hd1 : TMMemoDist self1) (hact : TMAct self1 (f2 :: rest))
    (hst : TMStack rp P D self1.scopes.val e0 bs0 (f :: rest) e bs)
    (hf2 : TMFrame rp P D self1.scopes.val f2 e bs) (hexp : f2.expr = f.expr)
    (hR : tmR f2 + 1 ≤ tmR f)
    (hold : stack.val = (f :: rest).reverse ++ junk) (htop : top.val = rest.length + 1)
    (hnew : stack'.val = (f2 :: rest).reverse ++ junk) :
    TMInv rp P D e0 bs0 (self1, stack', top, answer) ∧
      TMMeasure (self1, stack', top, answer) < TMMeasure (self, stack, top, answer) := by
  refine ⟨⟨hT1, hcnt1, hd1, Or.inr ⟨f2 :: rest, e, bs, junk, hst.replace hf2, hact, hnew,
    by simp [htop]⟩⟩, ?_⟩
  rw [TMMeasure_of (q := (self1, stack', top, answer)) (f2 :: rest) junk hnew (by simp [htop]),
    TMMeasure_of (q := (self, stack, top, answer)) (f :: rest) junk hold (by simp [htop])]
  exact tmMu_top hexp (by omega)

/-- The top frame has its type: the frame below gets the kid. -/
theorem tm_tail_pop {rp : ir.program.Program} {P : Program} {D : Nat} {e0 : Expr}
    {bs0 : List Ty} {self self2 : plan.typing.Typer} {stack stack' : alloc.vec.Vec plan.typing.Frame}
    {top cur : Usize} {answer answer' : Option ir.syntax.Ty} {f f' f2 : plan.typing.Frame}
    {rest' : List plan.typing.Frame} {junk : List plan.typing.Frame} {e'' : Expr}
    {bs'' : List Ty} (hT2 : TyperOk rp P D self2) (hcnt2 : TMScCnt P D e0 bs0 self2.scopes.val)
    (hd2 : TMMemoDist self2) (hact : TMAct self2 (f2 :: rest'))
    (hr : TMStack rp P D self2.scopes.val e0 bs0 (f' :: rest') e'' bs'')
    (hf2 : TMFrame rp P D self2.scopes.val f2 e'' bs'') (hexp : f2.expr = f'.expr)
    (hR : tmR f2 + 1 ≤ tmR f') (hRf : 1 ≤ tmR f)
    (hold : stack.val = (f :: f' :: rest').reverse ++ junk) (htop : top.val = rest'.length + 2)
    (hcur : cur.val = rest'.length + 1)
    (hnew : stack'.val = (f2 :: rest').reverse ++ (f :: junk)) :
    TMInv rp P D e0 bs0 (self2, stack', cur, answer') ∧
      TMMeasure (self2, stack', cur, answer') < TMMeasure (self, stack, top, answer) := by
  refine ⟨⟨hT2, hcnt2, hd2, Or.inr ⟨f2 :: rest', e'', bs'', f :: junk, hr.replace hf2, hact, hnew,
    by simp [hcur]⟩⟩, ?_⟩
  rw [TMMeasure_of (q := (self2, stack', cur, answer')) (f2 :: rest') (f :: junk) hnew
      (by simp [hcur]),
    TMMeasure_of (q := (self, stack, top, answer)) (f :: f' :: rest') junk hold (by simp [htop])]
  exact tmMu_pop hexp hR hRf

/-- The bottom frame has its type: the request has its answer. -/
theorem tm_tail_done {rp : ir.program.Program} {P : Program} {D : Nat} {e0 : Expr}
    {bs0 : List Ty} {self self2 : plan.typing.Typer} {stack : alloc.vec.Vec plan.typing.Frame}
    {top cur : Usize} {answer answer' : Option ir.syntax.Ty} {f : plan.typing.Frame}
    {junk : List plan.typing.Frame} {e : Expr} {bs : List Ty} (hT2 : TyperOk rp P D self2)
    (hcnt2 : TMScCnt P D e0 bs0 self2.scopes.val) (hd2 : TMMemoDist self2)
    (hst : TMStack rp P D self.scopes.val e0 bs0 [f] e bs)
    (hfTop : TMFrame rp P D self.scopes.val f e bs) (hres : TMRes P ⟨D, bs⟩ e answer')
    (hold : stack.val = [f].reverse ++ junk) (htop : top.val = 1) (hcur : cur.val = 0) :
    TMInv rp P D e0 bs0 (self2, stack, cur, answer') ∧
      TMMeasure (self2, stack, cur, answer') < TMMeasure (self, stack, top, answer) := by
  obtain ⟨rfl, rfl⟩ := hst.bottom
  refine ⟨⟨hT2, hcnt2, hd2, Or.inl ⟨hcur, hres⟩⟩, ?_⟩
  rw [TMMeasure_of (q := (self, stack, top, answer)) [f] junk hold (by simp [htop])]
  have : TMMeasure (self2, stack, cur, answer') = 0 := by
    unfold TMMeasure
    simp [hcur, tmMu]
  rw [this]
  exact tmMu_pos (tmR_pos hfTop)

private theorem usize_room (n : Usize) : n.val ≤ Usize.max := by scalar_tac

open plan.occurrences.Direct.Insts in
abbrev directTurn := plan.typing.Typer.try_turn Lemma_irPlanTypingInferenceBuffer
  (Lemma_irPlanTypingSlot plan.typing.ScopeNode) (Lemma_irPlanTypingSlot ir.syntax.Ty) (Lemma_irPlanTypingSlot plan.typing.Frame)
  (Lemma_irPlanTypingSlot (Usize × Option ir.syntax.Ty))
  (Lemma_irPlanPremisesTableBuffer Usize) (Lemma_irPlanPremisesTableBuffer (Usize × I64))
  (Lemma_irPlanPremisesTableBuffer ir.syntax.KeyPart)

/-- Every active turn either completes the root or decreases the weight
of the remaining work. Completed children leave no pending answer. -/
theorem tm_turn (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A)
    {index : Option eval.table.KeyTable} (hxidx : MemberSource rp index) {D : Nat} {e0 : Expr}
    {bs0 : List Ty} {a : Ann} (hctx : TMCtx e0 bs0 a) (self : plan.typing.Typer)
    (stack : alloc.vec.Vec plan.typing.Frame)
    (top : Usize) (htop : top > 0#usize)
    (hinv : TMInv rp P D e0 bs0 (self, stack, top, none)) :
    Spec' (directTurn self index rp stack top ()) (fun r =>
      match r.1 with
      | .Err _ => False
      | .Ok (cursor,out) =>
        PlanRoom.TurnWrites self index rp stack top r.2.1 r.2.2.1 cursor out ∧
        TMInv rp P D e0 bs0 (r.2.1,r.2.2.1,cursor,out) ∧
        TMMeasure (r.2.1,r.2.2.1,cursor,out) < TMMeasure (self,stack,top,none)) := by
  obtain ⟨hT, hcnt, hdist, hcase⟩ := hinv
  dsimp only at hT hcnt hdist hcase
  unfold directTurn plan.typing.Typer.try_turn
  have hpos : 0 < top.val := by scalar_tac
  rcases hcase with ⟨h0, _⟩ | ⟨rs, e, bs, junk, hst, hact, hstack, hlen⟩
  · omega
  obtain ⟨f, rest, rfl⟩ := hst.cons_of
  have hlen' : top.val = rest.length + 1 := by simpa using hlen
  have hfTop := hst.top
  have hbound : rest.length < stack.val.length := by
    rw [hstack]; simp
  obtain ⟨cur,sub,hcur⟩ := spec_imp_exists (UScalar.sub_spec (x := top) (y := 1#usize) (by scalar_tac))
  simp at hcur
  rw [sub,Std.bind_ok]
  have hcur' : cur.val = rest.length := by omega
  have hcb : cur.val < stack.val.length := by omega
  rw [Lemma.Link.Meas.vindex_eq _ _ hcb]
  simp only [Std.bind_ok]
  have hfeq : stack.val[cur.val] = f := by
    have h1 : stack.val[cur.val]? = some f := by
      rw [hcur', hstack, stack_get_top]
    exact (List.getElem?_eq_some_iff.mp h1).2
  rw [hfeq]
  have get : stack.index_usize cur = ok f := by
    simpa [hfeq] using Meas.vindex_eq stack cur hcb
  obtain ⟨s,self1,stepRun,writes,hpost⟩ := tm_step Nd hI hxidx self f hT hfTop hcnt hst.reach
    (by have := room_scopes hctx hcnt; omega) (room_scopes hctx hcnt).2 (room_parts hctx hst.reach).2
  have start : PlanRoom.TurnStart self index rp stack top cur f self1 s := ⟨sub,get,writes⟩
  unfold PlanRoom.directStep PlanRoom.decideStep at stepRun
  simp only [stepRun,Std.bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨hgrow, hmem1, hT1, hcnt1, hs⟩ := hpost
  have hd1 : TMMemoDist self1 := by
    intro x row hrow
    rw [hmem1] at hrow
    exact hdist x row hrow
  have hact1 : TMAct self1 (f :: rest) := hact.memo_eq hmem1
  have hwf : ∀ T ∈ bs, Ty.WF P D T := tm_scopeWF hT hfTop.scope
  have hst1 := hst.grow hgrow
  have hfTop1 := hfTop.grow hgrow
  have hold := hstack
  have htop : top.val = rest.length + 1 := hlen'
  have depth : top.val ≤ nodeLimit := by simpa [htop] using hst.depth hctx
  have counted : P.Counted := hI.2.2.2.2.1.2.2.1
  cases s with
  | Eval x s1 =>
    obtain ⟨e', bs', he', hsc', hlink, hxlt, hreach'⟩ := hs
    obtain ⟨o, ho, hmo, hmiss⟩ := tm_recall self1 x s1 hT1
    dsimp only
    unfold directRecall at ho
    rw [ho]
    simp only [Std.bind_ok,uncurry]
    cases o with
    | none =>
      obtain ⟨hit,lookup,_⟩ := tm_recorded self1 x s1 hT1
      have absent : hit = none := by
        cases hit with
        | none => rfl
        | some ty =>
          simp [plan.typing.Typer.try_recall,lookup,CopyTrace.cached_direct,uncurry,
            core.result.Result.Insts.CoreOpsTry.branch] at ho
      subst hit
      obtain ⟨g,make,hge,hgs,hgk,hgf,hgfr⟩ := tm_frame (P := P) (D := D) (scopes := self1.scopes.val) self1 x s1 he'
        hsc' (room_parts hctx hreach').1
      rw [make,Std.bind_ok]
      have hxlt' : g.expr.val < f.expr.val := by rw [hge]; exact hxlt
      have hfresh : TMFresh self1 g := by
        intro row hrow en hen
        rw [hge] at hrow
        rw [hgs]
        exact hmiss rfl row hrow en hen
      have hactg : TMAct self1 (g :: f :: rest) := hact1.cons hxlt' hfresh
      unfold plan.typing.try_enter
      by_cases hts : top < alloc.vec.Vec.len stack
      · simp only [hts, ↓reduceIte]
        have htb : top.val < stack.val.length := by
          have h1 : top.val < (alloc.vec.Vec.len stack).val := hts
          rwa [Aeneas.Std.alloc.vec.Vec.len_val] at h1
        obtain ⟨j0, js, rfl⟩ : ∃ j0 js, junk = j0 :: js := by
          cases junk with
          | nil => rw [hstack] at htb; simp at htb; omega
          | cons j0 js => exact ⟨j0, js, rfl⟩
        simp only [alloc.vec.Vec.index_mut_slice_index]
        obtain ⟨⟨st0, back⟩, hvb, hv, hback⟩ := Lemma.Proofs.spec_imp_exists
          (alloc.vec.Vec.index_mut_usize_spec stack top htb)
        rw [hvb]
        simp only [Std.bind_ok,uncurry]
        have hov : top.val + 1 ≤ Usize.max := by
          have := stack.property
          omega
        obtain ⟨top1, htop1e, htop1⟩ := usize_add_one top hov
        rw [htop1e]
        simp only [Std.bind_ok]
        refine Spec'.of_ok ⟨PlanRoom.turn_enter start depth lookup make (by omega) (by omega) ?_ htop1e,?_⟩
        · simp [plan.typing.try_enter,hts,hvb,uncurry]
        refine tm_tail_push (self := self) (stack := stack) (junk := j0 :: js) (junk' := js)
          hT1 hcnt1 hd1 hactg hst1 hgfr hlink hxlt' hgf hgk hold htop ?_ (by omega) hfTop1
        show (back g).val = _
        rw [hback, Aeneas.Std.alloc.vec.Vec.set_val_eq, hstack, htop]
        exact stack_set_stale g j0 (f :: rest) js
      · simp only [hts, ↓reduceIte]
        have hnt : ¬ top.val < stack.val.length := by
          intro h
          apply hts
          show top.val < (alloc.vec.Vec.len stack).val
          rw [Aeneas.Std.alloc.vec.Vec.len_val]
          exact h
        have hjunk : junk = [] := by
          rw [hstack] at hnt
          simp at hnt
          cases junk with
          | nil => rfl
          | cons j0 js => simp at hnt; omega
        subst hjunk
        have hlt_nodes : ∀ y ∈ g :: f :: rest, y.expr.val < rp.exprs.nodes.val.length := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hgfr.rep.lt
          · exact hst.lt_nodes y hy
        have hlenN := pairwise_len_le (g :: f :: rest) _ hactg.1 hlt_nodes
        have hN : rp.exprs.nodes.val.length ≤ Usize.max := rp.exprs.nodes.property
        have hroomS : stack.val.length < Usize.max := by
          rw [hstack]
          simp only [List.length_cons, List.length_reverse, List.append_nil] at hlenN ⊢
          omega
        obtain ⟨st1, hst1', hq⟩ := Spec'.push stack g hroomS
        simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,hst1',uncurry,Std.bind_ok]
        have hov : top.val + 1 ≤ Usize.max := by
          have := st1.property
          rw [hq, hstack] at this
          simp at this
          omega
        obtain ⟨top1, htop1e, htop1⟩ := usize_add_one top hov
        rw [htop1e]
        simp only [Std.bind_ok]
        refine Spec'.of_ok ⟨PlanRoom.turn_enter start depth lookup make (by omega) (by omega) ?_ htop1e,?_⟩
        · simp [plan.typing.try_enter,hts,plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,
            hst1',uncurry]
        refine tm_tail_push (self := self) (stack := stack) (junk := []) (junk' := [])
          hT1 hcnt1 hd1 hactg hst1 hgfr hlink hxlt' hgf hgk hold htop ?_ (by omega) hfTop1
        rw [hq, hstack]
        simp
    | some r =>
      have hres := hmo r rfl e' bs' he' hsc'
      simp only [alloc.vec.Vec.index_mut_slice_index]
      obtain ⟨⟨f1, back⟩, hvb, hv, hback⟩ := Lemma.Proofs.spec_imp_exists
        (alloc.vec.Vec.index_mut_usize_spec stack cur hcb)
      rw [hvb]
      simp only [Std.bind_ok]
      have hf1 : f1 = f := by rw [hv, hfeq]
      rw [hf1]
      obtain ⟨f2, hdel, hf2, hexp, hsc, hparts, hR⟩ := tm_deliver f r hwf hfTop1 hlink hres
      unfold directDeliver at hdel
      simp only [uncurry,hdel]
      simp only [Std.bind_ok,uncurry]
      rw [hf1] at hvb
      have small : f.kids.val.length < Usize.max := by
        have := TMLink.lt hfTop1 hlink
        have bound : f.parts.val ≤ Usize.max := usize_room f.parts
        omega
      have count : f.kids.val.length ≤ nodeLimit := by
        have := TMLink.lt hfTop1 hlink
        have := (room_parts hctx hst.reach).2
        have := hfTop1.parts
        omega
      refine Spec'.of_ok ⟨PlanRoom.turn_hit start
        (hres.cached_room counted (tm_scopeWF hT1 hsc')) count ho hvb small hdel,?_⟩
      refine tm_tail_hit (self := self) (stack := stack) hT1 hcnt1 hd1 (hact1.replace hexp hsc)
        hst1 hf2 hexp hR hold htop ?_
      show (back f2).val = _
      rw [hback, Aeneas.Std.alloc.vec.Vec.set_val_eq, hstack, hcur']
      exact stack_set_top f f2 rest junk
  | Done r =>
    have hres : TMRes P ⟨D, bs⟩ e r := hs
    obtain ⟨self2,write,hsc2,hdef2,hT2,hd2,hothers⟩ := tm_remember self1 f.expr f.scope r hT1 hfTop1.rep
      hfTop1.scope hres (fun row hrow => (room_row hctx hT1 hcnt1 hd1 hrow).1) hd1
      (hact1.2 f (by simp))
    dsimp only
    have data : DataRoom rp ra := hI.2.2.2.2.2.2
    unfold DataRoom at data
    have saved : PlanRoom.MemoReturn rp self1 self2 f r :=
      ⟨hT1.2.2.1,hfTop1.rep.lt,fun _ hrow => (room_row hctx hT1 hcnt1 hd1 hrow).1,
       by omega,fun _ hrow => (room_row hctx hT1 hcnt1 hd1 hrow).2,
       hres.cached_room counted hwf,write⟩
    unfold directRemember at write
    rw [write]
    simp only [Std.bind_ok,uncurry]
    have hcnt2 : TMScCnt P D e0 bs0 self2.scopes.val := by rw [hsc2]; exact hcnt1
    by_cases hc0 : cur = 0#usize
    · simp only [hc0, ↓reduceIte]
      have hcur0 : cur.val = 0 := by rw [hc0]; simp
      obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hc0] at start
      exact Spec'.of_ok ⟨PlanRoom.turn_root start saved,
        tm_tail_done hT2 hcnt2 hd2 hst hfTop hres hold htop (by simp)⟩
    · simp only [hc0, ↓reduceIte]
      have hcpos : 0 < cur.val := by
        have : ¬ cur.val = 0 := fun h => hc0 (UScalar.eq_of_val_eq (by simpa using h))
        omega
      obtain ⟨f', rest', rfl⟩ : ∃ f' rest', rest = f' :: rest' := by
        cases rest with
        | nil => simp at hcur'; omega
        | cons f' rest' => exact ⟨f', rest', rfl⟩
      cases hst with
      | @up _ _ _ e'' _ bs'' _ hg hl hr =>
        obtain ⟨i,subi,hi⟩ := spec_imp_exists
          (UScalar.sub_spec (x := cur) (y := 1#usize) (hcpos))
        simp at hi
        rw [subi,Std.bind_ok]
        have hi' : i.val = rest'.length := by simp at hcur'; omega
        have hib : i.val < stack.val.length := by rw [hstack]; simp; omega
        simp only [alloc.vec.Vec.index_mut_slice_index]
        obtain ⟨⟨f1, back⟩, hvb, hv, hback⟩ := Lemma.Proofs.spec_imp_exists
          (alloc.vec.Vec.index_mut_usize_spec stack i hib)
        rw [hvb]
        simp only [Std.bind_ok]
        have hf1 : f1 = f' := by
          have h1 : stack.val[i.val]? = some f' := by
            rw [hi', hstack, stack_get_below]
          rw [hv]
          exact (List.getElem?_eq_some_iff.mp h1).2
        rw [hf1]
        have hr1 := hr.grow hgrow
        have hf'1 := hr.top.grow hgrow
        have hwf' : ∀ T ∈ bs'', Ty.WF P D T := tm_scopeWF hT hr.top.scope
        obtain ⟨f2, hdel, hf2, hexp, hsc, hparts, hR⟩ := tm_deliver f' r hwf' hf'1 hl hres
        unfold directDeliver at hdel
        simp only [uncurry,hdel]
        simp only [Std.bind_ok,uncurry]
        rw [hf1] at hvb
        have small : f'.kids.val.length < Usize.max := by
          have := TMLink.lt hf'1 hl
          have bound : f'.parts.val ≤ Usize.max := usize_room f'.parts
          omega
        have count : f'.kids.val.length ≤ nodeLimit := by
          have := TMLink.lt hf'1 hl
          have := (room_parts hctx hr.reach).2
          have := hf'1.parts
          omega
        refine Spec'.of_ok ⟨PlanRoom.turn_parent start saved hc0 subi hvb count small hdel,?_⟩
        have hr2 : TMStack rp P D self2.scopes.val e0 bs0 (f' :: rest') e'' bs'' := by
          rw [hsc2]; exact hr1
        have hf2' : TMFrame rp P D self2.scopes.val f2 e'' bs'' := by
          rw [hsc2]; exact hf2
        refine tm_tail_pop (self := self) (stack := stack) (top := top) (answer := none)
          hT2 hcnt2 hd2 ((hact1.pop hothers).replace hexp hsc) hr2 hf2' hexp hR (tmR_pos hfTop) hold (by simp at htop; omega) (by omega) ?_
        show (back f2).val = _
        rw [hback, Aeneas.Std.alloc.vec.Vec.set_val_eq, hstack, hi']
        exact stack_set_below f f' f2 rest' junk

end Lemma.Link
