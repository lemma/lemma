module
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

/-- The loop ends with a frame of the request, or goes on with a smaller measure. -/
theorem tm_body (Nd : TMNeeds) {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {P : Program} {A : Annotations} (hI : PlanInputs rp ra P A) {D : Nat} {e0 : Expr}
    {bs0 : List Ty} {a : Ann} (hctx : TMCtx e0 bs0 a) (self : plan.typing.Typer)
    (stack : alloc.vec.Vec plan.typing.Frame)
    (top : Usize) (answer : Option ir.syntax.Ty)
    (hinv : TMInv rp P D e0 bs0 (self, stack, top, answer)) :
    Spec' (plan.typing.Typer.least_loop.body rp self stack top answer) (fun r =>
      match r with
      | .done y => TyperOk rp P D y.2 ∧ TMRes P ⟨D, bs0⟩ e0 y.1
      | .cont x' => TMInv rp P D e0 bs0 x' ∧ TMMeasure x' < TMMeasure (self, stack, top, answer)) := by
  obtain ⟨hT, hcnt, hdist, hcase⟩ := hinv
  dsimp only at hT hcnt hdist hcase
  unfold plan.typing.Typer.least_loop.body
  by_cases htop : top > 0#usize
  · simp only [htop, ↓reduceIte]
    have hpos : 0 < top.val := by scalar_tac
    rcases hcase with ⟨h0, _⟩ | ⟨rs, e, bs, junk, hst, hact, hstack, hlen⟩
    · omega
    obtain ⟨f, rest, rfl⟩ := hst.cons_of
    have hlen' : top.val = rest.length + 1 := by simpa using hlen
    have hfTop := hst.top
    have hbound : rest.length < stack.val.length := by
      rw [hstack]; simp
    sstep cur hcur
    have hcur' : cur.val = rest.length := by omega
    have hcb : cur.val < stack.val.length := by omega
    rw [Lemma.Link.Meas.vindex_eq _ _ hcb]
    simp only [Std.bind_ok]
    have hfeq : stack.val[cur.val] = f := by
      have h1 : stack.val[cur.val]? = some f := by
        rw [hcur', hstack, stack_get_top]
      exact (List.getElem?_eq_some_iff.mp h1).2
    rw [hfeq]
    refine Spec'.bind (tm_step Nd hI self f hT hfTop hcnt hst.reach
      (by have := room_scopes hctx hcnt; omega)) ?_
    rintro ⟨s, self1⟩ hpost
    obtain ⟨hgrow, hmem1, hT1, hcnt1, hs⟩ := hpost
    dsimp only at hgrow hmem1 hT1 hcnt1 hs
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
    cases s with
    | Eval x s1 =>
      show Spec' (do
        let o ← plan.typing.Typer.recall self1 x s1
        match o with
        | none => do
          let g ← plan.typing.Typer.frame self1 rp x s1
          let stack1 ←
            if top < alloc.vec.Vec.len stack then do
                let (_, index_mut_back) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice plan.typing.Frame) stack top
                ok (index_mut_back g)
              else alloc.vec.Vec.push stack g
          let top1 ← top + 1#usize
          ok (cont (self1, stack1, top1, answer))
        | some r => do
          let (f1, index_mut_back) ←
            alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexUsizeSlice plan.typing.Frame) stack cur
          let f2 ← plan.typing.deliver f1 r
          ok (cont (self1, index_mut_back f2, top, answer))) _
      obtain ⟨e', bs', he', hsc', hlink, hxlt, hreach'⟩ := hs
      obtain ⟨o, ho, hmo, hmiss⟩ := tm_recall Nd.types.cloneTy self1 x s1 hT1 he'.lt
      rw [ho]
      simp only [Std.bind_ok]
      cases o with
      | none =>
        refine Spec'.bind (tm_frame (P := P) (D := D) (scopes := self1.scopes.val) self1 x s1 he'
          hsc' (room_parts hctx hreach')) ?_
        rintro g ⟨hge, hgs, hgk, hgf, hgfr⟩
        have hxlt' : g.expr.val < f.expr.val := by rw [hge]; exact hxlt
        have hfresh : TMFresh self1 g := by
          intro row hrow en hen
          rw [hge] at hrow
          rw [hgs]
          exact hmiss rfl row hrow en hen
        have hactg : TMAct self1 (g :: f :: rest) := hact1.cons hxlt' hfresh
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
          simp only [Std.bind_ok]
          show Spec' (Std.bind (ok (back g)) (fun stack1 => do
            let top1 ← top + 1#usize
            ok (cont (self1, stack1, top1, answer)))) _
          simp only [Std.bind_ok]
          have hov : top.val + 1 ≤ Usize.max := by
            have := stack.property
            omega
          obtain ⟨top1, htop1e, htop1⟩ := usize_add_one top hov
          rw [htop1e]
          simp only [Std.bind_ok]
          refine Spec'.of_ok ?_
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
          rw [hst1']
          simp only [Std.bind_ok]
          have hov : top.val + 1 ≤ Usize.max := by
            have := st1.property
            rw [hq, hstack] at this
            simp at this
            omega
          obtain ⟨top1, htop1e, htop1⟩ := usize_add_one top hov
          rw [htop1e]
          simp only [Std.bind_ok]
          refine Spec'.of_ok ?_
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
        show Spec' (do
          let f2 ← plan.typing.deliver f1 r
          ok (cont (self1, back f2, top, answer))) _
        rw [hf1]
        obtain ⟨f2, hdel, hf2, hexp, hsc, hparts, hR⟩ := tm_deliver f r hwf hfTop1 hlink hres
        rw [hdel]
        simp only [Std.bind_ok]
        refine Spec'.of_ok ?_
        refine tm_tail_hit (self := self) (stack := stack) hT1 hcnt1 hd1 (hact1.replace hexp hsc)
          hst1 hf2 hexp hR hold htop ?_
        show (back f2).val = _
        rw [hback, Aeneas.Std.alloc.vec.Vec.set_val_eq, hstack, hcur']
        exact stack_set_top f f2 rest junk
    | Done r =>
      show Spec' (do
        let self2 ← plan.typing.Typer.remember self1 f.expr f.scope r
        if cur = 0#usize then ok (cont (self2, stack, cur, r))
        else do
          let i ← cur - 1#usize
          let (f1, index_mut_back) ←
            alloc.vec.Vec.index_mut
              (core.slice.index.SliceIndexUsizeSlice plan.typing.Frame) stack i
          let f2 ← plan.typing.deliver f1 r
          ok (cont (self2, index_mut_back f2, cur, answer))) _
      have hres : TMRes P ⟨D, bs⟩ e r := hs
      refine Spec'.bind (tm_remember Nd.types.cloneTy self1 f.expr f.scope r hT1 hfTop1.rep
        hfTop1.scope hres (fun row hrow => room_row hctx hT1 hcnt1 hd1 hrow) hd1
        (hact1.2 f (by simp))) ?_
      rintro self2 ⟨hsc2, hdef2, hT2, hd2, hothers⟩
      have hcnt2 : TMScCnt P D e0 bs0 self2.scopes.val := by rw [hsc2]; exact hcnt1
      by_cases hc0 : cur = 0#usize
      · simp only [hc0, ↓reduceIte]
        have hcur0 : cur.val = 0 := by rw [hc0]; simp
        obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by omega)
        exact Spec'.of_ok (tm_tail_done hT2 hcnt2 hd2 hst hfTop hres hold htop (by simp))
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
          sstep i hi
          have hi' : i.val = rest'.length := by simp at hcur'; omega
          have hib : i.val < stack.val.length := by rw [hstack]; simp; omega
          simp only [alloc.vec.Vec.index_mut_slice_index]
          obtain ⟨⟨f1, back⟩, hvb, hv, hback⟩ := Lemma.Proofs.spec_imp_exists
            (alloc.vec.Vec.index_mut_usize_spec stack i hib)
          rw [hvb]
          simp only [Std.bind_ok]
          show Spec' (do
            let f2 ← plan.typing.deliver f1 r
            ok (cont (self2, back f2, cur, answer))) _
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
          rw [hdel]
          simp only [Std.bind_ok]
          refine Spec'.of_ok ?_
          have hr2 : TMStack rp P D self2.scopes.val e0 bs0 (f' :: rest') e'' bs'' := by
            rw [hsc2]; exact hr1
          have hf2' : TMFrame rp P D self2.scopes.val f2 e'' bs'' := by
            rw [hsc2]; exact hf2
          refine tm_tail_pop (self := self) (stack := stack) (top := top) (answer := answer)
            hT2 hcnt2 hd2 ((hact1.pop hothers).replace hexp hsc) hr2 hf2' hexp hR (tmR_pos hfTop) hold (by simp at htop; omega) (by omega) ?_
          show (back f2).val = _
          rw [hback, Aeneas.Std.alloc.vec.Vec.set_val_eq, hstack, hi']
          exact stack_set_below f f' f2 rest' junk
  · simp only [htop, ↓reduceIte]
    refine Spec'.of_ok ⟨hT, ?_⟩
    have h0 : top.val = 0 := by
      have : ¬ (0 < top.val) := fun h => htop (by scalar_tac)
      omega
    rcases hcase with ⟨_, h⟩ | ⟨rs, e, bs, junk, hst, hact, hstack, hlen⟩
    · exact h
    · exfalso
      obtain ⟨f, rest, rfl⟩ := hst.cons_of
      simp at hlen
      omega

end Lemma.Link
