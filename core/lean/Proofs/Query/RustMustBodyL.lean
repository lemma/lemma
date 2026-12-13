module
public import Proofs.Query.RustMustTransL
public import Proofs.Query.RustMustBody

/-! Route B, layer 6 (rd-run-19): **one turn of the loop of `must` in the ledger**
(`must_body_specL`). The room: `4 Σ_{π ∈ D} (1 + nd π) + 3` for the stack and the sets
(rd-run-23), and `K` for the strict parts; the objects `form_set` makes at the places of the stack are of the universe (`hU`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {G : List Key → Prop}

variable {β : Type} [Preorder β] {Ask Stk : List Key → Place → Prop} {m : Place → β}
  {D : Finset Place} {K : Nat} {W0 : eval.query.world.World}
  {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key} {c0 : Nat}

open Lemma.Machine

abbrev MustState := eval.query.world.World × eval.heap.Heap × eval.table.KeyTable ×
  alloc.vec.Vec eval.query.machine.KeySet × alloc.vec.Vec Bool × alloc.vec.Vec Usize

abbrev MustEnd := WTup (eval.heap.Heap × eval.table.KeyTable ×
  alloc.vec.Vec eval.query.machine.KeySet × alloc.vec.Vec Bool)

def mustBody (x : MustState) :=
  eval.query.machine.must_loop.body x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

/-- A cache hit just pops. A miss runs compute with the extended waiting vector.
On suspension, the extra operands and the first missing place all reach the stack. -/
def MustAction (x y : MustState) : Prop :=
  let (W,h,kt,sets,wt,st) := x
  let (V,hv,next,values,waiting,stack) := y
  (V = W ∧ hv = h ∧ next = kt ∧ values = sets ∧ waiting = wt ∧
    stack.val.length + 1 = st.val.length ∧
    ∃ top i, st.val = stack.val ++ [top] ∧ kt.get (top,0#usize,0#usize) = ok (some i)) ∨
  ∃ top live p r more,
    (∃ pre, st.val = pre ++ [top]) ∧ kt.get (top,0#usize,0#usize) = ok none ∧
    eval.query.machine.Musts.wait ⟨kt,sets,wt⟩ top = ok ⟨kt,sets,live⟩ ∧
    WaitTrace ⟨kt,sets,wt⟩ top live ∧ live.val.length = waiting.val.length ∧ W.table.place top = ok p ∧
    eval.query.machine.Musts.compute ⟨kt,sets,live⟩ W h p (alloc.vec.Vec.new _) = ok (r,V,hv,more) ∧
    ComputePath ⟨kt,sets,live⟩ W h p (alloc.vec.Vec.new _) r V hv more ∧
    match r with
    | .Ok s => more.val = [] ∧ values.val = sets.val ++ [s] ∧
        (∃ added, kt.insert (top,0#usize,0#usize) sets.len = ok (added,next)) ∧
        (∃ a b, eval.query.machine.KeySet.union a b = ok s) ∧ ∃ S, KSet hv s S
    | .Err q => next = kt ∧ values = sets ∧
        eval.query.machine.push_needs live.deref V q more.deref st = ok (V,stack) ∧
        NeedsTrace live.deref V q more.deref st stack ∧
        stack.val.length = st.val.length + more.val.length + 1

def MustTurn (check : MustState → Prop) (span : SpanCheck) (x : MustState)
    (r : ControlFlow MustState MustEnd) : Prop :=
  check x ∧ match r with
  | .done z => x.2.2.2.2.2.val = [] ∧ z = tup x.1 (x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1)
  | .cont y => span x.1 x.2.1 y.1 y.2.1 ∧ MustAction x y

/-- Each generated body input is a state of the accepting ledger. -/
def MustAt (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (G : List Key → Prop) (Stk : List Key → Place → Prop)
    (m : Place → β) (D : Finset Place) (x : MustState) : Prop :=
  ∃ W0 heap0 ps0 T0 c0 ps T, LIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0
    x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 ps T

/-- A state of the loop and its measure. -/
def MIL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (G : List Key → Prop) (Stk : List Key → Place → Prop) (m : Place → β)
    (D : Finset Place) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (T0 : List Key) (c0 : Nat)
    (x : eval.query.world.World × eval.heap.Heap × eval.table.KeyTable ×
      alloc.vec.Vec eval.query.machine.KeySet × alloc.vec.Vec Bool × alloc.vec.Vec Usize)
    (d : Nat × Nat) : Prop :=
  ∃ W heap kt sets wt st ps T, x = (W, heap, kt, sets, wt, st) ∧
    LIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0 W heap kt sets wt st ps T ∧
    PrivateKeep W0 heap0 W heap ∧ CacheKeys sets ∧
    d = (4 * D.card + 2 - pot D ps kt wt.val st.val, st.val.length)

/-- What the loop gives, in the ledger: the entry id has its set. -/
def MPostL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (G : List Key → Prop) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (T0 : List Key) (c0 : Nat)
    (z : WTup (eval.heap.Heap × eval.table.KeyTable × alloc.vec.Vec eval.query.machine.KeySet ×
      alloc.vec.Vec Bool)) : Prop :=
  ∃ W heap kt sets wt ps T, z = tup W (heap, kt, sets, wt) ∧
    MustStepL nodes Λ ctx w false G W0 heap0 ps0 T0 W heap ps T ∧ MustsRep heap w A ps ⟨kt, sets, wt⟩ ∧
    keyGet kt c0 0 0 ≠ none

/-- **One turn of the loop of `must`.** -/
theorem must_body_specL
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    (P : MPrem w A G Ask Stk m D K)
    {DT : List Key → Finset Place}
    (hDT : ∀ T σ π', G T → Stk T σ → Done w T σ π' → π' ∈ DT T)
    (hroom : ∀ T, G T → 4 * ∑ π ∈ DT T, (1 + nd w π) + 3 ≤ Usize.max)
    (hKm : K ≤ Usize.max)
    (strict : ∀ T σ π, G T → Stk T σ → Done w T σ π → π.expr.strictParts.length ≤ 2^28)
    (x : eval.query.world.World × eval.heap.Heap × eval.table.KeyTable ×
      alloc.vec.Vec eval.query.machine.KeySet × alloc.vec.Vec Bool × alloc.vec.Vec Usize)
    (d : Nat × Nat)
    (hx : MIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0 x d) :
    (fun (world1, heap1, kt1, v2, v3, stack1) =>
      eval.query.machine.must_loop.body world1 heap1 kt1 v2 v3 stack1) x ⦃ y =>
      MustTurn (MustAt nodes Λ ctx w A G Stk m D) PrivateKeep x y ∧
      match y with
      | .done z => MPostL nodes Λ ctx w A G W0 heap0 ps0 T0 c0 z
      | .cont x' => ∃ d', MIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0 x' d' ∧
          Prod.Lex (· < ·) (· < ·) d' d ⦄ := by
  obtain ⟨W, heap, kt, sets, wt, st, ps, T, rfl, h, trail, cache, rfl⟩ := hx
  have atState : MustAt nodes Λ ctx w A G Stk m D (W,heap,kt,sets,wt,st) :=
    ⟨_,_,_,_,_,_,_,h⟩
  have hM := h.step.state
  have hnd := hM.rep.table.2.1
  have hpl : pot D ps kt wt.val st.val ≤ 4 * D.card + 1 :=
    pot_le st.val hnd (fun c hc => (h.wtg c hc).1)
  obtain ⟨hcells, hR18⟩ := h.step.stateL.small_le
  have hcd := card_le_sum_nd (w := w) D
  have hplT : pot D ps kt wt.val st.val ≤ 4 * (DT T).card + 1 :=
    h.pot_le_of (hDT T · · hM.run)
  have hcdT := card_le_sum_nd (w := w) (DT T)
  have hroomT := hroom T hM.run
  dsimp only
  unfold eval.query.machine.must_loop.body
  rw [show alloc.vec.Vec.is_empty st = ok (decide (st.length = 0)) from rfl, bind_ok]
  by_cases hem : st.val = []
  · have hb : decide (st.length = 0) = true := by simp [alloc.vec.Vec.length, hem]
    rw [hb]
    simp only [↓reduceIte, spec_ok]
    refine ⟨⟨atState, hem, rfl⟩, W, heap, kt, sets, wt, ps, T, rfl, ⟨h.step,trail⟩, h.rep, ?_⟩
    rcases h.bot with hb | ⟨c', h0, -⟩
    · exact hb
    · rw [hem] at h0
      cases h0
  · have hb : decide (st.length = 0) = false := by simp [alloc.vec.Vec.length, hem]
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨st0, t, hst⟩ := (List.eq_nil_or_concat st.val).resolve_left hem
    rw [List.concat_eq_append] at hst
    have hlen : st.val.length = st0.length + 1 := by rw [hst]; simp
    obtain ⟨i, hi, hiv⟩ := usize_sub_ok (x := alloc.vec.Vec.len st) (y := 1#usize)
      (by simp [alloc.vec.Vec.len]; omega)
    have hi' : i.val = st0.length := by simp [alloc.vec.Vec.len] at hiv; omega
    rw [hi, bind_ok]
    have hti : st.val[i.val]? = some t := by rw [hst, hi']; simp
    rw [vec_index_ok hti, bind_ok]
    have htmem : t ∈ st.val := List.mem_of_getElem? hti
    obtain ⟨σt, πt, hπt, hSt, hdt⟩ := h.stk t htmem
    have htl : t.val < ps.length := (List.getElem?_eq_some_iff.mp hπt).1
    refine spec_bind (with_call (get_spec kt (t, 0#usize, 0#usize) h.rep.1)) ?_
    rintro o ⟨probe,ho⟩
    have hresize : ∀ st' : alloc.vec.Vec Usize, st'.val = st.val.resize i.val 0#usize →
        st'.val = st0 := by
      intro st' h'
      rw [h', Lemma.Link.QuerySearch.resize_eq_take _ _ _ (by omega), hst, hi']
      simp
    cases o with
    | some k =>
      have ht : keyGet kt t.val 0 0 ≠ none := by
        have hk : keyGet kt t.val 0 0 = some k.val := by simpa using ho.symm
        rw [hk]
        simp
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
      refine spec_bind (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i 0#usize (by rfl)) ?_
      intro st' hst'
      rw [spec_ok]
      obtain ⟨h', hpot⟩ := LIL_pop h hst ht (hresize st' hst')
      refine ⟨⟨atState,.refl _ _,Or.inl ⟨rfl,rfl,rfl,rfl,rfl,by
        rw [hresize st' hst',hlen],t,k,by rw [hresize st' hst',hst],probe⟩⟩,_, ⟨W, heap, kt, sets, wt, st', ps, T, rfl, h', trail, cache, rfl⟩, ?_⟩
      have hl' : st'.val.length < st.val.length := by rw [hresize st' hst', hlen]; omega
      have hpl' : pot D ps kt wt.val st'.val ≤ 4 * D.card + 1 :=
        pot_le st'.val hnd (fun c hc => (h'.wtg c hc).1)
      by_cases he : pot D ps kt wt.val st'.val = pot D ps kt wt.val st.val
      · rw [he]
        exact Prod.Lex.right _ hl'
      · exact Prod.Lex.left _ _ (by omega)
    | none =>
      have ht : keyGet kt t.val 0 0 = none := by
        simpa using ho.symm
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have htmax : t.val < Usize.max := by omega
      refine spec_bind (with_call (wait_spec { index := kt, sets := sets, waiting := wt } t htmax)) ?_
      rintro ⟨kt', sets', wt1⟩ ⟨waitCall, waitTrace, hkt', hsets', k, hl, hlm, hwt1⟩
      dsimp only at hkt' hsets' hl hlm hwt1
      subst kt' sets'
      refine spec_bind (with_call (placeTable_place_spec hM.rep.table hπt)) ?_
      rintro p ⟨placeCall, hp, -⟩
      have hAsk : ∀ T', T <+: T' → G T' → ∀ σ, MustNeeds w πt σ → Ask T' σ :=
        fun T' h1 h2 σ hn => (P.need T' σt πt σ h2 (P.mono T T' σt h1 hSt) (done_prefix h1 hdt) hn).1
      obtain ⟨hK1, hK2⟩ := P.len T σt πt hM.run hSt hdt
      have hfc := h.fin t (by rw [hst]; simp)
      obtain ⟨rs, ob, eg, ledger, -⟩ := h.step.led
      obtain ⟨ar, -, hcanon⟩ := ledger.fams t.val πt hπt hfc.2
      have hheld := ((hcanon t hfc.1).1 rfl).2
      refine spec_bind (with_call (compute_specL (ms := ⟨kt, sets, wt1⟩) hwe hc hens hcan cache h.step.stateL h.rep
        hp hAsk hheld.1 hheld.2 (by omega) (by simp; omega))) ?_
      rintro ⟨r, W1, heap1, more⟩ ⟨computeCall, work, ps1, T1, hst1, hms1, hok, herr⟩
      dsimp only at hst1 hms1 hok herr
      have path := work rfl (strict T σt πt hM.run hSt hdt)
      have hw1 := wait_true hwt1 hl
      have hnd1 := hst1.state.rep.table.2.1
      cases r with
      | Ok s =>
        obtain ⟨noMore, hks, joined⟩ := hok s rfl
        show (do
          let (_, kt1) ← eval.table.KeyTable.insert kt (t, 0#usize, 0#usize) (alloc.vec.Vec.len sets)
          let v2 ← alloc.vec.Vec.push sets s
          let (_, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) wt1 t
          let stack1 ← alloc.vec.Vec.resize core.clone.CloneUsize st i 0#usize
          ok (cont (W1, heap1, kt1, v2, index_mut_back false, stack1))) ⦃ _ ⦄
        refine spec_bind (with_call (insert_spec kt (t, 0#usize, 0#usize) (alloc.vec.Vec.len sets) h.rep.1
          (fun _ => by have := h.entl; omega))) ?_
        rintro ⟨b, kt1⟩ ⟨insertCall, hins, hwk⟩
        refine spec_bind (alloc.vec.Vec.push_spec sets s (by have := h.setsl; omega)) ?_
        intro v2 hv2
        have hwt1t : wt1.val[t.val]? = some true := (hw1 t.val).mpr (Or.inl rfl)
        refine spec_bind (spec_of_eq (vec_index_mut_ok hwt1t)) ?_
        rintro _ rfl
        refine spec_bind (alloc.vec.Vec.resize_spec core.clone.CloneUsize st i 0#usize (by rfl)) ?_
        intro st' hst'
        apply (spec_ok _).mpr
        obtain ⟨h', hpot⟩ := LIL_ok (wt2 := alloc.vec.Vec.set wt1 t false) P h hst ht hπt hst1.toMStepL
          hms1 hks (i1 := alloc.vec.Vec.len sets) (by simp) hins hwk hv2 hl hlm
          (by rw [alloc.vec.Vec.set_val_eq, hwt1]) (hresize st' hst')
        refine ⟨⟨atState,hst1.trail,Or.inr ⟨t,wt1,p,.Ok s,more,⟨st0,hst⟩,probe,waitCall,waitTrace,?_,placeCall,
          computeCall,path,by rw [noMore]; rfl,hv2,⟨b,insertCall⟩,joined,_,hks⟩⟩,_, ⟨W1, heap1, kt1, v2,
          alloc.vec.Vec.set wt1 t false, st', ps1, T1, rfl, h', trail.trans hst1.trail,
          cacheAppend hst1.stateL.ok.h64 cache hv2 joined hks (mustHeap hst1.stateL), rfl⟩, Prod.Lex.left _ _ ?_⟩
        · rw [alloc.vec.Vec.set_val_eq,List.length_set]
        have := pot_le (D := D) st'.val hnd1 (fun c hc => (h'.wtg c hc).1)
        omega
      | Err q =>
        obtain ⟨hge, extra, hmore, hexl, hex⟩ := herr q rfl
        have hmore' : more.val = extra := by simpa using hmore
        obtain ⟨cqq, σq, πq, hnq, hdq, hprq, hcq, hkq, hfcq⟩ := hge
        have hml : more.val.length ≤ nd w πt := by rw [hmore']; exact hexl
        have htop := h.top_len (hDT T · · hM.run) hst hπt
        have hps1 : ps1.length + 2 ≤ S Λ.P Λ.A Λ.N := by
          have := hst1.stateL.small_le.1
          omega
        show (do
          let (world2, stack1) ← eval.query.machine.push_needs (alloc.vec.Vec.deref wt1) W1 q
            (alloc.vec.Vec.deref more) st
          ok (cont (world2, heap1, kt, sets, wt1, stack1))) ⦃ _ ⦄
        refine spec_bind (with_call (push_needs_spec (Q := fun π => (∃ σ, MustNeeds w πt σ ∧ Done w T1 σ π) ∧
          ∀ c : Usize, ps1[c.val]? = some π → FinishedCanon W1 c)
          (πq := πq) hwe hst1.state.wf hst1.state.rep
          ⟨hprq, List.mem_of_getElem? hcq, ⟨σq, hnq, hdq⟩, fun c hc => by
            have eqv := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hc).1 hnd1).mp (hc.trans hcq.symm)
            exact (UScalar.eq_of_val_eq eqv) ▸ hfcq⟩ (fun z hz => ?_)
          (fun c π hc hQ => by
            rw [deref_val]
            exact no_waitL P h hst hπt hSt hdt hst1.pre hst1.tpre hst1.state.run hw1 c π hc hQ.1)
          (by omega) (by
            rw [deref_val]
            omega))) ?_
        · have hz' : z ∈ extra := by rw [← hmore', ← deref_val]; exact hz
          obtain ⟨c, σ, π, hn, hd, hpr, hc', -, hfc⟩ := hex z hz'
          exact ⟨π, hpr, List.mem_of_getElem? hc', ⟨σ, hn, hd⟩, fun c' hi => by
            have eqv := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hnd1).mp (hi.trans hc'.symm)
            exact (UScalar.eq_of_val_eq eqv) ▸ hfc⟩
        rintro ⟨W2, st1⟩ ⟨pushCall,pushTrace,hW2, ids0, cq, hst1v, hidl, hcq', hQ⟩
        dsimp only at hW2 hst1v hidl hcq' hQ
        subst hW2
        apply (spec_ok _).mpr
        have hids : ids0.length ≤ nd w πt := by
          rw [hidl]
          rw [deref_val]
          omega
        obtain ⟨h', hpot⟩ := LIL_err P h hst ht hπt hSt hdt hst1.toMStepL hms1 hl hlm hwt1
          hst1v hids hcq' ⟨cqq.val, hcq, hkq⟩ (fun c hc => by
            obtain ⟨π, hi, -, hf⟩ := hQ c hc
            exact hf c hi) (fun c hc => by
            obtain ⟨π, hi, hs, -⟩ := hQ c hc
            exact ⟨π, hi, hs⟩)
        refine ⟨⟨atState,hst1.trail,Or.inr ⟨t,wt1,p,.Err q,more,⟨st0,hst⟩,probe,waitCall,waitTrace,rfl,placeCall,
          computeCall,path,rfl,rfl,pushCall,pushTrace,?_⟩⟩,_, ⟨W2, heap1, kt, sets, wt1, st1, ps1, T1, rfl, h', trail.trans hst1.trail, cache, rfl⟩, Prod.Lex.left _ _ ?_⟩
        · rw [hst1v,List.length_append,List.length_append,hidl,deref_val,List.length_singleton]
        have := pot_le (D := D) st1.val hnd1 (fun c hc => (h'.wtg c hc).1)
        omega

end Lemma.Link.QueryMust
