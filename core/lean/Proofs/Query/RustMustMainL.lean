module
public import Proofs.Query.RustMustBodyL
public import Proofs.Query.RustMustMain

/-! Route B, layer 6 (rd-run-19): **`must` of the machine in the ledger** (`must_specL`): the
world a world of the ledger (`MWorldL`), `ensure` in the ledger (`EnsureAtL`); the room is that of
the stack and the sets, `4 Σ_{π ∈ D} (1 + nd π) + 3 ≤ Usize.max` (rd-run-23), and `K ≤ Usize.max`
for the strict parts, both static; the objects `form_set` makes at the places of the stack are of the universe (`hU`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryMust

open Lemma.Ir Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable Lemma.Link.QueryWorld
  Lemma.Ir.Demand Lemma.Link.QueryClose Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {G : List Key → Prop}

variable {β : Type} [Preorder β] {Ask Stk : List Key → Place → Prop} {m : Place → β}
  {D : Finset Place} {K : Nat}

open Lemma.Machine

/-- Launch, every generated loop turn and the successful final lookup, at
the very worlds, heaps and sets returned by the preceding calls. -/
def MustRun (check : MustState → Prop) (span : SpanCheck) (ensure : EnsureCheck)
    (W : eval.query.world.World) (h : eval.heap.Heap) (p : eval.outcome.Place)
    (ks : eval.query.machine.KeySet) (X : eval.query.world.World) (hx : eval.heap.Heap) : Prop :=
  ∃ kt c V hv st Y hy index sets wt,
    eval.table.KeyTable.new = ok kt ∧
    eval.query.machine.canonical_of W h p = ok (c,V,hv) ∧ span W h V hv ∧ AtEnsure ensure W h p V hv ∧
    (alloc.vec.Vec.new Usize).push c = ok st ∧
    eval.query.machine.must_loop V hv kt (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) st =
      ok (tup Y (hy,index,sets,wt)) ∧
    History mustBody (MustTurn check span)
      (V,hv,kt,alloc.vec.Vec.new _,alloc.vec.Vec.new _,st) (tup Y (hy,index,sets,wt)) ∧
    eval.query.machine.Musts.get ⟨index,sets,wt⟩ Y hy p = ok (.Ok ks,X,hx) ∧ span Y hy X hx ∧ AtEnsure ensure Y hy p X hx

/-- **The loop of `must`.** -/
theorem must_loop_specL
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    (P : MPrem w A G Ask Stk m D K)
    {DT : List Key → Finset Place}
    (hDT : ∀ T σ π', G T → Stk T σ → Done w T σ π' → π' ∈ DT T)
    (hroom : ∀ T, G T → 4 * ∑ π ∈ DT T, (1 + nd w π) + 3 ≤ Usize.max)
    (hKm : K ≤ Usize.max)
    (strict : ∀ T σ π, G T → Stk T σ → Done w T σ π → π.expr.strictParts.length ≤ 2^28)
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key}
    {c0 : Nat}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {kt : eval.table.KeyTable}
    {sets : alloc.vec.Vec eval.query.machine.KeySet} {wt : alloc.vec.Vec Bool}
    {st : alloc.vec.Vec Usize} {d : Nat × Nat}
    (hx : MIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0
      (W, heap, kt, sets, wt, st) d) :
    eval.query.machine.must_loop W heap kt sets wt st ⦃ z =>
      History mustBody (MustTurn (MustAt nodes Λ ctx w A G Stk m D) PrivateKeep)
        (W,heap,kt,sets,wt,st) z ∧ MPostL nodes Λ ctx w A G W0 heap0 ps0 T0 c0 z ⦄ := by
  unfold eval.query.machine.must_loop
  refine historyGhost (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
    (MIL nodes Λ ctx w A G Stk m D W0 heap0 ps0 T0 c0) _ mustBody _ _ ?_ d hx
  rintro ⟨a,b,c,e,f,s⟩ k state
  refine spec_mono (must_body_specL hwe hc hens hcan P hDT hroom hKm strict _ k state) ?_
  intro r post
  cases r <;> exact post

/-- **`must` of the machine in the ledger** at a place asked for and on the stack of the run:
`mustSet` of the place. The room: that of the stack, `4 Σ_{π ∈ DT T} (1 + nd π) + 3` at every
table `T` of the run, `DT T` holding the places of the stack under `T`, and `K`. -/
theorem must_specL
    (hwe : WfExprs nodes) (hc : WCtx nodes ctx w)
    (hens : ∀ σ, EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A false Λ.SD G Ask σ)
    (hcan : ∀ T σ π', G T → Ask T σ → Done w T σ π' → mustSet w A σ = mustSet w A π')
    (P : MPrem w A G Ask Stk m D K)
    {DT : List Key → Finset Place}
    (hDT : ∀ T σ π', G T → Stk T σ → Done w T σ π' → π' ∈ DT T)
    (hroom : ∀ T, G T → 4 * ∑ π ∈ DT T, (1 + nd w π) + 3 ≤ Usize.max)
    (hKm : K ≤ Usize.max)
    (strict : ∀ T σ π, G T → Stk T σ → Done w T σ π → π.expr.strictParts.length ≤ 2^28) (hAm : ∀ T T' σ, T <+: T' → Ask T σ → Ask T' σ)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {T : List Key}
    {place : eval.outcome.Place} {π : Place} (hM : MWorldL nodes Λ ctx w false G W heap ps T)
    (hp : PlaceRep nodes heap place π) (hA : Ask T π) (hS : Stk T π) :
    eval.query.machine.must W heap place ⦃ r =>
      (∃ ps' T', MWorldL nodes Λ ctx w false G r.2.1 r.2.2 ps' T') ∧
      ∃ ks, r.1 = mkOf ks ∧ KSet r.2.2 ks (mustSet w A π) ∧
        MustRun (MustAt nodes Λ ctx w A G Stk m D) PrivateKeep Recorded W heap place ks r.2.1 r.2.2 ⦄ := by
  have hk : W.kind = .Accepting := by
    have := hM.rep.kind
    cases h : W.kind
    · rw [h] at this
      simp at this
    · rfl
  unfold eval.query.machine.must
  rw [hk]
  refine spec_bind (core.cmp.PartialEq.ne.trait_default.spec _ _ _ ?_) ?_
  · show eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq .Accepting .Accepting ⦃ _ ⦄
    rw [kind_eq_spec, spec_ok]
    simp
  intro b hb
  have hb' : b = false := by simpa using hb
  subst hb'
  simp only [massert, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
  obtain ⟨kt, hkt, hke, hkw⟩ := keyTable_new_ok
  rw [hkt, bind_ok]
  refine spec_bind (with_call (canonical_of_allocationsLF hwe (hens π) hM hp hA)) ?_
  rintro ⟨c0, W1, heap1⟩ ⟨canonCall,ps1, T1, π0, hst, hc0, hd0, hcanon0, hfin0,launch,id,-,first⟩
  dsimp only at hst hc0 hd0
  have hr1 := hroom T1 hst.state.run
  refine spec_bind (with_call (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) c0 (by simp; omega))) ?_
  rintro st ⟨push,hstv⟩
  have hstv' : st.val = [c0] := by simpa using hstv
  have hM1 := hst.stateL
  have hLI : LIL nodes Λ ctx w A G Stk m D W1 heap1 ps1 T1 c0.val W1 heap1 kt
      (alloc.vec.Vec.new eval.query.machine.KeySet) (alloc.vec.Vec.new Bool) st ps1 T1 := by
    refine ⟨MStepL.refl hM1, ⟨hkw, fun a b c k hk => ?_⟩, fun c hc => ?_,
      (fun c hc => by
        rw [hstv'] at hc
        rw [List.mem_singleton.mp hc]
        exact ⟨hcanon0, hfin0⟩), fun c hc => ?_,
      fun c hc => ?_, Or.inr ⟨c0, by simp [hstv'], rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [keyGet_nil hke] at hk
      cases hk
    · rw [hstv'] at hc
      rw [List.mem_singleton.mp hc]
      exact ⟨π, π0, hc0, P.mono T T1 π hst.tpre hS, hd0⟩
    · exact absurd (keyGet_nil hke c 0 0) hc
    · simp at hc
    · intro q h1 h2
      rw [hstv'] at h2
      simp at h2
      omega
    · simp
    · simp [hke]
    · simp
  refine spec_bind (with_call (must_loop_specL hwe hc hens hcan P hDT hroom hKm strict
    (d := (4 * D.card + 2 - pot D ps1 kt [] st.val, st.val.length))
    ⟨W1, heap1, kt, _, _, st, ps1, T1, rfl, hLI, .refl _ _, by simp [CacheKeys], rfl⟩)) ?_
  rintro z ⟨loopCall,turns,Wf, heapf, kt', sets', wt', psf, Tf, rfl, hstf, hmsf, hkf⟩
  simp only [tup]
  have hMf := hstf.stateL
  have hpf : PlaceRep nodes heapf place π :=
    placeRep_mono (nodesMono_refl nodes) (heapExtends_trans hst.ext hstf.ext) hp
  have hAf : Ask Tf π := hAm T Tf π (hst.tpre.trans hstf.tpre) hA
  refine spec_bind (with_call (musts_get_specL (W := Wf) hwe (hens π) hMf hmsf hpf hAf)) ?_
  rintro ⟨r2, W2, heap3⟩ ⟨getCall,ps', T', π', hst', last, hd', hms', hok, herr⟩
  dsimp only at hst' hd' hms' hok herr
  have hset : mustSet w A π = mustSet w A π' :=
    hcan T' π π' hst'.state.run (hAm Tf T' π hst'.tpre hAf) hd'
  cases r2 with
  | Ok ks =>
    have hks := hok ks rfl
    rw [← hset] at hks
    have run : MustRun (MustAt nodes Λ ctx w A G Stk m D) PrivateKeep Recorded W heap place ks W2 heap3 :=
      ⟨kt,c0,W1,heap1,st,Wf,heapf,kt',sets',wt',hkt,canonCall,launch,⟨id,first⟩,push,
        loopCall,turns,getCall,hst'.trail,last⟩
    cases ks with
    | All =>
      show (ok (eval.query.machine.MustKeys.All, W2, heap3) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      exact ⟨⟨ps', T', hst'.stateL⟩, .All, rfl, hks, run⟩
    | Keys s =>
      show (ok (eval.query.machine.MustKeys.Keys s.items, W2, heap3) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      exact ⟨⟨ps', T', hst'.stateL⟩, .Keys s, rfl, hks, run⟩
  | Err x =>
    exfalso
    obtain ⟨c, -, hc, hkc, -⟩ := herr x rfl
    have hpre : ps1 <+: ps' := hstf.pre.trans hst'.pre
    have hc0' : ps'[c0.val]? = some π0 := by
      obtain ⟨t, rfl⟩ := hpre
      exact getElem?_append_of hc0
    have hd0' : Done w T' π π0 := done_prefix (hstf.tpre.trans hst'.tpre) hd0
    have he : π0 = π' := done_unique hd0' hd'
    subst he
    have hnd := hst'.state.rep.table.2.1
    have hcc : c0.val = c.val := (List.Nodup.getElem?_inj
      (List.getElem?_eq_some_iff.mp hc0').1 hnd).mp (hc0'.trans hc.symm)
    rw [← hcc] at hkc
    exact hkf hkc

end Lemma.Link.QueryMust
