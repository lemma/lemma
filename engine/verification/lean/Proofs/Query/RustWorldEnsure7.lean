module
public import Proofs.Query.RustWorldEnsure6

/-! Part C9a of goal 5, the end: **`World::ensure` finishes the place asked for.**

From a world of the model whose places waiting are higher than the entry `π` and whose places
wanted are none, `ensure` gives the id of `π`, finished, in a world of the model (so its record is
exact, `WorldRep.finished`); it keeps the finished places, the decisions and the places waiting,
and leaves no place wanted. It terminates by the measure `emeas` (`Lex3`), and its room is
`(ensH gc)^[ensN |D|]` of the load, where `D` holds every place that may be on the stack. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

variable {w : World} {A : Annotations} {L : Limits}

/-- Flags that wait exactly where `Y` waits, and are `k` longer, are `Y` padded with `false`. -/
theorem waiting_pad_of_iff {X Y : List Bool} {k : Nat} (hlen : X.length = Y.length + k)
    (h : ∀ i : Nat, X[i]? = some true ↔ Y[i]? = some true) : X = Y ++ List.replicate k false := by
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < Y.length
  · rw [List.getElem?_append_left hi]
    have hx : i < X.length := by omega
    rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hi]
    have := h i
    rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hi] at this
    cases hX : X[i] <;> cases hY : Y[i] <;> simp_all
  · rw [List.getElem?_append_right (by omega)]
    by_cases hx : i < X.length
    · rw [List.getElem?_eq_getElem hx, List.getElem?_replicate]
      have := h i
      rw [List.getElem?_eq_getElem hx, List.getElem?_eq_none (by omega)] at this
      simp only [ite_eq_left (show i - Y.length < k by omega)]
      cases hX : X[i] <;> simp_all
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

section Ensure

variable {nodes : List ir.program.Node} {wid : Bool} {gc : Nat → Nat} {G : List Key → Prop}
  {Ask : List Key → Place → Prop} {D : Finset Place} {π : Place} {W0 : eval.query.world.World}
  {heap1 : eval.heap.Heap} {ps1 : List Place} {T1 : List Key} {a0 Q0 : Nat} {id0 : Usize}

/-- **The loop of `ensure`**, from the invariant. -/
theorem ensure_loop_spec (hn : WfExprs nodes) (E : Demand.Env w A L) (hgc : Monotone gc)
    (h64 : Usize.max = 2 ^ 64 - 1)
    (hC : ComputeSpec nodes W0.ctx w A wid gc G (CompP w A Ask π))
    (hwalk : WalkSpec nodes W0.ctx w wid ensG) (hsite : SiteSpec nodes W0.ctx w)
    (hAskP : ∀ T T' σ, T <+: T' → Ask T σ → Ask T' σ) (hS : AskSteps w A G Ask)
    (hD : ∀ T σ, G T → OnStack w Ask T σ → σ ∈ D)
    (hM : ∀ T ρ, G T → Ask T ρ →
      ∃ H : List Key → Prop, CanonModel w wid H ρ ∧ H T ∧ ∀ T', H T' → G T')
    (hroom : (ensH gc)^[ensN D.card] Q0 + 3 ≤ Usize.max)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {stack : alloc.vec.Vec Usize}
    {m : Nat × Nat × Nat}
    (hx : EnsInv nodes w A wid G Ask D π (loadRm gc Q0) W0 heap1 ps1 T1 a0 id0 (W, heap, stack) m) :
    eval.query.world.World.ensure_loop0 W heap stack ⦃ z =>
      ∃ (W' : eval.query.world.World) (heap' : eval.heap.Heap) (ps : List Place)
          (T : List Key) (aw : Nat → Nat) (e : Nat), z = tup W' heap' ∧
          EInv nodes w A wid G Ask D π (loadRm gc Q0) W0 heap1 ps1 T1 a0 W' heap' [] ps T aw e ∧
          W'.finished.val[id0.val]? = some true ⦄ := by
  unfold eval.query.world.World.ensure_loop0
  refine loop_ghost lex3_wf (EnsInv nodes w A wid G Ask D π (loadRm gc Q0) W0 heap1 ps1 T1 a0 id0) _ _
    (fun x d hx => ?_) m (W, heap, stack) hx
  obtain ⟨W, heap, stack⟩ := x
  dsimp only
  refine spec_mono (ensure_body_spec hn E hgc h64 hC hwalk hsite hAskP hS hD hM hroom hx) ?_
  intro y hy
  cases y <;> exact hy

/-- **`World::ensure` finishes the place asked for**: the id of `π`, finished in a world of the
model (its record exact), with the finished places, decisions and places waiting kept, no place
wanted, the records of the finished places kept, and the load, roots met and table `reached`
within `(ensH gc)^[ensN |D|]` of the start. -/
theorem ensure_spec (hn : WfExprs nodes) (E : Demand.Env w A L) (hgc : Monotone gc)
    (h64 : Usize.max = 2 ^ 64 - 1)
    (hC : ComputeSpec nodes W0.ctx w A wid gc G (CompP w A Ask π))
    (hwalk : WalkSpec nodes W0.ctx w wid ensG) (hsite : SiteSpec nodes W0.ctx w)
    (hAskP : ∀ T T' σ, T <+: T' → Ask T σ → Ask T' σ) (hS : AskSteps w A G Ask)
    (hD : ∀ T σ, G T → OnStack w Ask T σ → σ ∈ D)
    (hM : ∀ T ρ, G T → Ask T ρ →
      ∃ H : List Key → Prop, CanonModel w wid H ρ ∧ H T ∧ ∀ T', H T' → G T')
    {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key} (hw : WfHeap nodes heap0)
    (hcs : CellsSmall heap0)
    (h : WorldRep nodes heap0 W0 w wid ps0 T0) (hreq : RequestRep heap0 W0.ctx.request w.ctx.req)
    (hG : G T0) {p : eval.outcome.Place} (hp : PlaceRep nodes heap0 p π) (hAsk : Ask T0 π)
    (hwait : ∀ (i : Nat) (σ : Place), W0.waiting.val[i]? = some true → ps0[i]? = some σ →
      ν w A π < ν w A σ)
    (hwant : W0.wanted.val = [])
    (hroom : (ensH gc)^[ensN D.card] (load W0 heap0 ps0 + 2 + T0.length +
      W0.reached.entries.val.length) + 3 ≤ Usize.max) :
    eval.query.world.World.ensure W0 heap0 p ⦃ r =>
      HeapExtends heap0 r.2.2 ∧ WfHeap nodes r.2.2 ∧ CellsSmall r.2.2 ∧ r.2.1.ctx = W0.ctx ∧
      KeepsW W0 r.2.1 ∧ RecKeep W0 r.2.1 ∧ r.2.1.wanted.val = [] ∧
      ∃ ps T, ps0 <+: ps ∧ T0 <+: T ∧ G T ∧ WorldRep nodes r.2.2 r.2.1 w wid ps T ∧
        ps[r.1.val]? = some π ∧ r.2.1.finished.val[r.1.val]? = some true ∧
        load r.2.1 r.2.2 ps + T.length + r.2.1.reached.entries.val.length ≤
          (ensH gc)^[ensN D.card] (load W0 heap0 ps0 + 2 + T0.length +
            W0.reached.entries.val.length) ⦄ := by
  set Q0 := load W0 heap0 ps0 + 2 + T0.length + W0.reached.entries.val.length with hQ0
  have hQ := le_iterate (grows_ensH hgc) (ensN D.card) Q0
  have hl0 : ps0.length ≤ load W0 heap0 ps0 := by unfold load; omega
  unfold eval.query.world.World.ensure
  step with world_id_spec hn hw h hp (by omega) as ⟨id0, W1, ps1, hps1, hid, h1, hpad, hpre⟩
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) id0 (by simp; omega) as ⟨stk, hstk⟩
  have hstk' : stk.val = [id0] := by rw [hstk]; rfl
  -- the world after `id`
  have hrk1 := (keepsR_padded hpad).2.1
  obtain ⟨t1, c1, s1, f1, wt1, a1, rfl, hc1, -, hf1, hwt1, -⟩ := hpad
  set W1 : eval.query.world.World :=
    { W0 with table := t1, canon := c1, swaps := s1, finished := f1, waiting := wt1, asked := a1 }
    with hW1
  have hps1l : ps1.length ≤ ps0.length + 1 := by
    rcases hps1 with e' | ⟨-, e'⟩ <;> subst e' <;> simp
  have hnours : ∀ i : Nat, ¬ Ours W0 W1 i := by
    rintro i ⟨h1i, h2i⟩
    change wt1.val[i]? = some true at h1i
    rw [hwt1] at h1i
    by_cases hil : i < W0.waiting.val.length
    · rw [List.getElem?_append_left hil] at h1i
      exact h2i h1i
    · rw [List.getElem?_append_right (by omega)] at h1i
      simp [List.getElem?_replicate] at h1i
  have hfin1 : ∀ i : Nat, W0.finished.val[i]? = some true → W1.finished.val[i]? = some true :=
    fun i hi => fin_of_pad hf1 i hi
  have hcan1 : ∀ (i : Nat) (j : Usize), W0.canon.val[i]? = some (some j) →
      W1.canon.val[i]? = some (some j) := fun i j hi => by
    change c1.val[i]? = _
    rw [hc1]
    exact getElem?_of_prefix (List.prefix_append _ _) hi
  have hout1 : ∀ i : Nat, W0.waiting.val[i]? = some true → W1.waiting.val[i]? = some true :=
    fun i hi => fin_of_pad hwt1 i hi
  have hload1 : load W1 heap0 ps1 + [id0].length + T0.length + W1.reached.entries.val.length ≤
      (ensH gc)^[0] Q0 := by
    show load W1 heap0 ps1 + 1 + T0.length + W0.reached.entries.val.length ≤ Q0
    have e1 : load W1 heap0 ps1 = load W0 heap0 ps0 + (ps1.length - ps0.length) := by
      unfold load
      show _ + _ + W0.renamer.memo.entries.val.length + _ = _
      have := hpre.length_le
      omega
    omega
  have I0 : EInv nodes w A wid G Ask D π (loadRm gc Q0) W0 heap0 ps1 T0 (unfinCount D W1 ps1) W1 heap0
      [id0] ps1 T0 (fun _ => 0) 0 :=
    ⟨heapExtends_refl heap0, hw, hcs, rfl, hreq, hfin1, hcan1, hout1,
      by rw [h.waitingLen]; exact hpre.length_le, hwant, List.prefix_refl _, List.prefix_refl _, hG,
      h1, fun u hu => by
        rw [List.mem_singleton] at hu
        subst hu
        exact ⟨π, hid, le_rfl, Or.inl hAsk⟩,
      fun i hi => absurd hi (hnours i), outerHigh_mono (by rw [h.waitingLen]) hpre hwait,
      fun i hi => absurd hi (hnours i), le_rfl, unfinCount_le D W1 ps1, Nat.zero_le _, hload1,
      fun k hk v hwk => by
        exfalso
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        have hwk' : W1.waiting.val[id0.val]? = some true := hwk
        have hw0 : W0.waiting.val[id0.val]? = some true := by
          by_contra hno
          exact hnours _ ⟨hwk', hno⟩
        exact lt_irrefl _ (outerHigh_mono (by rw [h.waitingLen]) hpre hwait _ _ hw0 hid),
      hrk1, List.nodup_singleton _, fun _ _ h hr => absurd (List.cons.inj h).2.symm hr⟩
  step with ensure_loop_spec (heap1 := heap0) (ps1 := ps1) (T1 := T0) (a0 := unfinCount D W1 ps1)
    (Q0 := Q0) (id0 := id0) hn E hgc h64 hC hwalk hsite hAskP hS hD hM hroom
    (W := W1) (heap := heap0) (stack := stk)
    ⟨[id0], ps1, T0, fun _ => 0, 0, hstk', I0, Or.inl rfl, rfl⟩ as
    ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20,
      y21, y22, Wf, heapf, psf, Tf, awf, ef, hz, J, hfinf⟩
  simp only [tup, Prod.mk.injEq] at hz
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩ := hz
  -- no place waits for this `ensure` at the end
  have hiff : ∀ i : Nat, Wf.waiting.val[i]? = some true ↔ W0.waiting.val[i]? = some true := by
    intro i
    constructor
    · intro hi
      by_contra hno
      obtain ⟨p', hp', -⟩ := J.ord i ⟨hi, hno⟩
      simp at hp'
    · exact J.outer i
  have hwpad : Wf.waiting.val = W0.waiting.val ++ List.replicate (psf.length - ps0.length) false :=
    waiting_pad_of_iff (by
      rw [J.rep.waitingLen, h.waitingLen]
      have := (hpre.trans J.psPre).length_le
      omega) hiff
  have heLe : ef ≤ ensN D.card := by
    have hE : ef ≤ (D.card + 1) * (unfinCount D W1 ps1 - unfinCount D Wf psf) +
        (fresh W0 Wf psf awf (unfinCount D Wf psf)).card := J.eLe
    have hf : (fresh W0 Wf psf awf (unfinCount D Wf psf)).card ≤ D.card := fresh_le hD J _
    have hc : unfinCount D Wf psf ≤ unfinCount D W1 ps1 := J.cntLe
    have ha : unfinCount D W1 ps1 ≤ D.card := J.a0Le
    have h1 : (D.card + 1) * (unfinCount D W1 ps1 - unfinCount D Wf psf) ≤ (D.card + 1) * D.card :=
      Nat.mul_le_mul_left _ (by omega)
    unfold ensN
    omega
  have hJL : load Wf y22 psf + ([] : List Usize).length + Tf.length +
      Wf.reached.entries.val.length ≤ (ensH gc)^[ef] Q0 := J.room
  have hmono : (ensH gc)^[ef] Q0 ≤ (ensH gc)^[ensN D.card] Q0 :=
    iterate_le_iterate (grows_ensH hgc) heLe Q0
  have hkeep : KeepsW W0 Wf := by
    unfold KeepsW Keeps
    exact ⟨J.fin, J.canon, ⟨psf.length - ps0.length, hwpad⟩, rfl⟩
  refine ⟨J.ext, J.wf, J.cs, J.ctx, hkeep, J.recs, J.wanted, psf, Tf,
    hpre.trans J.psPre, J.TPre, J.good, J.rep, getElem?_of_prefix J.psPre hid, hfinf, ?_⟩
  simp only [List.length_nil] at hJL
  show load Wf y22 psf + Tf.length + Wf.reached.entries.val.length ≤ _
  omega

end Ensure

end Lemma.Link.QueryWorld
