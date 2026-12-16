module
public import Proofs.Query.QueryAStepEwTree
public import Proofs.Query.QueryAStepOther

/-! Fixed-list elementwise searches. The scan interns three cells per position.
Every visit can spend sixteen step cells and five witness cells. Only the
last visit can materialize the reads and result. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
  Lemma.Ir.Demand Lemma.Link.QuerySearch Lemma.Link.QueryLists Lemma.Link.HeapSpec

noncomputable def ewEnv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (w : World)
    (R : Place → ARec) (gs : List Place) (Φ : Ir.Frame) (x l : Expr)
    (ρ : eval.outcome.Place) (vI : Usize) (v : Value) (n : Nat) : LoopEnv :=
  { foldEnv ctx heap w R gs ⟨Φ,x⟩ [] (16 + 4 * (n + 1)) with
    fixedR := [{ place := ρ, outcome := .Val vI }], fixedL := ewF ⟨Φ,l⟩ v,
    Cr := n + 1, B := 1 }

/-- The scan and search together cost `3n + 25(n+1)`. The common body term
in `dxOf` already pays `4n + 3`, leaving `24n + 22` for these operators. -/
noncomputable def ewDb (w : World) (π : Place) : Nat :=
  match π.expr.bodyOp? with
  | some (l,_) => 24 * pinLen w ⟨π.frame,l⟩ + 22
  | none => 0

variable {w : World} {A : Annotations} {LL : Limits} {Φ : Ir.Frame} {x l e : Expr}
  {v : Value} {ts : List Ir.Thunk} {R : Place → ARec} {gs : List Place}
  {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
  {limit : Usize} {rr : eval.query.astep.ReadReps} {p : eval.outcome.Place}
  {Cr Cost : Place → Nat} {N : Nat}

theorem ew_dx (hx : EwX x l e) :
    dxOf w Cr Cost (ewDb w) ⟨Φ,x⟩ = 28 * pinLen w ⟨Φ,l⟩ + 25 := by
  rcases hx with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl <;> simp [dxOf,ewDb,Expr.bodyOp?] <;> omega

/-- The fixed-list search follows from admission and the machine width.
The temporary uniform bound is retained for every step and witness. -/
theorem ew_loop (hplan : w.ctx.prog.queryRoom A N ≤ Room.roomCap)
    (hmax : Usize.max = 2 ^ 64 - 1) :
    EwLoopPrem ctx w A N (dxOf w Cr Cost (ewDb w)) := by
  intro LL heap depths limit rr gs R p Φ x l e more hx hre E dem hp hb hmore lI _ vI v ts val hv pin
  have good := OutcomeReach.reached_good hre
  have dx := ew_dx (w := w) (Φ := Φ) (Cr := Cr) (Cost := Cost) hx
  have le := le_pinLen pin hv
  let a := atOf ctx {ctx,reps := rr,limit} p lI
  let L := ewEnv ctx heap w R gs Φ x l a.rho vI v ts.length
  let Lim := heap.cells.val.length + 3 * ts.length + L.T * (L.Cost + 5)
  refine ⟨L,Lim,25 * (ts.length+1),rfl,rfl,rfl,rfl,rfl,ew_result E.H hx good,
    rfl,rfl,rfl,rfl,rfl,?_,E.H,E.hg,good,by omega,by omega⟩
  intro run
  have may := (pin _).mpr rfl
  have total := searchTotal_ew E.H (m := .values) (by decide) hx may hv E.hA E.hg good
  have one : ∀ fs q ws, Reach L.K fs → L.K fs = .branch q ws → ws.length ≤ 1 :=
    fun _ _ _ hr k => ew_unary E hx hv total run hr k
  have nodes : L.T ≤ ts.length + 1 := ew_nodes E hx hv total run
  have given := ew_given E.hW hx pin hv E.hrr.1.2.1 dem
  have h55 : ledgerB w A N ≤ 2 ^ 55 := QueryLists.room_cells hplan
  have lr : Lists.ListRoom heap := .of_room (by unfold HeapRoom; omega) E.hcs
  have small : ts.length ≤ 2 ^ 30 := lr.asList_len val hv
  have cost : L.Cost = 16 + 4 * (ts.length + 1) := rfl
  have tmp : Lim + 2 ^ 45 ≤ Usize.max := by
    have := Nat.mul_le_mul (show L.T ≤ 2^30 + 1 by omega)
      (show L.Cost + 5 ≤ 16 + 4 * (2^30 + 1) + 5 by omega)
    unfold Lim
    omega
  have room : LoopRoom L Lim rr := {
    lim := by
      change heap.cells.val.length + L.T * (L.Cost + 5) + unheld L.nodes heap [] ≤ Lim
      rw [unheld_nil]
      unfold Lim
      omega
    lim8 := by omega
    rep := by omega
    reads := Or.inr ⟨doneDom_stepRes rfl,by change 1 + gs.length + (ts.length+1) + 2 ≤ _; omega⟩
    fixed := by change 1 + gs.length + 2 ≤ _; omega
    repLen := fun r mem => by
      obtain ⟨ρ,-,rep⟩ := QuerySearch.forall₂_mem_left E.hrr.2 mem
      have := repLen_le rep
      omega }
  have zero : suppliedCost w.ctx ⟨Φ,x⟩ + shapeCost ⟨Φ,x⟩ = 0 := by
    rcases hx with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | rfl <;> rfl
  have typed (fs) (hr : Reach L.K fs) :
      TS.MemoTyW w.ctx.prog A (Memo.ofEntries (nodeEntries L.fixedL fs)) :=
    TS.memoTyW_of_outAll (ew_typed E.H (m := .values) (by decide) may hv E.hA E.hg hr)
  have body : ∀ fs heap' memo, Reach L.K fs → HeapExtends heap heap' → WfHeap L.nodes heap' →
      CellsSmall heap' → heap'.cells.val.length ≤ Lim →
      MemoEntriesRep L.nodes heap' memo (nodeEntries L.fixedL fs) →
      ((nodeEntries L.fixedL fs).map (·.place)).Nodup →
      Lists.StepBody L.nodes w.ctx (nodeEntries L.fixedL fs) ⟨Φ,x⟩
        (eval.steps.step ctx heap' memo p 0#usize) heap' := by
    intro fs heap' memo hr ext hw hcs hlen hm nd
    exact ew_body E.H hx good
      ⟨Machine.ctxRep_mono ext E.hWf E.hC,Machine.wfCtx_mono ext hw E.hWf,.of_representable E.hR,E.hδ,
        E.hann ▸ E.H.setup,hm,ew_memo pin E.hA hr nd,.inl (by unfold HeapRoom; omega),hcs⟩
      (Lists.placeMono ext hp) (typed fs hr)
  have done (fs rs o) (hr : Reach L.K fs)
      (hs : L.S (nodeEntries L.fixedL fs) = .done rs o) :
      rs.dedup.length = ts.length + 1 ∧ o.listLen ≤ ts.length := by
    obtain ⟨M,ext,step,_,fm⟩ := stepRes_done (c := w.ctx) (π := ⟨Φ,x⟩) hs
    have fixed : Memo.ofEntries (nodeEntries L.fixedL fs) ⟨Φ,l⟩ = some (.val v) :=
      ofEntries_append_some (es := ewF ⟨Φ,l⟩ v) (by simp [ofEntries_ewF])
    refine ew_done_cost E.H hx good hv (typed fs hr) fixed (Step.congr step ?_)
    intro r mem
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp (firstMissing_none fm r mem)
    rw [hu,ext r u hu]
  have node : NodeOk L ctx p Lim := by
    refine nodeOk_of_body (π := ⟨Φ,x⟩) rfl total body ?_ ?_
    · intro fs rs o hr hs
      have := done fs rs o hr hs
      change 16 + 4 * max rs.dedup.length o.listLen + suppliedCost w.ctx ⟨Φ,x⟩ + shapeCost ⟨Φ,x⟩ ≤ _
      omega
    · change 16 + suppliedCost w.ctx ⟨Φ,x⟩ + shapeCost ⟨Φ,x⟩ ≤ _
      omega
  refine ⟨{ nodes := rfl, wfe := E.hn, raise := ⟨E.hC.1,E.hWf.1,E.hδ,E.hWf.2.2.2.2⟩,
            modeEq := rfl, values := ?_, repsRep := E.hrr, lim := E.hlimit, wit := one,
            reads := ?_, room := room, node := node },le_rfl,by omega,?_⟩
  · intro _ fs q hr need _ b eq
    have nt := fold_notTop run.2.2.1 q (ew_need hx hv total hr need).1
    change (R q).rep = .top b at eq
    rw [eq] at nt
    cases nt
  · intro fs rs o hr k
    exact (done fs rs o hr (kindOf_done k)).1.le
  · intro heap1 ext hlen
    refine ⟨ewPaid L.T ts.length,ew_charge (scan := 3 * ts.length) cost rfl one le_rfl node zero body heap1 ext hlen,?_⟩
    simp only [ewPaid,unaryPaid,le_refl,↓reduceIte]
    omega

end Lemma.Link.QueryAStep
