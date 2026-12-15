module
public import Proofs.Steps.GivenStep
public import Proofs.Steps.GrowRaise
public import Proofs.Steps.GrowCells

/-! sl-run-15: the cells the rule of `given` adds, relative to the objects it interns
(`StepRefinesGrow.given`, `flat = 7`).

`step_given` (eval/given.rs) forces the thunk of an argument (no cell); otherwise it interns the key
of the member (`path_push`), and then either passes to the fallback (no cell), raises `present`
(at most 3 cells), or reads the supplied value (`reads_top`). A reading interns the objects of
`reqObjs` and the raises of the frame of the `given` (`givenRaises`): `shape` of the type of the
member (`wrong`, `read_factor`), `withinExactLimit mul` (`reads_ratio`, `supplied_out`) and
`withinExactLimit pow` (`supplied_out`). These are 7 objects, so a reading that adds no cell
besides `reqObjs ++ givenRaises` adds at most 7 besides `reqObjs` (`grow_flat_of_append`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine Classical
open Lemma.Link.RoomLedger (SObj ObjRep)
open Lemma.Link.RoomCount (reqObjs supObjs ReadAt)

/-- **`reads_top` adds no cell besides the objects of the reading and its raises**: the
hypotheses of `Helper.readsTop`, at the instance of the frame and the type `T` of the member, with
the key of the member (which `rows_list` pushes again), the objects of `supObjs` at the key and the
raises of the frame. -/
def GrowHelper.readsTop : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx) (L : Limits)
    (memo : eval.outcome.Memo) (es : List Entry) (s : eval.given.Sup) (id : Usize) (Φ : Frame)
    (l : Nat) (T : Ty) (rv : ReqVal),
    StepEnvCore ctx heap c L memo es → PendingOk c (Memo.ofEntries es) → SizeNodes ctx c →
    (∃ (D : Definition) (m : MemberDecl), c.prog.definitions[Φ.instance.definition]? = some D ∧
      D.member l = some m ∧ m.ty = T) →
    SupRep ctx.program.exprs.nodes.val heap s Φ Φ.instance l T →
    ReqValRep ctx.request.values.val heap id.val rv → GvDimTy T →
    rv.cost + 64 ≤ 2 ^ 32 → rv.Named →
    heap.cells.val.length + rv.cost + 8 < Usize.max → CellsSmall heap →
    ReadsGrow ctx.program.exprs.nodes.val heap
      (SObj.key (Φ.instance.path ++ [.label l]) ::
        (supObjs c (Memo.ofEntries es) ⟨Φ, l, T⟩ T (Φ.instance.path ++ [.label l]) rv ++
          givenRaises c Φ T))
      (eval.given.reads_top ctx heap memo s id 0#usize)

/-- The continuation of a bind whose first step is known. -/
theorem gv_bind_ok_inv {α β : Type} {m : Result α} {x : α} {k : α → Result β} {r : β}
    (hm : m = ok x) (h : Std.bind m k = ok r) : k x = ok r := by
  rw [hm] at h; simpa using h

theorem gv_step_given_grow (hRaise : GvRaise) (hTopG : GrowHelper.readsTop)
    (hCopy : GvCopyTy)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {Φ : Frame}
    {l : Nat} {fb : Option Expr} {lU : Usize} {fbU : Option Usize}
    (hE : StepEnvCore ctx heap c L memo es) (hPd : PendingOk c (Memo.ofEntries es))
    (hRm : GvHeapRoom heap c) (hcs : CellsSmall heap)
    (hΦ : FrameRep ctx.program.exprs.nodes.val heap place.frame.val Φ)
    (hl : NatRep lU l) {st : eval.outcome.Stepped} {heap' : eval.heap.Heap}
    (hrun : eval.given.step_given ctx heap memo place lU fbU 0#usize = .ok (st, heap'))
    (S : List SObj)
    (hS : ∀ x ∈ GrowObjs.given c (Memo.ofEntries es) ⟨Φ, .given l fb⟩, x ∈ S) :
    Grow ctx.program.exprs.nodes.val S 7 heap heap' := by
  have hE' := hE
  obtain ⟨⟨hP, hAnn, hReq⟩, ⟨hWP, hWA, hWH, hWR, hT⟩, hRepr, hδ, hSet, hMemo, hAns⟩ := hE
  have hI : GvInternAt ctx.program.exprs.nodes.val := gvInternAt_of hWP.1
  unfold eval.given.step_given at hrun
  obtain ⟨inst, hinstEq, hinst⟩ := gv_spec_ok (gv_frame_instance hΦ)
  rw [hinstEq] at hrun
  simp only [bind_ok] at hrun
  obtain ⟨o, hoEq, ho⟩ := gv_spec_ok (gv_instance_argument hinst lU)
  rw [hoEq] at hrun
  simp only [bind_ok] at hrun
  cases o with
  | some tid =>
    dsimp only at hrun
    obtain ⟨T, -, hT⟩ := ho
    obtain ⟨f, hfEq, -⟩ := gv_spec_ok (gv_force hWH hWP.1 hMemo hAns.1 hT)
    rw [hfEq] at hrun
    simp only [bind_ok] at hrun
    cases f with
    | Got rt o1 =>
      exact grow_of_same (congrArg Prod.snd (s1_ok_inj hrun)).symm
    | Need p =>
      exact grow_of_same (congrArg Prod.snd (s1_ok_inj hrun)).symm
  | none =>
    dsimp only at hrun
    have harg0 : Φ.instance.argument l = none := by rw [← hl.1]; exact ho
    obtain ⟨base, hbaseEq, hbase⟩ := gv_spec_ok (gv_instance_path hinst)
    rw [hbaseEq] at hrun
    simp only [bind_ok] at hrun
    have h40 : (2 : Nat) ^ 40 = 1099511627776 := by norm_num
    have h32 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
    have hroom := hRm.1
    rw [h40] at hroom
    have hr1 : heap.cells.val.length + 2 ≤ Usize.max := by omega
    obtain ⟨key, heap1, hpp, hext1, hlen1, hcs1, hwf1, hkey, -⟩ :=
      gv_path_push_small hI hWH hr1 hbase
        (show SegRep (eval.heap.Seg.Label lU) (Segment.label l) from hl) hcs
    rw [hpp] at hrun
    simp only [bind_ok] at hrun
    have hreq1 := gv_requestRep_ext hext1 hReq
    have hlk := given_request_lookup hwf1 hreq1 hkey
    obtain ⟨o1, hlkEq, hlk'⟩ := gv_spec_ok hlk
    replace hrun := gv_bind_ok_inv hlkEq hrun
    have hMemo1 := gv_memoRep_ext hext1 hMemo
    have hΦ1 : FrameRep ctx.program.exprs.nodes.val heap1 place.frame.val Φ :=
      Lists.frameMono hext1 hΦ
    cases o1 with
    | none =>
      dsimp only at hrun
      cases fbU with
      | none =>
        obtain ⟨o2, heap2, hraise, hext2, hlen2, -, -, -⟩ :=
          hRaise ctx heap1 c place.frame Φ .Present .present ⟨hP, hWP, hwf1, hδ, hT⟩ hΦ1 trivial
            (by simp [HeapSpec.ReqSmall, HeapSpec.reqValueLens]) (by omega) hcs1
        dsimp only at hrun
        rw [hraise] at hrun
        simp only [bind_ok] at hrun
        have hr2 := congrArg Prod.snd (s1_ok_inj hrun)
        simp only at hr2
        subst hr2
        exact grow_of_len (HeapSpec.heapExtends_trans hext1 hext2) (by omega)
      | some e =>
        dsimp only at hrun
        have hr2 := gv_bind_keep hrun
        simp only at hr2
        subst hr2
        exact grow_of_len hext1 (by omega)
    | some v =>
      dsimp only at hrun
      obtain ⟨rv, hreqrv, hrvrep⟩ : ∃ x, c.req (Φ.instance.path ++ [.label l]) = some x ∧
          ReqValRep ctx.request.values.val heap1 v.val x := by
        rcases hlk' with ⟨h, _⟩ | ⟨v', x, h, hrv, hx⟩
        · simp at h
        · obtain rfl := Option.some.inj h; exact ⟨x, hx, hrv⟩
      have hinst1 := gv_instanceRep_ext hext1 hinst
      obtain ⟨d, hdEq, hd⟩ := gv_spec_ok (gv_instance_definition hinst1)
      rw [hdEq] at hrun
      simp only [bind_ok] at hrun
      obtain ⟨o2, hmEq, hm⟩ := gv_spec_ok (given_member hP hT d lU)
      rw [hmEq] at hrun
      simp only [bind_ok] at hrun
      have e1 : d.val = Φ.instance.definition := hd.1
      have e2 : lU.val = l := hl.1
      cases o2 with
      | none => simp at hrun
      | some mm =>
        dsimp only at hrun
        obtain ⟨D, md, hD, hmmd, hmr⟩ : ∃ (D : Definition) (md : MemberDecl),
            c.prog.definitions[Φ.instance.definition]? = some D ∧ D.member l = some md ∧
            MemberRep ctx.program.exprs.nodes.val mm md := by
          rw [e1, e2] at hm
          cases hdef : c.prog.definitions[Φ.instance.definition]? with
          | none => simp [hdef] at hm
          | some D =>
            cases hmem : D.member l with
            | none => simp [hdef, hmem] at hm
            | some md =>
              simp only [hdef, hmem] at hm
              obtain ⟨m', hm', hmr⟩ := hm
              obtain rfl := Option.some.inj hm'
              exact ⟨D, md, rfl, hmem, hmr⟩
        rw [hCopy mm.ty] at hrun
        simp only [bind_ok] at hrun
        have hsup : SupRep ctx.program.exprs.nodes.val heap1
            { frame := place.frame, «instance» := inst, definition := d, label := lU, ty := mm.ty }
            Φ Φ.instance l md.ty := ⟨hΦ1, hinst1, rfl, hd, hl, hmr.2.1⟩
        have hE1 := gv_stepEnv_ext hE' hext1 hwf1
        have hroomT : heap1.cells.val.length + rv.cost + 8 < Usize.max := by
          have := hRm.2.1 _ _ hreqrv
          rw [h32] at this
          omega
        have hobjs : GrowObjs.given c (Memo.ofEntries es) ⟨Φ, .given l fb⟩ =
            SObj.key (Φ.instance.path ++ [.label l]) ::
              supObjs c (Memo.ofEntries es) ⟨Φ, l, md.ty⟩ md.ty (Φ.instance.path ++ [.label l]) rv := by
          simp [GrowObjs.given, harg0, hD, hmmd, reqObjs, hreqrv]
        rw [hobjs] at hS
        -- the key: interned once, an object of `S`
        have g1 : Grow ctx.program.exprs.nodes.val S 0 heap heap1 := by
          obtain ⟨id', heap1', hpp', hext', -, hkey', hheld⟩ :=
            path_push_held hI hWH hr1 hbase
              (show SegRep (eval.heap.Seg.Label lU) (Segment.label l) from hl)
              (hS _ List.mem_cons_self)
          rw [hpp] at hpp'
          have e3 := congrArg Prod.snd (s1_ok_inj hpp')
          simp only at e3
          subst e3
          unfold Grow; omega
        have g2 := hTopG ctx heap1 c L memo es _ v Φ l md.ty rv hE1 hPd
          (sizeNodes_of_program hP) ⟨D, md, hD, hmmd, rfl⟩ hsup hrvrep
          (gv_dimTy_of_wf ((hSet.planned.haccepted.htyped.2.2 _ D hD).2.1 md
            (List.mem_of_find?_eq_some hmmd)).1) (hRm.2.1 _ _ hreqrv) (hRm.2.2 _ _ hreqrv)
          hroomT hcs1 st heap' hrun (S ++ givenRaises c Φ md.ty) (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact List.mem_append_left _ (hS _ List.mem_cons_self)
            rcases List.mem_append.mp hx with hx | hx
            · exact List.mem_append_left _ (hS _ (List.mem_cons_of_mem _ hx))
            · exact List.mem_append_right _ hx)
        have g3 := grow_flat_of_append g2
        rw [givenRaises_length] at g3
        exact grow_trans g1 g3

/-- **`StepRefinesGrow.given`** from the growth of `reads_top`. -/
theorem stepGrow_given (hRaise : GvRaise) (hTopG : GrowHelper.readsTop) (hCopy : GvCopyTy) :
    StepRefinesGrow.given := by
  rintro ctx heap c L memo es place π hE hπ hfam - - hSd s heap' hstep S hS
  obtain ⟨Φ, e⟩ := π
  have hg : ∃ l fb, e = .given l fb := by
    cases e <;> simp only [Fam.given] at hfam; exact ⟨_, _, rfl⟩
  obtain ⟨l, fb, rfl⟩ := hg
  have hRm : GvHeapRoom heap c := by
    obtain ⟨-, -, hRepr, -, -, -, -, hRoom, -⟩ := hE
    refine ⟨?_, fun k rv h => hRepr.2.2.2.2.1 k rv h, fun k rv h => (hRepr.2.2.2.1 k rv h).2.2⟩
    unfold HeapRoom at hRoom
    have : (2 : Nat) ^ 40 ≤ 2 ^ 45 := by norm_num
    omega
  obtain ⟨hΦ, hexpr⟩ := hπ
  have key : ∀ (lU : Usize) (fbU : Option Usize), ctx.program.exprs.nodes.val[place.expr.val]? =
      some (ir.program.Node.Given lU fbU) → NatRep lU l →
      Grow ctx.program.exprs.nodes.val S 7 heap heap' := by
    intro lU fbU hnode hl
    unfold eval.steps.step at hstep
    rw [gv_index_ok hnode] at hstep
    simp only [bind_ok] at hstep
    exact gv_step_given_grow hRaise hTopG hCopy hE.core (hSd.pending l fb rfl) hRm hE.cellsSmall
      hΦ hl hstep S hS
  cases hexpr with
  | givenNone h hl => exact key _ none h hl
  | givenSome h hl he => exact key _ (some _) h hl

end Lemma.Link
