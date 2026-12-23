module
public import Proofs.Apply.Cells
public import Proofs.Steps.Replay
public import Proofs.Steps.KeyedPlaces
public import Proofs.RecursiveRowAdmission

/-! Owner arguments suspend the named member in its original frame. Replaying a
capture in an extended heap keeps every id and adds no cells. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir eval Lists HeapSpec

inductive CaptureRun (ctx : context.Ctx) (src : given.Sup) (pairs : alloc.vec.Vec (Usize × Usize)) :
    heap.Heap → alloc.vec.Vec heap.Arg → Usize → heap.Heap → alloc.vec.Vec heap.Arg → Prop where
  | finish {h a k} : k.val = pairs.val.length → CaptureRun ctx src pairs h a k h a
  | next {h a k x y e f h1 t h2 a' k' out final} :
      pairs.val[k.val]? = some (x,y) →
      context.Ctx.member_expr ctx src.definition y = ok (some e) →
      cells.make_frame h src.instance (some y) = ok (f,h1) →
      Grew ctx.program.exprs.nodes.val h h1 1 →
      cells.thunk_pending h1 e f = ok (t,h2) →
      Grew ctx.program.exprs.nodes.val h1 h2 1 →
      a.push ⟨x,t⟩ = ok a' → (k + 1#usize) = ok k' →
      CaptureRun ctx src pairs h2 a' k' out final →
      CaptureRun ctx src pairs h a k out final

variable {ctx : context.Ctx} {src : given.Sup} {pairs : alloc.vec.Vec (Usize × Usize)}
    {h out dst : heap.Heap} {a final : alloc.vec.Vec heap.Arg} {k : Usize}

theorem CaptureRun.extends (run : CaptureRun ctx src pairs h a k out final) :
    HeapExtends h out := by
  induction run with
  | finish => exact heapExtends_refl _
  | next _ _ _ frame _ thunk _ _ _ ih => exact heapExtends_trans (frame.trans thunk).1 ih

theorem CaptureRun.replay (run : CaptureRun ctx src pairs h a k out final)
    (wf : WfHeap ctx.program.exprs.nodes.val h) (ext : HeapExtends out dst)
    (valid : WfHeap ctx.program.exprs.nodes.val dst) :
    CaptureRun ctx src pairs dst a k dst final := by
  induction run with
  | finish done => exact .finish done
  | next found read frame g1 pending g2 push inc tail ih =>
    have ex := heapExtends_trans tail.extends ext
    have again := Replay.intern_replay (Replay.lightInv_of_wf wf) frame
      (heapExtends_trans g2.1 ex) valid
    have same := Replay.intern_replay (Replay.lightInv_of_wf g1.2.1) pending ex valid
    have stable := (Grew.refl valid).mono (Nat.zero_le 1)
    exact .next found read again stable same stable push inc (ih g2.2.1 ext)

theorem capture_run {h : heap.Heap} {a : alloc.vec.Vec heap.Arg} {k : Usize}
    {P : Program} {D : Definition} {I : Instance}
    {args : List (Nat × Nat)}
    (prog : ProgramRep ctx.program P) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (exprs : WfExprs ctx.program.exprs.nodes.val)
    (defn : P.definitions[src.definition.val]? = some D)
    (pairRep : List.Forall₂ (fun x y => NatRep x.1 y.1 ∧ NatRep x.2 y.2) pairs.val args)
    (resolved : ∀ p ∈ args, (D.member p.2).isSome)
    (wf : WfHeap ctx.program.exprs.nodes.val h)
    (inst : InstanceRep ctx.program.exprs.nodes.val h src.instance.val I)
    (room : h.cells.val.length + 2 * (pairs.val.length - k.val) + 2 ≤ Usize.max)
    (bound : pairs.val.length ≤ stepRoom) (pos : k.val ≤ pairs.val.length)
    (rep : InstArgsRep ctx.program.exprs.nodes.val h a.val (RecursiveRows.capture D I (args.take k.val))) :
    ∃ out final, CaptureRun ctx src pairs h a k out final ∧
      Grew ctx.program.exprs.nodes.val h out (2 * (pairs.val.length - k.val)) ∧
      InstArgsRep ctx.program.exprs.nodes.val out final.val (RecursiveRows.capture D I args) := by
  have lengths := pairRep.length_eq
  by_cases lt : k.val < pairs.val.length
  · have lt' : k.val < args.length := by omega
    have matchPair : NatRep pairs.val[k.val].1 args[k.val].1 ∧
        NatRep pairs.val[k.val].2 args[k.val].2 := (List.forall₂_iff_get.mp pairRep).2 k.val lt lt'
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp (resolved args[k.val] (List.getElem_mem lt'))
    obtain ⟨o,call,okExpr⟩ := s1_spec_exists
      (kd_member_expr_spec ctx P prog tables src.definition pairs.val[k.val].2)
    rw [defn,matchPair.2.1] at okExpr
    simp only [hm] at okExpr
    obtain ⟨e,rfl,he⟩ := okExpr
    obtain ⟨⟨f,h1⟩,frame,g1,hf⟩ := s1_spec_exists
      (kd_make_frame_spec h src.instance (some pairs.val[k.val].2) I (some args[k.val].2)
        wf (by omega) inst matchPair.2)
    simp only at g1 hf
    obtain ⟨⟨t,h2⟩,pending,g2,ht⟩ := s1_spec_exists
      (thunk_pending_spec h1 e f m.expr _ g1.2.1 exprs (by have := g1.2.2.1; omega) he hf)
    simp only at g2 ht
    have len : a.val.length < Usize.max := by
      have n := Apply.instArgs_length rep
      rw [← List.length_map (f := Prod.fst), RecursiveRows.capture_length (fun p hp => resolved p (List.mem_of_mem_take hp)),
        List.length_map,List.length_take] at n
      omega
    obtain ⟨a',push,pushed⟩ := s1_spec_exists
      (alloc.vec.Vec.push_spec a ⟨pairs.val[k.val].1,t⟩ len)
    obtain ⟨k',inc,eq⟩ := s1_spec_exists (show (k + 1#usize) ⦃ z => z.val = k.val + 1 ⦄ by step*)
    have both := g1.trans g2
    have more : InstArgsRep ctx.program.exprs.nodes.val h2 a'.val
        (RecursiveRows.capture D I (args.take k'.val)) := by
      rw [eq,List.take_add_one,List.getElem?_eq_getElem lt',pushed]
      simp only [RecursiveRows.capture,List.filterMap_append,Option.toList_some,
        List.filterMap_cons,hm,Option.map_some,List.filterMap_nil]
      exact
        Apply.instArgs_snoc (instArgsRep_mono (nodesMono_refl _) both.1 rep)
          (x := ⟨pairs.val[k.val].1,t⟩) matchPair.1 ht
    obtain ⟨out,final,tail,grew,result⟩ := capture_run prog tables exprs defn pairRep resolved
      g2.2.1 (heapExtends_instance both.1 inst) (by have := both.2.2.1; omega) bound (by omega) more
    exact ⟨out,final,.next (List.getElem?_eq_getElem lt) call frame g1 pending g2 push inc tail,
      (both.trans grew).mono (by omega),result⟩
  · have done : k.val = pairs.val.length := by omega
    rw [done,lengths,List.take_length] at rep
    exact ⟨h,a,.finish done,(Grew.refl wf).mono (Nat.zero_le _),rep⟩
termination_by pairs.val.length - k.val
decreasing_by omega

end Lemma.Link
