module
public import Proofs.Reasons.TypingSizeBools
public import Proofs.Reasons.RankingProgress
public import Proofs.Reasons.TypingTransfer
public import Proofs.Reasons.RankingFound
public import Proofs.Reasons.RankingSecondary

/-! The loops of `rank_paths` of `engine/src/core/plan/ranking_reasons.rs` against the queue of positions. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP

namespace Lemma.Link

open Lemma.Ir.Execution Lemma.Ir Lemma.Ir.Typing Lemma.Proofs

open Classical SC.DiscoveryWriter

/-- `ranked_from` of the item of a node of the walk is the ranking at its position. -/
theorem rr_ranked_walked (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {w : plan.ranking_reasons.Walked}
    {p : RPos} (hw : WRep P rp ra w p) (S : Nat) (hS : p.Within S) (hSN : S < nodeLimit) :
    Classifies (fun inst state => plan.ranking.ranked_from inst state members roots rp ra w.item) (RkR P A p) :=
  rk_ranked_from hTy hin hAll hMembers hRoots hw.1 (by have := hS.1; simp only; omega)
    (by have := hS.2.1; simp only; omega)

/-- The loop of `rank_paths` that asks whether the children are all ranked. -/
theorem rr_all_loop (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    (kids : alloc.vec.Vec plan.ranking_reasons.Walked)
    {Ks : List RPos} (S : Nat)
    (hS : ∀ q ∈ Ks, q.Within S) (hSN : S < nodeLimit) (all : Bool) (k : Usize)
    (hk : k.val ≤ kids.val.length) (hK : List.Forall₂ (WRep P rp ra) (kids.val.drop k.val) Ks) :
    Classifies (fun inst state => plan.ranking_reasons.ranked_children_loop inst state members roots rp ra
      kids.deref k all) (all = true ∧ ∀ q ∈ Ks, RkR P A q) := by
  by_cases ha : all = true
  · subst all
    by_cases hlt : k.val < kids.val.length
    · have more : k < kids.deref.len := (slice_len_lt kids.deref k).mpr (by simpa [Lemma.Proofs.deref_val] using hlt)
      have index := slice_at (s := kids.deref) k (x := kids.val[k.val]) (by rw [Lemma.Proofs.deref_val]; exact List.getElem?_eq_getElem hlt)
      rw [List.drop_eq_getElem_cons hlt] at hK
      cases hK with
      | cons hw tail =>
        rename_i q rest
        obtain ⟨b,read,hb⟩ := rr_ranked_walked hTy hin hAll hMembers hRoots hw S (hS q List.mem_cons_self) hSN
        obtain ⟨j,inc,eq⟩ := spec_imp_exists (Usize.add_spec (x := k) (y := 1#usize)
          (by have := kids.property; scalar_tac))
        have succ : j.val = k.val + 1 := by rw [eq]; simp
        obtain ⟨answer,run,result⟩ := rr_all_loop hTy hin hAll hMembers hRoots kids S
          (fun q' mem => hS q' (List.mem_cons_of_mem _ mem)) hSN b j (by omega) (by rw [succ]; exact tail)
        refine ⟨answer,read.thenCall run ?_ ?_,by simp [result,hb]⟩
        · intro M inst state mid h
          unfold plan.ranking_reasons.ranked_children_loop
          rw [loop.eq_def]
          simp only [plan.ranking_reasons.ranked_children_loop.body,ite_true,more,index,bind_ok,
            uncurry,h,core.result.Result.Insts.CoreOpsTry.branch,inc]
        · intro M inst state reason mid h
          unfold plan.ranking_reasons.ranked_children_loop
          rw [loop.eq_def]
          simp [plan.ranking_reasons.ranked_children_loop.body,more,index,uncurry,h,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]
    · have last : ¬ k < kids.deref.len := fun h => hlt (by simpa [Lemma.Proofs.deref_val] using (slice_len_lt kids.deref k).mp h)
      rw [List.drop_of_length_le (by omega : kids.val.length ≤ k.val)] at hK
      cases hK
      refine ⟨true,Checks.constant _ ?_,by simp⟩
      intro M inst state
      unfold plan.ranking_reasons.ranked_children_loop
      rw [loop.eq_def]
      simp [plan.ranking_reasons.ranked_children_loop.body,last]
  · have hf : all = false := by simpa using ha
    subst all
    refine ⟨false,Checks.constant _ ?_,by simp⟩
    intro M inst state
    unfold plan.ranking_reasons.ranked_children_loop
    rw [loop.eq_def]
    simp [plan.ranking_reasons.ranked_children_loop.body]
termination_by kids.val.length - k.val

/-- The failures that the walk has found stand for the list of paths and flags. -/
def FoundRep (fl : List plan.ranking_reasons.Found) (fs : List (List Nat × Bool)) : Prop :=
  fl.map (fun f => (f.path.val.map (·.val), f.secondary)) = fs

theorem rkFound_none {P : Program} {A : Annotations} {x : RPos}
    (h : ¬ RkInner P A x) : rkFound P A x = none := by
  unfold rkFound; simp [h]

theorem rkFound_some {P : Program} {A : Annotations} {x : RPos}
    (h : RkInner P A x) : rkFound P A x = some (x.path, decide (rkSec P A x)) := by
  unfold rkFound; simp [h]

open SC.DiscoveryWriter

theorem rr_found_step (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {w : plan.ranking_reasons.Walked}
    {x : RPos} (hw : WRep P rp ra w x) (S : Nat) (hS : x.Within S) (hSN : S < nodeLimit)
    (all : Bool) (hall : all = true ↔ ∀ q ∈ rkKidList P x, RkR P A q) :
    ∃ f, Checks (failureAt members roots rp ra w all) f ∧ FoundRep f.toList (rkFound P A x).toList := by
  unfold failureAt
  by_cases hallb : all = true
  · simp only [hallb, ↓reduceIte]
    obtain ⟨b,read,hb⟩ := rr_ranked_walked hTy hin hAll hMembers hRoots hw S hS hSN
    cases b with
    | true =>
      have absent : ¬ RkInner P A x := fun h => h.1 (hb.mp rfl)
      rw [rkFound_none absent]
      refine ⟨none,read.thenCall (Checks.pure _) ?_ ?_,rfl⟩
      · intro M inst state next h; simp [h,uncurry]
      · intro M inst state reason next h; simp [h,uncurry]
    | false =>
      have hbb : false ≠ true := by decide
      obtain ⟨flag,checked,hflag⟩ := rr_secondary hin hAll hMembers hRoots hw S hS hSN
      refine ⟨some ⟨w.path,flag⟩,?_,?_⟩
      · apply read.thenCall
        case success =>
          intro M inst state mid h
          simp only [h,bind_ok,uncurry]
          rfl
        case failure =>
          intro M inst state reason mid h
          simp [h,uncurry]
        apply checked.thenCall (Checks.pure _)
        · intro M inst state next h; simp [h,uncurry]
        · intro M inst state reason next h; simp [h,uncurry]
      have inner : RkInner P A x := ⟨fun h => hbb (hb.mpr h), hall.mp hallb⟩
      rw [rkFound_some inner]
      unfold FoundRep
      have hpv : w.path.val.map (·.val) = x.path := hw.2.1
      have same : flag = decide (rkSec P A x) := by
        cases flag <;> simp_all
      simp [hpv,same]
  · simp only [hallb]
    have absent : ¬ RkInner P A x := fun h => hallb (hall.mpr h.2)
    rw [rkFound_none absent]
    exact ⟨none,Checks.pure _,rfl⟩

open plan.ranking_reasons

private theorem finish_direct (q : RankQueue) (found : RankFailures)
    (f : Option RankFailure) (cap : found.val.length < Usize.max) :
    ∃ final, finishRank SC.directReports () q found f = ok (.Ok (),q,(),final) ∧
      final.val = found.val ++ f.toList := by
  cases f with
  | none => exact ⟨found,by simp [finishRank],by simp⟩
  | some value =>
    obtain ⟨v,push,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec found value cap)
    refine ⟨v,?_,by rw [contents]; rfl⟩
    simp only [finishRank,
      plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.rank_failure,
      uncurry,push,bind_ok]

private theorem visit_writes {P : Program} {A : Annotations} {x : RPos}
    {f : Option RankFailure} (flag : FoundRep f.toList (rkFound P A x).toList)
    (xs : List RPos) :
    rankingWrites P A (xs ++ [x]) = rankingWrites P A xs ++ visitSlots f (x.path.length + 1)
      ((rkKidList P x).map fun child => (child.ops.length, BinderRequest.mk x.Γ.binders child.Γ.binders.length)) := by
  have eq := congrArg List.length flag
  simp only [List.length_map] at eq
  simp [rankingWrites,visitSlots,transfers,List.map_const',Function.comp_def,eq]

/-- The loop of `rank_paths` over the queue. -/
theorem rr_rank_loop (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {root : RPos} (hr : RItemOk P root)
    {S : Nat} (hSr : root.Within S) (hSN : S < nodeLimit)
    (path : root.path = []) (origin : Walked)
    (stack0 : RankQueue) (initial : stack0.val = [origin]) (rep : WRep P rp ra origin root) :
    Spec' (discover_rank_loop SC.directReports () members roots rp ra
        (alloc.vec.Vec.new _) stack0 0#usize) (fun v =>
      ∃ found L, v = (.Ok found,()) ∧ RBInv P root L L.length ∧
        FoundRep found.val (L.filterMap (rkFound P A)) ∧
        ∀ {M : Type} (w : SC.DiscoveryWriter M), FreshHost Usize w.host w.machine w.live w.word → w.machine.bits = Usize.numBits →
          ∃ trace, Interleaves trace (.enqueue 0 :: rankingWrites P A L) ∧
          w.ReachedRank trace (w.beginRank members roots rp ra origin)
            (fun s => ok (.Ok found,s))) := by
  have hbig := nodeLimit_room.1
  have hTN : root.t.size < nodeLimit := by have := hSr.1; omega
  unfold discover_rank_loop
  apply loop_spec'
    (measure := fun (q : plan.occurrences.Direct × RankFailures × RankQueue × Usize) =>
      root.t.size - q.2.2.2.val)
    (inv := fun ⟨_,found,stack,next⟩ => ∃ L, ∃ full : RankQueue,
      RBInv P root L next.val ∧ UnreadPaths full stack next.val ∧ List.Forall₂ (WRep P rp ra) full.val L ∧
      FoundRep found.val ((L.take next.val).filterMap (rkFound P A)) ∧
      ∀ {M : Type} (w : SC.DiscoveryWriter M), FreshHost Usize w.host w.machine w.live w.word → w.machine.bits = Usize.numBits →
        ∃ trace, Interleaves trace (.enqueue 0 :: rankingWrites P A (L.take next.val)) ∧
        w.ReachedRank trace
          (w.beginRank members roots rp ra origin) (w.resumeRank members roots rp ra found stack next))
  · rintro ⟨⟨⟩,found,stack,next⟩ ⟨L,full,hinv,unread,hst,hfd,reached⟩
    unfold discover_rank_loop.body
    have hlen := unread.1.trans hst.length_eq
    by_cases hlt : next.val < stack.val.length
    · have hlt' : next < alloc.vec.Vec.len stack := (vec_len_lt stack next).mpr hlt
      simp only [hlt', ↓reduceIte]
      obtain ⟨wk, hwk⟩ : ∃ wk, stack.val[next.val]? = some wk := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨x, hx, hwx⟩ := Lemma.Ir.forall₂_getElem? hst ((unread.2 next.val le_rfl).symm.trans hwk)
      have hxL : x ∈ L := List.mem_of_getElem? hx
      have hxS : x.Within S := RReach.within hr hSr (rbinv_sound hinv x hxL)
      have hxok := hinv.ok x hxL
      have hroom := rbinv_room hinv hx
      have hnext1 : next.val + 1 ≤ Usize.max := by omega
      obtain ⟨next1,inc,hnext1v⟩ := usize_succ next L.length
        (by omega) (by omega)
      let consumed := stack.set next (released wk)
      have same : consumed.val.length = stack.val.length := by simp [consumed,alloc.vec.Vec.set_val_eq]
      obtain ⟨stack1,kids,read,hs1,hK,moves⟩ := rr_children hMembers hin hwx S hxS hSN consumed (by omega)
      have depth : wk.path.val.length = x.path.length := by
        simpa using congrArg List.length hwx.2.1
      have drop : stack1.val.drop stack.len.val = kids := by
        rw [hs1,show stack.len.val = consumed.val.length by simp [same], List.drop_left]
      have hKS : ∀ q ∈ rkKidList P x, q.Within S := by
        intro q hq
        obtain ⟨i, hi⟩ := mem_rkKidList.mp hq
        exact (rkKid_inv hxok.1 hxok.2 hi).2.2.2.2 S hxS
      obtain ⟨all,checkAll,hall⟩ := rr_all_loop hTy hin hAll hMembers hRoots
        stack1 S hKS hSN true stack.len (by simp [hs1,same]) (by rw [drop]; exact hK)
      have hfl : found.val.length ≤ next.val := by
        have := congrArg List.length hfd
        simp only [List.length_map] at this
        rw [this]
        exact (List.length_filterMap_le _ _).trans (by simp)
      have hcap : found.val.length < Usize.max := by
        have := rbinv_room hinv hx
        have h2 : next.val < L.length := (List.getElem?_eq_some_iff.mp hx).1
        omega
      obtain ⟨f,flag,hf⟩ := rr_found_step hTy hin hAll hMembers hRoots hwx S
        hxS hSN all (by simpa using hall)
      obtain ⟨found1,finished,insert⟩ := finish_direct stack1 found f hcap
      have inspection : Checks (inspectRank members roots rp ra wk stack1 stack.len) f := by
        apply checkAll.thenCall flag
        · intro M inst state mid h
          simp [inspectRank,plan.ranking_reasons.ranked_children,h,uncurry]
        · intro M inst state reason mid h
          simp [inspectRank,plan.ranking_reasons.ranked_children,h,uncurry]
      rw [visit_rank_eq SC.directReports () () found hwk read]
      have direct : inspectRank members roots rp ra wk stack1 stack.len SC.directReports () = ok (.Ok f,()) := inspection.1
      rw [direct]
      simp only [bind_ok,uncurry_apply_pair,finished]
      simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
      apply Spec'.of_ok
      have hnT : next.val < root.t.size := by
        have := rbinv_room hinv hx
        have h2 : next.val < L.length := (List.getElem?_eq_some_iff.mp hx).1
        omega
      obtain ⟨full1,contents,after⟩ := (unread.move (i := next) (released wk)).append hs1
      have htake : (L ++ rkKidList P x).take (next.val + 1) = L.take next.val ++ [x] := by
        rw [List.take_append_of_le_length (by have := (List.getElem?_eq_some_iff.mp hx).1; omega),
          List.take_add_one, hx]; rfl
      refine ⟨⟨L ++ rkKidList P x,full1,?_,?_,?_,?_,?_⟩,?_⟩
      · rw [hnext1v]; exact rbinv_step hinv hx
      · rw [hnext1v]; exact after
      · rw [contents]
        simpa using List.rel_append hst hK
      · rw [hnext1v]
        have hsing : List.filterMap (rkFound P A) [x] = (rkFound P A x).toList := by
          rcases h : rkFound P A x with _ | y <;> simp [h]
        rw [htake, List.filterMap_append, hsing]
        unfold FoundRep at *
        rw [insert,List.map_append,hfd,hf]
      · intro M w physical width
        obtain ⟨count,num⟩ := ranking_prefix_counts A hinv
        have lengths := congrArg List.length hfd
        simp only [List.length_map] at lengths
        rw [hnext1v,htake,visit_writes hf,← List.cons_append]
        obtain ⟨prior,original,reach⟩ := reached w physical width
        have moved := moves w physical width
        rw [depth] at moved
        obtain ⟨steps,inserted,advance⟩ := finish_checked width hcap insert hwk moved inspection
        exact ⟨_,original.append inserted,advance_rank reach hlt' inc
          (hlen.trans (count.symm.trans original.pending.symm))
          (lengths.trans (num.symm.trans original.failed.symm)) advance⟩
      · show root.t.size - next1.val < root.t.size - next.val
        omega
    · have hnl : next.val = L.length := by
        have := hinv.le
        have : ¬ next.val < stack.val.length := fun h => hlt h
        omega
      have hlt' : ¬ next < alloc.vec.Vec.len stack := fun h => hlt ((vec_len_lt stack next).mp h)
      simp only [hlt',ite_false]
      apply Spec'.of_ok
      rw [hnl,List.take_length] at hfd
      refine ⟨found,L,rfl,hnl ▸ hinv,hfd,?_⟩
      intro M w physical width
      obtain ⟨trace,related,reach⟩ := reached w physical width
      rw [hnl,List.take_length] at related
      exact ⟨_,related,finish_rank reach hlt'⟩
  · refine ⟨[root],stack0,?_,UnreadPaths.initial _ _,?_,rfl,?_⟩
    · exact rbinv_init P _ hr path
    · rw [initial]; exact .cons rep .nil
    · exact fun w _ width => ⟨_,Interleaves.queued,start_rank width initial⟩

/-- The indices of the path of a position that is reached are below the size of the tree of the root. -/
theorem RReach.path_lt {P : Program} {root q : RPos} (hr : RItemOk P root) (h : RReach P root q)
    (hp : root.path = []) : (∀ i ∈ q.path, i < root.t.size) ∧ q.t.size ≤ root.t.size := by
  induction h with
  | root => exact ⟨by simp [hp], le_refl _⟩
  | @kid p q hp' hk ih =>
    obtain ⟨hok, -⟩ := RReach.ok hr hp'
    obtain ⟨i, hi⟩ := mem_rkKidList.mp hk
    have hinv := rkKid_inv hok.1 hok.2 hi
    have hlt : i < p.e.parts.length := by
      unfold rkKid at hi
      rcases hpe : p.e.parts[i]? with _ | e'
      · rw [hpe] at hi; simp at hi
      · exact (List.getElem?_eq_some_iff.mp hpe).1
    have hl := (Lemma.Ir.fits_parts hok.2).1
    have h3 := rk_length_le_sum p.t.parts (fun u _ => Lemma.Ir.Typing.Ann.size_pos u)
    have h4 := rk_parts_size_le p.t
    refine ⟨fun j hj => ?_, by omega⟩
    rw [hinv.1] at hj
    rcases List.mem_append.mp hj with hj | hj
    · exact ih.1 j hj
    · simp only [List.mem_singleton] at hj
      subst hj
      omega


open Lemma.Ir.Execution

def RankDelivery (P : Program) (A : Annotations) (dl : Nat) (e : Expr) (x : Ann)
    (members roots : eval.table.KeyTable) (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (site : Usize × Usize × plan.AnnRef) (found : RankFailures) : Prop :=
  let item : plan.ranking.Item :=
    ⟨site.2.1,site.2.2,⟨site.1,alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _⟩
  ∃ b, Checks (fun inst state => plan.ranking.ranked_from inst state members roots rp ra item) b ∧
  ((b = true ∧ found = alloc.vec.Vec.new _) ∨
  b = false ∧
  (¬ Ranked P A ⟨dl,[]⟩ [] e x) ∧
    ∀ {M : Type} (w : SC.DiscoveryWriter M), FreshHost Usize w.host w.machine w.live w.word → w.machine.bits = Usize.numBits →
    ∃ steps,
    (∀ s : DiscoveryStorage, s.word ≤ 8 → s.entry ≤ 128 → s.failure ≤ 128 →
      Addressable 64 (DiscoveryWrite.events s 0 0 steps)) ∧
    w.ReachedRank steps (fun state =>
        discover_rank (plan.reports.ReportBuffer.Blanket w.host) state members roots rp ra ⟨item,alloc.vec.Vec.new _,true⟩)
        (fun s => ok (.Ok found,s)))

/-- `rank_paths` for the expression of a spot. -/
theorem rr_rank_paths (hTy : Decide.typedAs) {rp : ir.program.Program}
    {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {d expr : Usize} {a : plan.AnnRef}
    {dl : Nat} {e : Expr} {x : Ann} (hd : NatRep d dl) (hE : ExprRep rp.exprs.nodes.val expr.val e)
    (hA : AnnRefRep ra a x) (ht : Ann.Fits x e) (hts : x.size < nodeLimit) :
    ∃ r : RankFailures, rank_paths SC.directReports () members roots rp ra (d,expr,a) = ok (.Ok r,()) ∧
      RankDelivery P A dl e x members roots rp ra (d,expr,a) r ∧
      ∃ fs, FoundRep r.val fs ∧ RankOut P A dl e x fs ∧
        (∀ f ∈ fs, ∀ i ∈ f.1, i < nodeLimit) ∧ r.val.length < nodeLimit := by
  have hbig := nodeLimit_room.1
  have hwf : Scope.WF P ⟨dl, []⟩ := fun T hT => nomatch hT
  have hroot : RItemOk P (rkRoot dl e x x) := ⟨hwf, ht⟩
  have hrep : RkItemRep P rp ra ⟨expr, a, ⟨d, alloc.vec.Vec.new ir.syntax.Ty⟩,
      alloc.vec.Vec.new (Usize × Usize)⟩ ⟨e, ⟨dl, []⟩, [], x, x⟩ :=
    ⟨hE, ⟨hd, by simp [alloc.vec.Vec.new]⟩, by simp [alloc.vec.Vec.new], hA, hwf, ht, hts⟩
  have hrf := rk_ranked_from hTy hin hAll hMembers hRoots hrep (by simp; omega) (by simp; omega)
  obtain ⟨b1,checked,hb1⟩ := hrf
  have ranked : plan.ranking.ranked_from SC.directReports () members roots rp ra
      ⟨expr,a,⟨d,alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _⟩ = ok (.Ok b1,()) := checked.1
  have hb1' : b1 = true ↔ Ranked P A ⟨dl, []⟩ [] e x := hb1
  by_cases hb : b1 = true
  · refine ⟨alloc.vec.Vec.new _,?_,⟨b1,checked,.inl ⟨hb,rfl⟩⟩,?_⟩
    · simp [rank_paths,ranked,hb,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    have hR := hb1'.mp hb
    refine ⟨[], by simp [FoundRep, alloc.vec.Vec.new], ⟨List.Pairwise.nil, by simp, ?_⟩, by simp, by simp [alloc.vec.Vec.new]; omega⟩
    intro ns hns
    exact absurd hR hns.1
  · have hbf : b1 = false := by simpa using hb
    subst hbf
    have hnR : ¬ Ranked P A ⟨dl, []⟩ [] e x := fun h => hb (hb1'.mpr h)
    have hcap : (alloc.vec.Vec.new plan.ranking_reasons.Walked).val.length < Usize.max := by
      simp [alloc.vec.Vec.new]; omega
    let origin : Walked := ⟨⟨expr,a,⟨d,alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,true⟩
    obtain ⟨stack,push,hstack⟩ := spec_imp_exists (alloc.vec.Vec.push_spec _ origin hcap)
    have hwrep : WRep P rp ra ⟨⟨expr, a, ⟨d, alloc.vec.Vec.new ir.syntax.Ty⟩,
        alloc.vec.Vec.new (Usize × Usize)⟩, alloc.vec.Vec.new Usize, true⟩ (rkRoot dl e x x) :=
      ⟨hrep, by simp [alloc.vec.Vec.new, rkRoot], by simp [rkRoot, ht]⟩
    have hSr : (rkRoot dl e x x).Within x.size := by
      simp [RPos.Within, rkRoot]
    obtain ⟨_,loopRun,found,L,rfl,hinv,hfr,safe⟩ := rr_rank_loop hTy hin hAll hMembers hRoots
      hroot hSr hts rfl origin stack (by rw [hstack]; rfl) hwrep
    refine ⟨found,?_,⟨false,checked,.inr ⟨rfl,hnR,?_⟩⟩,?_⟩
    unfold origin at push
    · simp only [rank_paths,ranked,bind_ok,Bool.false_eq_true,ite_false,
        discover_rank,SC.directReports,plan.occurrences.Direct.Insts.Lemma_irPlanReportsReportBuffer.rank_position,
        push,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      exact loopRun
    · intro M w physical width
      obtain ⟨trace,related,run⟩ := safe w physical width
      refine ⟨trace,?_,?_⟩
      · intro s word entry failure
        apply related.layout
        simpa using ranking_layout64 A hinv hts hin.2.2.2.2.1.2.2.1 hroot hSr s word entry failure
      exact run
    refine ⟨_, hfr, rankOut_of_queue hroot hnR hinv, ?_, ?_⟩
    swap
    · have h1 := congrArg List.length hfr
      simp only [List.length_map] at h1
      rw [h1]
      have h2 := rbinv_length hinv
      have h3 := (List.length_filterMap_le (rkFound P A) L)
      simp only [rkRoot] at h2
      omega
    intro f hf i hi
    obtain ⟨q, hq, hqf⟩ := List.mem_filterMap.mp hf
    unfold rkFound at hqf
    split at hqf
    · simp only [Option.some.injEq] at hqf
      subst hqf
      have := (RReach.path_lt hroot (rbinv_sound hinv q hq) (by simp [rkRoot])).1 i hi
      simp only [rkRoot] at this
      omega
    · simp at hqf

end Lemma.Link
