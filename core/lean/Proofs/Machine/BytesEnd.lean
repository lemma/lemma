module
public import Proofs.Machine.BytesBody

/-! First and Last run the search before forcing the selected thunk. Keep the
list copy even when the search suspends and the force is never reached. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

abbrev EndState := eval.heap.Heap × Gathered × Option eval.outcome.Place

def EndForceWork (nodes : List ir.program.Node) (h : eval.heap.Heap) (look : Look)
    (t : Usize) (g : Gathered) (rho : eval.outcome.Place) (s : EndState) :=
  ∃ ans, Forced nodes h look t ans ∧
    match ans with
    | .Err p => s = (h,g,some p)
    | .Ok none => s = (h,g,none)
    | .Ok (some (r,q)) => ∃ x y z, Joined g r x ∧ x.read rho = ok y ∧ GatherPoint y ∧
      (match q with | none => ok y | some e => y.read e) = ok z ∧ s = (h,z,none)

theorem endForceWork (word : Usize.max = 2^64-1) {nodes h gs R u g n rho s} {look : Look} {t : Usize}
    (wf : WfHeap nodes h) (cells : h.cells.val.length ≤ 2^55)
    (given : ReadRepsRep nodes h look.reps gs R) (storage : GivenStorage look.reps)
    (thunk : ThunkRep nodes h t.val u) (bound : GatherBound nodes h g n) (size : n+2 ≤ graphLimit)
    (call : endForce h look t g none rho = ok s) :
    EndForceWork nodes h look t g rho s ∧ s.1 = h ∧ GatherBound nodes h s.2.1 (n+2) := by
  unfold endForce at call
  obtain ⟨⟨a,y⟩,force,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨same,path⟩ := forced word wf cells given storage thunk force
  subst y
  cases a with
  | Err p =>
    cases Result.ok_injective call
    exact ⟨⟨_,path,rfl⟩,rfl,bound.loosen (by omega)⟩
  | Ok o =>
    cases o with
    | none =>
      simp only [Std.uncurry_apply_pair,bind_ok] at call
      cases Result.ok_injective call
      exact ⟨⟨_,path,rfl⟩,rfl,bound.loosen (by omega)⟩
    | some pair =>
      obtain ⟨r,q⟩ := pair
      obtain ⟨⟨hv,z⟩,act,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨x,join,act⟩ := (bind_eq_ok ..).mp act
      obtain ⟨y,read,act⟩ := (bind_eq_ok ..).mp act
      obtain ⟨z',last,act⟩ := (bind_eq_ok ..).mp act
      cases Result.ok_injective act
      cases Result.ok_injective call
      obtain ⟨work,next⟩ := joined word wf cells bound (by omega) path.2.1 join
      have one := next.read read
      refine ⟨⟨_,path,x,y,z,work,read,one.point word cells (by omega),by cases q <;> exact last,rfl⟩,rfl,?_⟩
      cases q with
      | none => cases Result.ok_injective last; exact one.loosen (by omega)
      | some => exact one.read last

inductive EndVisits (nodes : List ir.program.Node) (look : Look) (rho : eval.outcome.Place)
    (first : Bool) (vs : IdVec) (base : eval.heap.Heap) (start : Gathered) :
    EndState → Usize → Prop where
  | initial : GatherPoint start → EndVisits nodes look rho first vs base start (base,start,none) 0#usize
  | visit {h g k hv y miss j v n} : EndVisits nodes look rho first vs base start (h,g,none) k →
      end_loop.body look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
        look.reps look.limit rho.frame rho.expr first vs h g none k = ok (.cont (hv,y,miss,j)) →
      vs.val[k.val]? = some v → lists.length h v = ok n →
      ((n.val = 0 ∧ (hv,y,miss) = (h,g,none)) ∨
        ∃ (i t : Usize), i.val = (if first then 0 else n.val-1) ∧ eval.cells.element h v i = ok (t,hv) ∧
          EndForceWork nodes hv look t g rho (hv,y,miss)) →
      GatherPoint y → EndVisits nodes look rho first vs base start (hv,y,miss) j

theorem endVisits (word : Usize.max = 2^64-1) {nodes h gs R first vals g s}
    {look : Look} {rho : eval.outcome.Place} {vs : IdVec} (wf : WfHeap nodes h)
    (cells : h.cells.val.length + 2*vs.val.length ≤ 2^55)
    (given : ReadRepsRep nodes h look.reps gs R) (storage : GivenStorage look.reps)
    (values : List.Forall₂ (fun (i : Usize) x => ValueRep nodes h i.val x) vs.val vals)
    (like : ∀ v ∈ vals, v.IsListLike) (start : GatherBound nodes h g (2^55))
    (scan : end_loop h look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
      look.reps look.limit rho.frame rho.expr first vs g none 0#usize = ok s) :
    (∃ i, EndVisits nodes look rho first vs h g s i) ∧ GatherPoint s.2.1 := by
  unfold end_loop at scan
  refine QueryCanon.loop_ok_inv
    (fun z : eval.heap.Heap × Gathered × Option eval.outcome.Place × Usize =>
      EndVisits nodes look rho first vs h g (z.1,z.2.1,z.2.2.1) z.2.2.2 ∧
      HeapExtends h z.1 ∧ WfHeap nodes z.1 ∧
      z.1.cells.val.length ≤ h.cells.val.length + 2*z.2.2.2.val ∧
      GatherBound nodes z.1 z.2.1 (2^55 + 2*z.2.2.2.val) ∧ z.2.2.2.val ≤ vs.val.length)
    (fun y => (∃ i, EndVisits nodes look rho first vs h g y i) ∧ GatherPoint y.2.1)
    ?_ ⟨.initial (start.point word (by omega) (by decide)),heapExtends_refl _,wf,by simp,
      by simpa using start,by simp⟩ scan
  rintro ⟨x,u,miss,k⟩ ⟨prior,ext,valid,le,bound,cap⟩ out body
  dsimp only at prior ext valid le bound cap
  change end_loop.body look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
    look.reps look.limit rho.frame rho.expr first vs x u miss k = ok out at body
  have edge := body
  dsimp only [end_loop.body] at body
  by_cases run : miss = none ∧ k < vs.len
  · obtain ⟨rfl,lt⟩ := run
    have low : k.val < vs.val.length := by scalar_tac
    have room : x.cells.val.length + 2 ≤ 2^55 := by omega
    have size : 2^55 + 2*k.val + 2 ≤ graphLimit := by unfold graphLimit; omega
    simp only [core.option.Option.is_none,Option.isNone_none,lt,↓reduceIte] at body
    obtain ⟨v,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨n,len,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨hv,y,need⟩,act,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have step : j.val = k.val + 1 := by simpa using (usize_add_eq_ok.mp inc).2
    have slot := (vec_index_usize_eq_ok_iff ..).mp get
    obtain ⟨val,mem,rep⟩ := QuerySearch.forall₂_mem_left values (List.mem_of_getElem? slot)
    obtain ⟨ts,list⟩ := like val mem
    have value := heapExtends_value ext rep
    obtain ⟨n',eq,number⟩ := spec_imp_exists (length_spec v value list)
    cases Result.ok_injective (eq.symm.trans len)
    have event : ((n.val = 0 ∧ (hv,y,need) = (x,u,none)) ∨
        ∃ (i t : Usize), i.val = (if first then 0 else n.val-1) ∧ eval.cells.element x v i = ok (t,hv) ∧
          EndForceWork nodes hv look t u rho (hv,y,need)) ∧ Lists.Grew nodes x hv 2 ∧
        GatherBound nodes hv y (2^55 + 2*k.val + 2) := by
      split at act
      · have pos : 0 < n.val := by scalar_tac
        have select (i : Usize) (index : i.val = if first then 0 else n.val-1)
            (pick : (do
              let (t,h1) ← eval.cells.element x v i
              endForce h1 look t u none rho) = ok (hv,y,need)) :
            (∃ (i t : Usize), i.val = (if first then 0 else n.val-1) ∧ eval.cells.element x v i = ok (t,hv) ∧
              EndForceWork nodes hv look t u rho (hv,y,need)) ∧ Lists.Grew nodes x hv 2 ∧
              GatherBound nodes hv y (2^55 + 2*k.val + 2) := by
          obtain ⟨⟨t,h1⟩,elem,grew,thunk⟩ := spec_imp_exists
            (Lists.element_spec x v i val ts valid (by omega) value list (by split at index <;> omega))
          rw [elem,bind_ok] at pick
          dsimp only at grew thunk
          have := grew.2.2.1
          obtain ⟨work,same,next⟩ := endForceWork (look := look) word grew.2.1 (by omega)
            (readRepsRep_mono (heapExtends_trans ext grew.1) given) storage thunk
            (bound.extend grew.1) size pick
          change hv = h1 at same
          subst h1
          exact ⟨⟨i,t,index,elem,work⟩,grew,next⟩
        cases first with
        | true => exact (select 0#usize rfl act).imp_left Or.inr
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte] at act
          obtain ⟨i,sub,act⟩ := (bind_eq_ok ..).mp act
          obtain ⟨i',eq,len'⟩ := usize_sub_ok (x := n) (y := 1#usize) (by simp; omega)
          cases Result.ok_injective (eq.symm.trans sub)
          exact (select i (by simpa using len') act).imp_left Or.inr
      · have zero : n.val = 0 := by scalar_tac
        cases Result.ok_injective act
        exact ⟨.inl ⟨zero,rfl⟩,(Lists.Grew.refl valid).mono (by decide),bound.loosen (by omega)⟩
    obtain ⟨path,grew,next⟩ := event
    have := grew.2.2.1
    exact ⟨.visit prior edge slot len path (next.point word (by omega) size),
      heapExtends_trans ext grew.1,grew.2.1,by dsimp only; omega,next.loosen (by dsimp only; omega),
      by dsimp only; omega⟩
  · have stop : out = .done (x,u,miss) := by
      cases miss with
      | some => exact (Result.ok_injective body).symm
      | none =>
        have ge : ¬ k < alloc.vec.Vec.len vs := fun lt => run ⟨rfl,lt⟩
        simp only [core.option.Option.is_none,Option.isNone_none,ge,↓reduceIte] at body
        exact (Result.ok_injective body).symm
    subst out
    exact ⟨⟨k,prior⟩,bound.point word (by omega) (by unfold graphLimit; omega)⟩

def EndRun (look : Look) (h : eval.heap.Heap) (dt : DepthTable) (p : eval.outcome.Place)
    (l : Usize) (first : Bool) (out : OperatorAnswer) :=
  lists.end look.ctx h dt look p l freshMore = ok out ∧
  ∃ ans, rep_of look {p with expr := l} = ok ans ∧
    match ans with
    | .Err q => out = (.Err q,h,dt,freshMore)
    | .Ok val => ∃ vs a hv dv more, lists_of val = ok vs ∧ GraphRoom vs.val.length idBytes ∧
      search h dt look p .Pass noFixed freshMore = ok (a,hv,dv,more) ∧
      SearchRun look p .Pass h dt (a,hv,dv,more) ∧
      match a with
      | .Err q => out = (.Err q,hv,dv,more)
      | .Ok g => more = freshMore ∧ ∃ y z miss,
        end_loop hv look.ctx.program look.ctx.annotations look.ctx.tables look.ctx.request
          look.reps look.limit p.frame l first vs g none 0#usize = ok (y,z,miss) ∧
        (∃ i, EndVisits look.ctx.program.exprs.nodes.val look {p with expr := l} first vs hv g
          (y,z,miss) i) ∧ GatherPoint z ∧
        out = (match miss with | none => .Ok ⟨z.rep,z.reads⟩ | some q => .Err q,y,dv,more)

theorem endRun (word : Usize.max = 2^64-1) {P : Program} {A N}
    (plan : P.queryRoom A N ≤ roomCap) {w A' LL ctx h dt limit rr gs R p Φ first l lI L lim out}
    (E : AStepEnv w A' LL ctx h dt limit rr gs R)
    (slot : ctx.program.exprs.nodes.val[p.expr.val]? = some (if first then .First lI else .Last lI))
    (rho : PlaceRep ctx.program.exprs.nodes.val h {p with expr := lI} ⟨Φ,l⟩)
    (B : EndRest w ctx h limit rr gs R p Φ first l freshMore L lim)
    (count : gs.length ≤ Pid P A N) (budget : h.cells.val.length + (L.T * (L.Cost + 5) +
      2 * opLists gs R ⟨Φ,l⟩) ≤ Hcells P A N)
    (storage : GivenStorage rr)
    (call : lists.end ctx h dt ⟨ctx,rr,limit⟩ p lI freshMore = ok out) :
    EndRun ⟨ctx,rr,limit⟩ h dt p lI first out := by
  obtain ⟨rfl,rfl,rfl,H,fixed,logical,objs,moreRoom,-,step,-,-⟩ := B
  obtain ⟨a,get,-,someRep⟩ := spec_imp_exists (rep_of_spec (look := ⟨ctx,rr,limit⟩) E.hn E.hw E.hrr rho)
  refine ⟨call,a,get,?_⟩
  unfold lists.end at call
  rw [get,bind_ok] at call
  cases a with
  | Err q =>
    simp only [branch_err',from_residual_err',bind_ok] at call
    exact (Result.ok_injective call).symm
  | Ok val =>
    obtain ⟨mem,rep⟩ := someRep val rfl
    simp only [branch_ok',bind_ok,s1_node_index ctx p _ slot] at call
    obtain ⟨f,flag,call⟩ := (bind_eq_ok ..).mp call
    have eq : f = first := by cases first <;> exact (Result.ok_injective flag).symm
    subst f
    obtain ⟨vs,copy,values⟩ := spec_imp_exists (lists_of_spec rep)
    rw [copy,bind_ok] at call
    simp only [lift,bind_ok] at call
    obtain ⟨⟨a,hv,dv,more⟩,run,call⟩ := (bind_eq_ok ..).mp call
    have dom := doneDom_stepRes step
    have space (s) (inv : LoopInvAt L (uniformCharge L) s) := searchBuffers plan s inv (.inl rfl)
      H.wit dom (by rw [fixed]; decide) (by rw [logical]; decide) count
      (by rw [objs,unheld_nil]; unfold uniformCharge; omega)
    have leaves : RawLeaves L := by
      intro fs rs o reach leaf
      rw [loopK_eq step logical] at reach leaf
      obtain ⟨M,-,-,hs,-⟩ := leaf_done_sound reach leaf
      have hstep : Step L.c M ⟨Φ, Lists.endExpr first l⟩ rs o := by cases first <;> exact hs
      obtain ⟨tl,eq,le⟩ := end_read_tail first hstep
      rw [eq,List.length_cons]
      unfold Lemma.Bytes.readsCap longest nameLimit
      omega
    have wf : WfHeap L.nodes L.heap0 := H.nodes ▸ E.hw
    have depth : DepthRep L.nodes L.heap0 dt := H.nodes ▸ E.hD
    obtain ⟨cap,places⟩ := recordCounts plan budget count
    rw [opLists_of_mem mem,← values.length_eq] at cap
    have site : RawSite ctx p := by
      intro n eq
      cases Option.some.inj (slot.symm.trans eq)
      cases first <;> simp [nodeParts]
    have path := searchRun (look := ⟨ctx,rr,limit⟩) word H (uniform_searchCharge _ _ _) leaves
      ⟨site,visitDimensions E,by
        intro n pos fs h1 m reach ext wf1 small size memo nd
        cases Option.some.inj (slot.symm.trans pos)
        cases first <;> trivial⟩
      space places dom fixed logical wf E.hcs depth run
    refine ⟨vs,a,hv,dv,more,copy,wideRoomOf (by omega) (by decide),run,path,?_⟩
    cases a with
    | Err q =>
      simp only [Std.uncurry_apply_pair,branch_err',from_residual_err',bind_ok] at call
      exact (Result.ok_injective call).symm
    | Ok g =>
      obtain ⟨same,valid,-,ext,bound⟩ := searchSuccess path
      obtain ⟨s,eq,post⟩ := spec_imp_exists (search_spec (look := ⟨ctx,rr,limit⟩) H dt noFixed
        freshMore (by rw [fixed]; rfl) wf E.hcs depth (by rw [fixed,logical]; exact .nil)
        (by rw [logical]; exact List.nodup_nil) moreRoom)
      cases Result.ok_injective (eq.symm.trans run)
      obtain ⟨-,-,-,-,growth,-⟩ := post
      have size : hv.cells.val.length ≤ L.heap0.cells.val.length + L.T * (L.Cost + 5) :=
        LoopEnv.grow_ob_nil objs growth
      simp only [Std.uncurry_apply_pair,branch_ok',bind_ok] at call
      obtain ⟨⟨y,z,miss⟩,scan,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨history,point⟩ := endVisits (look := ⟨ctx,rr,limit⟩) (rho := {p with expr := lI})
        word valid (by omega) (readRepsRep_mono ext E.hrr) storage
        (values.imp fun _ _ h => heapExtends_value ext h) (repLists_listLike (E.hA _ mem)) bound scan
      refine ⟨same,y,z,miss,scan,history,point,?_⟩
      cases miss <;> simp only [Std.uncurry_apply_pair,Gathered.into_result,bind_ok] at call <;>
        exact (Result.ok_injective call).symm

end Lemma.Machine.GlobalBytes
