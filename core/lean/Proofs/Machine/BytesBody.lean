module
public import Proofs.Machine.BytesOver

/-! body_operator on the actual private call. The distinct list ids of a non-Top
operand represent at most one list. Map discards the fresh gather before search. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

abbrev BodyState := eval.heap.Heap × DepthTable × ReadVec × Gathered × Option eval.outcome.Place

def bodyScan (look : Look) (h : eval.heap.Heap) (dt : DepthTable) (p : eval.outcome.Place)
    (l : Usize) (g : Gathered) (vs : IdVec) :=
  body_operator_loop0 look.ctx.program.exprs.nodes look.ctx.program.exprs.slots
    look.ctx.program.definitions look.ctx.program.measures look.ctx.program.root look.ctx.annotations
    look.ctx.tables look.ctx.request h dt look.ctx.program look.ctx.annotations look.ctx.tables
    look.ctx.request look.reps freshMore g look.limit p.frame p.expr p.frame l vs none 0#usize

def Traversed (look : Look) (h : eval.heap.Heap) (dt : DepthTable) (p : eval.outcome.Place)
    (l : Usize) (g : Gathered) (vs : IdVec) (s : BodyState) :=
  bodyScan look h dt p l g vs = ok s ∧ GraphRoom vs.val.length idBytes ∧
  ((vs.val = [] ∧ s = (h,dt,freshMore,g,none)) ∨
    ∃ v r, vs.val = [v] ∧ OverRun h dt (atOf look.ctx look p l) v g r ∧
      s = (r.2.1,r.2.2.1,r.2.2.2.2,r.2.2.2.1,needOf r.1))

theorem traversed {look h dt p l g vs s} (call : bodyScan look h dt p l g vs = ok s)
    (pinned : vs.val = [] ∨ ∃ v, vs.val = [v] ∧
      ∀ r, over_list h dt (atOf look.ctx look p l) v g freshMore = ok r →
        OverRun h dt (atOf look.ctx look p l) v g r) : Traversed look h dt p l g vs s := by
  refine ⟨call,?_,?_⟩
  · exact wideRoomOf (by rcases pinned with eq | ⟨v,eq,-⟩ <;> simp [eq]) (by decide)
  have run : vs.val = [] ∨ ∃ v, vs.val = [v] ∧
      over_list h dt (atOf look.ctx look p l) v g freshMore ⦃ r =>
        OverRun h dt (atOf look.ctx look p l) v g r ⦄ := by
    rcases pinned with empty | ⟨v,one,paid⟩
    · exact .inl empty
    refine .inr ⟨v,one,?_⟩
    have pos : 0#usize < vs.len := by
      have := alloc.vec.Vec.len_val vs
      have : vs.val.length = 1 := by rw [one]; rfl
      scalar_tac
    unfold bodyScan body_operator_loop0 at call
    rw [loop] at call
    obtain ⟨cf,body,-⟩ := (bind_eq_ok ..).mp call
    simp only [body_operator_loop0.body,core.option.Option.is_none,Option.isNone_none,
      pos,↓reduceIte,Lists.vec_index_ok vs 0#usize v (by rw [one]; rfl),bind_ok] at body
    obtain ⟨r,step,-⟩ := (bind_eq_ok ..).mp body
    have eq : over_list h dt (atOf look.ctx look p l) v g freshMore = ok r := step
    rw [eq]
    exact (WP.spec_ok _).mpr (paid r eq)
  obtain ⟨state,eq,post⟩ := spec_imp_exists (body_loop_spec look.ctx look p l h dt freshMore g
    (P := fun r => ∃ v, vs.val = [v] ∧ OverRun h dt (atOf look.ctx look p l) v g r)
    (lists := vs) (by
      rcases run with empty | ⟨v,one,run⟩
      · exact .inl empty
      exact .inr ⟨v,one,WP.spec_mono run (fun _ path => ⟨v,one,path⟩)⟩))
  cases Result.ok_injective (eq.symm.trans call)
  rcases post with empty | ⟨r,⟨v,one,work⟩,same⟩
  · exact .inl empty
  exact .inr ⟨v,r,one,work,same⟩

def BodyLists (look : Look) (h : eval.heap.Heap) (dt : DepthTable) (p : eval.outcome.Place)
    (l : Usize) (val : Rep) (g : Gathered) (out : OperatorAnswer) :=
  ∃ b x vs s, eval.query.decide.may_violation val = ok b ∧
    (if b then ∃ y, FreshJoin false g y ∧ y.read {p with expr := l} = ok x else x = g) ∧
    GatherPoint x ∧ lists_of val = ok vs ∧ Traversed look h dt p l x vs s ∧
    out = (match s.2.2.2.2 with | none => .Ok ⟨s.2.2.2.1.rep,s.2.2.2.1.reads⟩
                                | some q => .Err q, s.1, s.2.1, s.2.2.1)

def BodyRun (look : Look) (h : eval.heap.Heap) (dt : DepthTable) (p : eval.outcome.Place)
    (l : Usize) (out : OperatorAnswer) :=
  body_operator look.ctx h dt look p l freshMore = ok out ∧
  ∃ ans, rep_of look {p with expr := l} = ok ans ∧
    match ans with
    | .Err q => out = (.Err q,h,dt,freshMore)
    | .Ok val => ∃ g top, FreshGathered g ∧ val.is_top = ok top ∧
      if top then out = (.Ok ⟨g.rep,g.reads⟩,h,dt,freshMore)
      else (∃ i e a, look.ctx.program.exprs.nodes.val[p.expr.val]? = some (.Map i e) ∧
        search h dt look p .Pass noFixed freshMore = ok (a,out.2) ∧
        SearchRun look p .Pass h dt (a,out.2) ∧ out.1 =
          match a with | .Err q => .Err q | .Ok y => .Ok ⟨y.rep,y.reads⟩) ∨
        ((∀ i e, look.ctx.program.exprs.nodes.val[p.expr.val]? ≠ some (.Map i e)) ∧
          BodyLists look h dt p l val g out)

variable {P : Program} {A A' : Annotations} {N : Nat}
  {w : World} {LL : Limits} {ctx : eval.context.Ctx} {h : eval.heap.Heap} {dt : DepthTable}
  {limit : Usize} {rr : ReadReps} {gs : List Place} {R : Place → ARec}
  {p : eval.outcome.Place} {Φ : Ir.Frame} {x l e : Expr} {lI : Usize}
  {L : LoopEnv} {lim bill sz : Nat}

theorem bodyLists (word : Usize.max = 2^64-1) (plan : P.queryRoom A' N ≤ roomCap)
    (E : AStepEnv w A LL ctx h dt limit rr gs R)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,x⟩)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (B : BodyRest w A LL ctx h limit rr gs R p lI Φ x l e freshMore L lim bill sz)
    (kind : ListBody x l e) (count : gs.length ≤ Pid P A' N)
    (budget : h.cells.val.length + bill ≤ Hcells P A' N)
    (storage : GivenStorage rr) {val g out}
    (mem : (⟨Φ,l⟩ : Place) ∈ gs) (rep : RepRep ctx.program.exprs.nodes.val h val (R ⟨Φ,l⟩).rep)
    (nt : ¬ MayBePresent w ⟨Φ,l⟩) (new : Gathered.new = ok g)
    (call : (do
      let b ← eval.query.decide.may_violation val
      let x ← if b then do
          let r ← final_rep
          let y ← g.join_rep r
          y.read {p with expr := lI}
        else ok g
      let vs ← lists_of val
      let (hv,dv,more,y,need) ← bodyScan ⟨ctx,rr,limit⟩ h dt p lI x vs
      match need with
      | none =>
        let a ← y.into_result
        ok (core.result.Result.Ok a,hv,dv,more)
      | some q => ok (core.result.Result.Err q,hv,dv,more)) = ok out) :
    BodyLists ⟨ctx,rr,limit⟩ h dt p lI val g out := by
  obtain ⟨b,test,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨start,add,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨vs,copy,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨hv,dv,more,y,need⟩,scan,call⟩ := (bind_eq_ok ..).mp call
  have cells := (recordCounts plan budget count).1
  have first : (if b then ∃ z, FreshJoin false g z ∧ z.read {p with expr := lI} = ok start else
      start = g) ∧ GatherBound ctx.program.exprs.nodes.val h start 1 := by
    have zero : GatherBound ctx.program.exprs.nodes.val h g 0 := GatherBound.fresh new
    cases b with
    | false =>
      cases Result.ok_injective add
      exact ⟨rfl,zero.loosen (by decide)⟩
    | true =>
      simp only [↓reduceIte] at add
      obtain ⟨r,make,add⟩ := (bind_eq_ok ..).mp add
      obtain ⟨z,join,read⟩ := (bind_eq_ok ..).mp add
      obtain ⟨work,next⟩ := freshJoin word false E.hw (by omega) zero (by decide) make join
      exact ⟨⟨z,work,read⟩,next.read read⟩
  refine ⟨b,start,vs,(hv,dv,more,y,need),test,first.1,first.2.point word (by omega) (by decide),
    copy,traversed scan ?_,?_⟩
  · obtain ⟨u,eq,values⟩ := spec_imp_exists (lists_of_spec rep)
    cases Result.ok_injective (eq.symm.trans copy)
    rcases pinned_lists (E.hA _ mem) nt (fun _ _ => qWorld_pinned E.hW (E.hg _ mem) nt)
        (repLists_nodup E.hw rep) with nil | ⟨v,ts,one,list,pin,-⟩
    · rw [nil] at values
      exact .inl (List.forall₂_nil_right_iff.mp values)
    rw [one] at values
    obtain ⟨vI,tl,val,empty,eq⟩ := List.forall₂_cons_right_iff.mp values
    rw [List.forall₂_nil_right_iff.mp empty] at eq
    exact .inr ⟨vI,eq,fun _ => overRun word plan E place hl B kind val list pin count budget storage first.2⟩
  · cases need <;> simp only [Std.uncurry_apply_pair,Gathered.into_result,bind_ok] at call <;>
      exact (Result.ok_injective call).symm

theorem bodyRun (word : Usize.max = 2^64-1) (plan : P.queryRoom A' N ≤ roomCap)
    (E : AStepEnv w A LL ctx h dt limit rr gs R)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,x⟩)
    (kind : x.bodyOp? = some (l,e)) (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (B : BodyRest w A LL ctx h limit rr gs R p lI Φ x l e freshMore L lim bill sz)
    (count : gs.length ≤ Pid P A' N) (budget : h.cells.val.length + bill ≤ Hcells P A' N)
    (storage : GivenStorage rr) {out}
    (call : body_operator ctx h dt ⟨ctx,rr,limit⟩ p lI freshMore = ok out) :
    BodyRun ⟨ctx,rr,limit⟩ h dt p lI out := by
  have rho : PlaceRep ctx.program.exprs.nodes.val h {p with expr := lI} ⟨Φ,l⟩ := ⟨place.1,hl⟩
  obtain ⟨a,get,-,someRep⟩ := spec_imp_exists (rep_of_spec (look := ⟨ctx,rr,limit⟩) E.hn E.hw E.hrr rho)
  refine ⟨call,a,get,?_⟩
  unfold body_operator at call
  rw [get,bind_ok] at call
  cases a with
  | Err q =>
    simp only [branch_err',from_residual_err',bind_ok] at call
    exact (Result.ok_injective call).symm
  | Ok val =>
    obtain ⟨mem,rep⟩ := someRep val rfl
    simp only [branch_ok',bind_ok] at call
    obtain ⟨g,new,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨top,test,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨g,top,freshGathered word new,test,?_⟩
    cases top with
    | true =>
      simp only [↓reduceIte,Gathered.into_result,bind_ok] at call
      exact (Result.ok_injective call).symm
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at call
      have hop := place.2
      change ExprRep ctx.program.exprs.nodes.val p.expr.val x at hop
      rcases bodyOp_cases kind with rfl | other
      · cases hop with
        | map slot _ _ =>
          rw [Lists.vec_index_ok _ _ _ slot,bind_ok] at call
          simp only [lift,bind_ok] at call
          obtain ⟨⟨r,hv,dv,more⟩,step,call⟩ := (bind_eq_ok ..).mp call
          have path := mapRun word plan E (B.hMap rfl) place count budget step
          cases r <;> simp only [Std.uncurry_apply_pair,branch_ok',branch_err',from_residual_err',
            bind_ok,Gathered.into_result] at call <;> cases Result.ok_injective call <;>
            exact .inl ⟨_,_,_,slot,step,path,rfl⟩
      obtain ⟨b,eq,iff⟩ := spec_imp_exists (QueryTable.rep_is_top_spec rep)
      cases Result.ok_injective (eq.symm.trans test)
      have nt : ¬ MayBePresent w ⟨Φ,l⟩ := fun yes =>
        Bool.false_ne_true (iff.mpr ((E.hA _ mem).top.mpr yes))
      refine .inr ⟨?_,?_⟩
      · intro i j
        rcases other with (rfl | ⟨d,rfl⟩ | ⟨ty,rfl⟩ | rfl) | rfl | rfl | rfl
        all_goals
          cases hop
          change ctx.program.exprs.nodes.val[p.expr.val]? ≠ _
          intro eq
          grind
      apply bodyLists word plan E place hl B other count budget storage mem rep nt new
      rcases other with (rfl | ⟨d,rfl⟩ | ⟨ty,rfl⟩ | rfl) | rfl | rfl | rfl
      all_goals
        cases hop
        rw [s1_node_index ctx p _ (by assumption),bind_ok] at call
        exact call

end Lemma.Machine.GlobalBytes
