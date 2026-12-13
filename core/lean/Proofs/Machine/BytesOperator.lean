module
public import Proofs.Machine.BytesMemberOperands
public import Proofs.Query.ComputeReads

/-! Dispatch and storage of the private operator call before the world copies its result. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.QuerySearch Lemma.Link.RoomLedger Lemma.Link.QueryWorld Lemma.Link.QueryAStep
open Lemma.eval.query.astep Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine
namespace GlobalBytes

def FreshGathered (g : Gathered) := Gathered.new = ok g ∧
  RepSets Retained g.rep ∧ SeenStorage g.reads g.seen

theorem freshGathered (word : Usize.max = 2^64-1) {g} (call : Gathered.new = ok g) :
    FreshGathered g := by
  obtain ⟨s,new,-⟩ := spec_imp_exists QueryTable.idSet_new_spec
  obtain ⟨t,init,empty,-⟩ := keyTable_new_ok
  have kept := (freshReads word new).2
  have path := indexHistory word init .refl (by rw [empty]; exact Nat.zero_le _)
  refine ⟨call,?_⟩
  simp only [Gathered.new,Rep.empty,Parts.empty,new,init,bind_ok] at call
  cases Result.ok_injective call
  exact ⟨⟨kept,kept,kept⟩,graphRoom (by change VecFits 0 placeBytes; unfold VecFits; decide)
    (by decide),t,init,path⟩

def Delivered (out : core.result.Result Gathered eval.outcome.Place)
    (answer : core.result.Result AResult eval.outcome.Place) : Prop :=
  match out with
  | .Err q => answer = .Err q
  | .Ok g => answer = .Ok ⟨g.rep,g.reads⟩ ∧ RepSets Retained g.rep ∧ SeenStorage g.reads g.seen

theorem delivered {look p mode h dt g hv dv v}
    (path : SearchRun look p mode h dt (.Ok g,hv,dv,v)) :
    Delivered (.Ok g) (.Ok ⟨g.rep,g.reads⟩) := by
  obtain ⟨L,paid,y,miss,-,-,-,-,-,⟨m,c,t,-,last⟩,exit⟩ := path
  rcases exit with ⟨-,eq,-⟩ | ⟨q,-,eq,-⟩
  · cases eq
    exact ⟨rfl,last.nested,last.reads⟩
  · cases eq

def Ordinary (look : Look) (h : eval.heap.Heap) (dt : DepthTable) (p : eval.outcome.Place)
    (mode : eval.query.astep.Mode) (r : OperatorAnswer) : Prop :=
  ∃ out, search h dt look p mode noFixed freshMore = ok (out,r.2) ∧
    SearchRun look p mode h dt (out,r.2) ∧ Delivered out r.1

theorem joinGrowth {nodes h g rs u} (initial : GatherBound nodes h g (2^55))
    (len : rs.val.length ≤ 2^56) (call : g.join_loop rs 0#usize = ok u) :
    ReadGrowth g u ∧ GatherBound nodes h u graphLimit := by
  unfold Gathered.join_loop at call
  refine QueryCanon.loop_ok_inv
    (fun z : Gathered × Usize => ReadGrowth g z.1 ∧
      GatherBound nodes h z.1 (2^55 + z.2.val) ∧ z.2.val ≤ rs.val.length)
    (fun y => ReadGrowth g y ∧ GatherBound nodes h y graphLimit) ?_
    ⟨⟨rfl,.refl,List.prefix_refl _⟩,by simpa using initial,by simp⟩ call
  rintro ⟨x,j⟩ ⟨⟨eq,path,pre⟩,bound,le⟩ r body
  change Gathered.join_loop.body rs x j = ok r at body
  dsimp only [Gathered.join_loop.body] at body
  dsimp only at bound le
  split at body
  · obtain ⟨p,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨y,read,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨k,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    obtain ⟨same,ins,next,-⟩ := readGrowth read
    obtain ⟨i,add,hk⟩ := usize_add_ok (x := j) (y := 1#usize) (by scalar_tac)
    cases Result.ok_injective (inc.symm.trans add)
    have step : k.val = j.val + 1 := by simpa using hk
    refine ⟨⟨same.trans eq,path.trans ins,pre.trans next⟩,?_,by dsimp only; scalar_tac⟩
    simpa only [step,Nat.add_assoc] using bound.read read
  · cases Result.ok_injective body
    have cap : 2^55 + j.val ≤ graphLimit := by unfold graphLimit; omega
    exact ⟨⟨eq,path,pre⟩,bound.rep,bound.made,bound.reads.trans cap,bound.table.trans cap⟩

theorem madeJoin (word : Usize.max = 2^64-1) {nodes h base g v u}
    (wf : WfHeap nodes h) (cells : h.cells.val.length ≤ 2^55) (ext : HeapExtends base h)
    (made : GatherBound nodes h g (2^55)) (other : ∃ a, RepRep nodes base v.rep a)
    (len : v.reads.val.length ≤ 2^56) (call : g.join v = ok u) :
    GatherPoint u ∧ Inserts g.seen u.seen ∧ g.reads.val <+: u.reads.val := by
  unfold Gathered.join at call
  obtain ⟨r,join,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨a,rep⟩ := other
  have joined := made.join word wf cells (repRep_mono ext rep) join
  obtain ⟨⟨-,path,pre⟩,last⟩ := joinGrowth joined len call
  exact ⟨last.point word cells le_rfl,path,pre⟩

def Projection (look : Look) (h : eval.heap.Heap) (dt : DepthTable) (p : eval.outcome.Place)
    (e l : Usize) (r : OperatorAnswer) : Prop :=
  ∃ a x v, search h dt look p .Pass noFixed freshMore = ok (a,x,r.2.2.1,v) ∧
    SearchRun look p .Pass h dt (a,x,r.2.2.1,v) ∧
    match a with
    | .Err q => r.1 = .Err q ∧ r.2.1 = x ∧ r.2.2.2 = v
    | .Ok g => v = freshMore ∧ ∃ b,
      abstract_member look.ctx x look.reps p v = ok (b,r.2.1,r.2.2.2) ∧
      MemberStorage look.ctx.program.exprs.nodes.val h look.ctx x look.reps p e l b r.2.1 r.2.2.2 ∧
      match b with
      | .Err q => r.1 = .Err q
      | .Ok z => ∃ u, g.join z = ok u ∧ GatherPoint u ∧ Inserts g.seen u.seen ∧
          g.reads.val <+: u.reads.val ∧ r.1 = .Ok ⟨u.rep,u.reads⟩

theorem searchSuccess {look p mode h dt g hv dv v}
    (path : SearchRun look p mode h dt (.Ok g,hv,dv,v)) :
    v = freshMore ∧ WfHeap look.ctx.program.exprs.nodes.val hv ∧
    hv.cells.val.length ≤ 2^55 ∧ HeapExtends h hv ∧
    GatherBound look.ctx.program.exprs.nodes.val hv g (2^55) := by
  obtain ⟨L,paid,y,miss,rfl,nodes,limit,dom,fixed,⟨m,c,t,trace,room⟩,exit⟩ := path
  rcases exit with ⟨-,eq,same⟩ | ⟨q,-,eq,-⟩
  · cases eq
    obtain ⟨⟨ext,wf,-,-,-,final,-⟩,-,made⟩ := trace.last
    obtain ⟨a,rs,any,ms,hg,-,read,-⟩ := (final rfl).1
    have sub : rs ⊆ L.fixedL.map (·.place) ++ L.ps := by
      intro ρ mem
      obtain ⟨fs,qs,o,hv,hk,-,hq⟩ := (read ρ).mp mem
      exact dom fs qs o hv.1 hk ρ hq
    have len := hg.2.1.2.1.length_le_of_subset sub
    simp only [fixed,List.map_nil,List.nil_append] at len
    rw [← nodes]
    exact ⟨same,wf,room.buffers.cells,ext,⟨a,hg.1⟩,made.1,
      hg.2.1.1.length_eq.le.trans (len.trans limit),(seenRep_entries hg.2.1).trans (len.trans limit)⟩
  · cases eq

theorem directKind {n mode} (kind : directMode n = some mode) :
    searchNode n = some mode ∨ ∃ e l ds ty, n = .Project e l ds ty ∧ mode = .Pass := by
  cases n <;> first | exact .inl kind | (cases kind; exact .inr ⟨_,_,_,_,rfl,rfl⟩)

def JunctionCall (look : Look) (h : eval.heap.Heap) (dt : DepthTable)
    (p : eval.outcome.Place) (es : alloc.vec.Vec Usize) (b : Bool) (r : OperatorAnswer) : Prop :=
  ∃ v ps g a y, eval.reads.places_of p.frame es.deref = ok v ∧ distinct v.deref = ok ps ∧
    (GraphRoom v.val.length placeBytes ∧ ∃ t, SeenStorage ps t) ∧
    FreshGathered g ∧ lists.junction h look none ps.deref b g = ok (a,r.2.1,y) ∧
    r.2.2 = (dt,freshMore) ∧
    r.1 = match a with | .Err q => .Err q | .Ok _ => .Ok ⟨y.rep,y.reads⟩

def Handoff (look : Look) (h : eval.heap.Heap) (dt : DepthTable) (p : eval.outcome.Place)
    (r : OperatorAnswer) (n : ir.program.Node) : Prop :=
  match n with
  | .Map l _ | .Filter l _ | .Sort l _ _ | .Find l _ | .Any l _ | .All l _
  | .Sum l _ _ | .Product l _ => lists.body_operator look.ctx h dt look p l freshMore = ok r
  | .First l | .Last l => lists.end look.ctx h dt look p l freshMore = ok r
  | .Unique l | .Index l =>
    lists.keyed look.ctx h look p l = ok (r.1,r.2.1) ∧ r.2.2 = (dt,freshMore)
  | .Lookup _ _ => lists.lookup look.ctx h dt look p freshMore = ok r
  | .And es => JunctionCall look h dt p es false r
  | .Or es => JunctionCall look h dt p es true r
  | .Prim .. | .Range .. | .Lower .. | .Upper .. | .Member .. | .Violate .. | .SizeOf .. =>
    ∃ fold, strict_fold look.ctx h dt look.limit look.reps p fold = ok (r.1,r.2.1,r.2.2.1) ∧
      r.2.2.2 = freshMore
  | _ => False

theorem handoff (word : Usize.max = 2^64-1) {ctx h dt limit rr p n r}
    (elem : is_element ctx h p = ok false) (slot : ctx.program.exprs.nodes.val[p.expr.val]? = some n)
    (other : directMode n = none) (bound : OperandLimit n)
    (call : abstract_step ctx h dt limit rr p freshMore = ok r) :
    Handoff ⟨ctx,rr,limit⟩ h dt p r n := by
  cases n <;> cases other
  all_goals try first
    | exact (abstract_step_body elem slot rfl).symm.trans call
    | exact (abstract_step_end (first := true) elem slot).symm.trans call
    | exact (abstract_step_end (first := false) elem slot).symm.trans call
    | exact (abstract_step_lookup elem slot).symm.trans call
  all_goals
    unfold abstract_step at call
    simp only [elem,bind_ok,Bool.false_eq_true,↓reduceIte,s1_node_index ctx p _ slot] at call
  case Unique | Index =>
    obtain ⟨⟨a,hv⟩,key,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨key,rfl⟩
  case And | Or =>
    obtain ⟨v,places,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨ps,uniq,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨g,new,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨a,hv,y⟩,scan,call⟩ := (bind_eq_ok ..).mp call
    cases a <;> simp only [Std.uncurry_apply_pair,branch_ok',branch_err',from_residual_err',
      bind_ok,Gathered.into_result] at call <;> cases Result.ok_injective call <;>
      exact ⟨v,ps,g,_,y,places,uniq,distinctStorage word places uniq bound,
        freshGathered word new,scan,rfl,rfl⟩
  all_goals obtain ⟨folded,make,call⟩ := (bind_eq_ok ..).mp call
  case SizeOf =>
    obtain ⟨b,-,make⟩ := (bind_eq_ok ..).mp make
    obtain ⟨u,-,make⟩ := (bind_eq_ok ..).mp make
    obtain ⟨j,-,make⟩ := (bind_eq_ok ..).mp make
    obtain ⟨d,-,make⟩ := (bind_eq_ok ..).mp make
    obtain ⟨row,-,make⟩ := (bind_eq_ok ..).mp make
    cases row with
    | none => exact (fail_not_ok make).elim
    | some e =>
      obtain ⟨ids,-,make⟩ := (bind_eq_ok ..).mp make
      obtain ⟨v,-,make⟩ := (bind_eq_ok ..).mp make
      cases Result.ok_injective make
      obtain ⟨⟨a,hv,dv⟩,step,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      exact ⟨_,step,rfl⟩
  case Lower | Upper | Range | Member =>
    obtain ⟨ids,-,make⟩ := (bind_eq_ok ..).mp make
    obtain ⟨v,-,make⟩ := (bind_eq_ok ..).mp make
    cases Result.ok_injective make
    obtain ⟨⟨a,hv,dv⟩,step,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨_,step,rfl⟩
  all_goals
    obtain ⟨v,-,make⟩ := (bind_eq_ok ..).mp make
    cases Result.ok_injective make
    obtain ⟨⟨a,hv,dv⟩,step,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨_,step,rfl⟩

def OperatorStorage (ctx : eval.context.Ctx) (h : eval.heap.Heap) (dt : DepthTable)
    (limit : Usize) (rr : ReadReps) (p : eval.outcome.Place) (r : OperatorAnswer) : Prop :=
  GivenStorage rr ∧
    ((is_element ctx h p = ok true ∧ ∃ g, FreshGathered g ∧
      r = (.Ok ⟨g.rep,g.reads⟩,h,dt,freshMore)) ∨
    (is_element ctx h p = ok false ∧ ∃ n, ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧
      match directMode n with
      | some mode =>
        (searchNode n = some mode ∧ Ordinary ⟨ctx,rr,limit⟩ h dt p mode r) ∨
        ∃ e l ds ty, n = .Project e l ds ty ∧ mode = .Pass ∧
          Projection ⟨ctx,rr,limit⟩ h dt p e l r
      | none => Handoff ⟨ctx,rr,limit⟩ h dt p r n))

theorem operatorStorage (word : Usize.max = 2^64-1) {P : Program} {A N}
    (plan : P.queryRoom A N ≤ roomCap) {ctx h dt limit rr p r count}
    (storage : GivenStorage rr) (path : Dispatch ctx h dt limit rr p count (Hcells P A N))
    (cap : count ≤ Pid P A N) (call : abstract_step ctx h dt limit rr p freshMore = ok r) :
    OperatorStorage ctx h dt limit rr p r := by
  refine ⟨storage,?_⟩
  cases path with
  | element elem =>
    rw [abstract_step_element elem] at call
    obtain ⟨g,new,call⟩ := (bind_eq_ok ..).mp call
    simp only [Gathered.into_result,bind_ok] at call
    exact .inl ⟨elem,g,freshGathered word new,(Result.ok_injective call).symm⟩
  | operator elem slot other bound =>
    refine .inr ⟨elem,_,slot,?_⟩
    rw [other]
    exact handoff word elem slot other bound call
  | search launch =>
    obtain ⟨n,mode,L,lim,paid,elem,slot,kind,H,C,sched,rfl,len,fixed,logical,wf,small,depth,dom,budget⟩ := launch
    refine .inr ⟨elem,n,slot,?_⟩
    rw [kind]
    have schedule : SearchSchedule L paid := sched.imp_right Or.inr
    have space (s) (inv : LoopInvAt L paid s) := searchBuffers plan s inv schedule H.wit dom
      (by rw [fixed]; decide) (by rw [logical]; decide) (len.le.trans cap) budget
    have places := len.le.trans (cap.trans (limitsFit plan).places)
    rcases directKind kind with plain | ⟨e,l,ds,ty,rfl,rfl⟩
    · refine .inl ⟨plain,?_⟩
      rw [abstract_step_search elem slot plain] at call
      simp only [searchRule,lift,bind_ok] at call
      obtain ⟨⟨a,hv,dv,v⟩,step,call⟩ := (bind_eq_ok ..).mp call
      have run := searchRun (look := ⟨ctx,rr,limit⟩) word H C space places dom fixed logical wf small depth step
      cases a with
      | Err q =>
        simp only [Std.uncurry_apply_pair,branch_err',bind_ok,from_residual_err'] at call
        cases Result.ok_injective call
        exact ⟨_,step,run,rfl⟩
      | Ok g =>
        simp only [Std.uncurry_apply_pair,branch_ok',bind_ok,Gathered.into_result] at call
        cases Result.ok_injective call
        exact ⟨_,step,run,delivered run⟩
    refine .inr ⟨e,l,ds,ty,rfl,rfl,?_⟩
    rw [abstract_step_project elem slot] at call
    simp only [projectRule,lift,bind_ok] at call
    obtain ⟨⟨a,hv,dv,v⟩,step,call⟩ := (bind_eq_ok ..).mp call
    have run := searchRun (look := ⟨ctx,rr,limit⟩) word H C space places dom fixed logical wf small depth step
    cases a with
    | Err q =>
      simp only [Std.uncurry_apply_pair,branch_err',bind_ok,from_residual_err'] at call
      cases Result.ok_injective call
      exact ⟨_,_,_,step,run,rfl,rfl,rfl⟩
    | Ok g =>
      obtain ⟨rfl,wfAfter,afterCells,ext,made⟩ := searchSuccess run
      simp only [Std.uncurry_apply_pair,branch_ok',bind_ok] at call
      obtain ⟨⟨ans,hh,more⟩,member,call⟩ := (bind_eq_ok ..).mp call
      have base : L.heap0.cells.val.length ≤ Hcells P A N := by omega
      have cells := (recordCounts plan base (Nat.zero_le _)).1
      have stored := memberStorage word wf cells H.repsRep storage slot member
      rw [← H.nodes] at stored
      cases ans with
      | Err q =>
        simp only [Std.uncurry_apply_pair,branch_err',bind_ok,from_residual_err'] at call
        cases Result.ok_injective call
        exact ⟨_,_,_,step,run,rfl,_,member,stored,rfl⟩
      | Ok z =>
        simp only [Std.uncurry_apply_pair,branch_ok',bind_ok,Gathered.into_result] at call
        obtain ⟨u,join,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        obtain ⟨rep,len⟩ := memberResult stored
        obtain ⟨created,path,pre⟩ := madeJoin word wfAfter afterCells ext made rep len join
        exact ⟨_,_,_,step,run,rfl,_,member,stored,u,join,created,path,pre,rfl⟩

def readCosts : ReadCosts where
  operator := OperatorStorage
  places n := GraphRoom n placeBytes
  table := GivenStorage
  copied V r := RecordStorage V r ∧ RecordSets Retained r
  result src r := RepRoom src ∧ RepRoom r ∧ RepSets Retained r
  ids := Retained
  rule := RuleStorage

variable {P : Program} {A : Annotations} {N : Nat}

theorem givenPush (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap)
    {rr V h rc p next nodes gs R} (prior : GivenStorage rr) (child : ChildRecord V h rc)
    (call : ReadReps.give rr p rc.rep = ok next) (rep : ReadRepsRep nodes h next gs R)
    (count : gs.length ≤ Pid P A N) : readCosts.copied V rc ∧ GivenStorage next := by
  have copy := copiedRecord word child
  have buffers := readBuffersOf rep plan count child.1
  obtain ⟨first,new,path⟩ := prior.index
  have cap := (seenRep_entries rep.1).trans (count.trans (limitsFit plan).places)
  unfold ReadReps.give at call
  obtain ⟨⟨added,t⟩,ins,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨u,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨places,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨reps,push,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  refine ⟨copy,buffers,graphRoom buffers.1.1 (by decide),graphRoomWide buffers.2.1 (by decide),
    ⟨first,new,indexHistory word new (.step path.1 ins) (cap.trans (by decide))⟩,?_⟩
  intro r mem
  change r ∈ reps.val at mem
  rw [Replay.vec_push_ok_val push] at mem
  rcases List.mem_append.mp mem with old | given
  · exact prior.nested r old
  cases List.mem_singleton.mp given
  exact copy.2.1

theorem readFunding (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap) :
    ReadFunding P A N readCosts where
  operator := operatorStorage word plan
  plan := plan
  places le := wideRoomOf (le.trans (limitsFit plan).places) (by decide)
  fresh := givenNew word
  give := givenPush word plan
  result source cells copy rep := by
    have cap := (recordCounts plan cells (Nat.zero_le _)).1
    have room := repRoom_of_rep rep (cap.trans (by decide))
    exact ⟨repRoom_of_rep source (cap.trans (by decide)),room,retainRep word room (repStart copy)⟩
  empty new := (freshReads word new).2
  insert prior call rep count := by
    obtain ⟨first,new,path⟩ := prior.2
    obtain ⟨xs,ids,bound,-⟩ := rep
    exact retained word (count.trans (limitsFit plan).places) ⟨xs,ids,bound⟩
      ⟨first,new,path.1.trans (single call)⟩
  start rep reads fresh := ⟨rep.2.1,rep.2.2,reads,fresh,fresh⟩
  next prior call size := by
    obtain ⟨rep,reads,elems⟩ := ruleBuilt prior call
    obtain ⟨cells,nodes,ps,C,S,E,F,count,hr,⟨xs,hs,ids,-⟩,⟨ts,ht,bound,-⟩,⟨fs,hf,fids,-⟩⟩ := size
    have cap := (recordCounts plan cells count).1
    have room := repRoom_of_rep hr (cap.trans (by decide))
    have slots := count.trans (limitsFit plan).places
    exact ⟨room,retainRep word room rep,retained word slots ⟨xs,hs,ids⟩ reads,
      retainSet word (setRoom_of_count ht ((thunksOf_length ht bound).trans (cap.trans (by decide)))) elems.1,
      retained word slots ⟨fs,hf,fids⟩ elems.2⟩

end GlobalBytes
end Lemma.Machine
