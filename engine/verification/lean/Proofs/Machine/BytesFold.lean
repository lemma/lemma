module
public import Proofs.Machine.BytesMemberOperands
public import Proofs.Query.ComputeReads

/-! Storage of strict folds, including abandoned accumulators and the local values search. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Ir.AbsStep
open Lemma.Link.QuerySearch Lemma.Link.RoomLedger Lemma.Link.QueryWorld Lemma.Link.QueryAStep
open Lemma.eval.query.astep Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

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

theorem prefixSuccess {seed look p mode h dt g hv dv v}
    (path : PrefixRun seed look p mode h dt (.Ok g,hv,dv,v)) :
    v = freshMore ∧ WfHeap look.ctx.program.exprs.nodes.val hv ∧
    hv.cells.val.length ≤ 2^55 ∧ HeapExtends h hv ∧
    GatherBound look.ctx.program.exprs.nodes.val hv g (seed.val.length + 2^55) := by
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
    rw [List.length_append,List.length_map,← fixed.2.1.length_eq,← fixed.1] at len
    have cap := len.trans (Nat.add_le_add_left limit _)
    rw [← nodes]
    exact ⟨same,wf,room.buffers.cells,ext,⟨a,hg.1⟩,made.1,
      hg.2.1.1.length_eq.le.trans cap,(seenRep_entries hg.2.1).trans cap⟩
  · cases eq

theorem searchSuccess {look p mode h dt g hv dv v}
    (path : SearchRun look p mode h dt (.Ok g,hv,dv,v)) :
    v = freshMore ∧ WfHeap look.ctx.program.exprs.nodes.val hv ∧
    hv.cells.val.length ≤ 2^55 ∧ HeapExtends h hv ∧
    GatherBound look.ctx.program.exprs.nodes.val hv g (2^55) := by
  simpa only [show noFixed.val.length = 0 from rfl,Nat.zero_add] using prefixSuccess path

theorem GatherBound.extend {nodes h g n hv} (bound : GatherBound nodes h g n)
    (ext : HeapExtends h hv) : GatherBound nodes hv g n := by
  obtain ⟨a,rep⟩ := bound.rep
  exact ⟨⟨a,repRep_mono ext rep⟩,bound.made,bound.reads,bound.table⟩

def replaceParts (g : Gathered) (top : Bool) (parts : Parts) : Gathered :=
  {g with rep := if top then .Top parts else .Plain true parts, any := true}

theorem GatherBound.replace {nodes h g n parts} (bound : GatherBound nodes h g n)
    (top : Bool) (empty : Parts.empty = ok parts) :
    GatherBound nodes h (replaceParts g top parts) n := by
  obtain ⟨z,init,rep⟩ := spec_imp_exists (QueryTable.parts_empty_spec nodes h)
  cases Result.ok_injective (empty.symm.trans init)
  refine ⟨?_,⟨?_,bound.made.2⟩,bound.reads,bound.table⟩
  · cases top
    · exact ⟨.plain true AParts.empty,rfl,rep⟩
    · exact ⟨.top AParts.empty,rep⟩
  · cases top <;> exact Creator.emptyParts _ empty

inductive FoldReads (ops : ReadVec) (start : Gathered) : Gathered → Usize → Prop where
  | startAt : GatherPoint start → FoldReads ops start start 0#usize
  | read {x i y j p} : FoldReads ops start x i →
      strict_fold_loop1.body ops x i = ok (.cont (y,j)) →
      ops.val[i.val]? = some p → x.read p = ok y → GatherPoint y →
      FoldReads ops start y j

theorem foldReads (word : Usize.max = 2^64-1) {nodes n} {h : eval.heap.Heap} {g} {ops : ReadVec} {y}
    (cells : h.cells.val.length ≤ 2^55) (bound : GatherBound nodes h g n)
    (len : n + ops.val.length ≤ graphLimit) (call : strict_fold_loop1 ops g 0#usize = ok y) :
    ∃ i : Usize, i.val = ops.val.length ∧ FoldReads ops g y i ∧ GatherPoint y ∧ GatherBound nodes h y (n + ops.val.length) := by
  unfold strict_fold_loop1 at call
  refine QueryCanon.loop_ok_inv
    (fun z : Gathered × Usize => FoldReads ops g z.1 z.2 ∧ GatherBound nodes h z.1 (n + z.2.val) ∧
      z.2.val ≤ ops.val.length)
    (fun u => ∃ i : Usize, i.val = ops.val.length ∧ FoldReads ops g u i ∧ GatherPoint u ∧ GatherBound nodes h u (n + ops.val.length)) ?_
    ⟨.startAt (bound.point word cells (by omega)),by simpa using bound,by simp⟩ call
  rintro ⟨x,i⟩ ⟨prior,b,le⟩ out body
  change strict_fold_loop1.body ops x i = ok out at body
  have edge := body
  dsimp only [strict_fold_loop1.body] at body
  dsimp only at prior b le
  split at body
  · have lt : i.val < ops.val.length := by scalar_tac
    obtain ⟨p,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨u,read,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    obtain ⟨k,add,hk⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
    cases Result.ok_injective (inc.symm.trans add)
    have step : j.val = i.val + 1 := by simpa using hk
    have next := b.read read
    exact ⟨.read prior edge ((vec_index_usize_eq_ok_iff ..).mp get) read
      (next.point word cells (by omega)),by simpa only [step,Nat.add_assoc] using next,by dsimp only; omega⟩
  · cases Result.ok_injective body
    exact ⟨i,by scalar_tac,prior,b.point word cells (by omega),by rwa [show ops.val.length = i.val by scalar_tac]⟩

def FoldDelivery (ops : ReadVec) (g : Gathered) (a : core.result.Result AResult eval.outcome.Place) :=
  GatherPoint g ∧ ∃ y, (if g.any then strict_fold_loop1 ops g 0#usize = ok y ∧
    ∃ i : Usize, i.val = ops.val.length ∧ FoldReads ops g y i else y = g) ∧
    GatherPoint y ∧ a = .Ok ⟨y.rep,y.reads⟩

def FoldValues (look : Look) (p : eval.outcome.Place) (h : eval.heap.Heap) (dt : DepthTable)
    (g : Gathered) (hv : eval.heap.Heap) (dv : DepthTable) (y : Gathered) :=
  ∃ values more r, search h dt look p .Values noFixed freshMore = ok (.Ok values,hv,dv,more) ∧
    SearchRun look p .Values h dt (.Ok values,hv,dv,more) ∧ more = freshMore ∧
    g.rep.join values.rep = ok r ∧ JoinWork g.rep values.rep ∧
    y = {g with rep := r, any := g.any || values.any}

def FoldMade (look : Look) (p : eval.outcome.Place) (h : eval.heap.Heap) (dt : DepthTable)
    (g : Gathered) (top fin vals violate : Bool) (hv : eval.heap.Heap) (dv : DepthTable)
    (y : Gathered) : Prop :=
  if top then ∃ parts, Parts.empty = ok parts ∧ (hv,dv,y) = (h,dt,replaceParts g true parts)
  else ∃ x, (if fin then ∃ parts, Parts.empty = ok parts ∧ x = replaceParts g false parts
              else x = g) ∧ GatherPoint x ∧
    if vals then
      if violate then ∃ parts, Parts.empty = ok parts ∧ (hv,dv,y) = (h,dt,replaceParts x false parts)
      else FoldValues look p h dt x hv dv y
    else (hv,dv,y) = (h,dt,x)

def FoldRun (look : Look) (h : eval.heap.Heap) (dt : DepthTable) (p : eval.outcome.Place)
    (fold : Fold) (r : OperatorAnswer) : Prop :=
  ∃ empty top fin vals need, strict_fold_loop0 look.reps fold.operands false false false true none
      0#usize = ok (empty,top,fin,vals,need) ∧
    match need with
    | some q => r = (.Err q,h,dt,freshMore)
    | none => ∃ g, FreshGathered g ∧
      if empty then r = (.Ok ⟨g.rep,g.reads⟩,h,dt,freshMore)
      else ∃ y, FoldMade look p h dt g top fin vals fold.violate r.2.1 r.2.2.1 y ∧
        FoldDelivery fold.operands y r.1

def FoldCall (look : Look) (h : eval.heap.Heap) (dt : DepthTable) (p : eval.outcome.Place)
    (r : OperatorAnswer) (n : ir.program.Node) : Prop :=
  ∃ ids, ∃ fold : Fold, FoldIds look.ctx h p ids fold.violate n ∧
    eval.reads.places_of p.frame ids.deref = ok fold.operands ∧
    GraphRoom ids.val.length idBytes ∧ GraphRoom fold.operands.val.length placeBytes ∧
    strict_fold look.ctx h dt look.limit look.reps p fold = ok (r.1,r.2.1,r.2.2.1) ∧
    r.2.2.2 = freshMore ∧ FoldRun look h dt p fold r

variable {P : Program} {A : Annotations} {N : Nat}
  {B : Annotations} {LL : Limits} {w : World} {ctx : eval.context.Ctx}
  {h : eval.heap.Heap} {dt : DepthTable} {limit : Usize} {rr : ReadReps}
  {gs : List Place} {R : Place → ARec} {p : eval.outcome.Place} {π : Place}
  {ops : List Place} {cost lim : Nat}

theorem foldLength (F : FoldPrem stepAtAll B LL w ctx h dt limit rr gs R p π ops cost lim) :
    ops.length ≤ 2^28 := by
  have source := F.hfo
  have site := F.hx
  have count := F.hR.1.2.2.1.2.2.2.2.2.2.2.1 π.expr
  obtain ⟨Φ,x⟩ := π
  cases x <;> simp [foldOperands,Option.bind_eq_some_iff,Option.map_eq_some_iff] at source
  case sizeOf => obtain ⟨d,-,e,-,rfl⟩ := source; simp
  all_goals subst ops; simp [Expr.parts] at site count ⊢
  all_goals exact count site

theorem foldSearch (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap)
    (F : FoldPrem stepAtAll B LL w ctx h dt limit rr gs R p π ops cost lim)
    (cap : gs.length ≤ Pid P A N)
    (budget : h.cells.val.length + foldGrowth R π ops (foldEnv ctx h w R gs π ops cost) ≤ Hcells P A N)
    {v : ReadVec} {fin vals} (operands : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) v.val ops)
    (scan : strict_fold_loop0 rr v false false false true none 0#usize =
      ok (false,false,fin,vals,none))
    (maker : foldViolate π.expr = false) :
    ∃ values hv dv more, search h dt ⟨ctx,rr,limit⟩ p .Values noFixed freshMore = ok (.Ok values,hv,dv,more) ∧
      SearchRun ⟨ctx,rr,limit⟩ p .Values h dt (.Ok values,hv,dv,more) := by
  obtain ⟨flags,eq,done,-⟩ := spec_imp_exists (strict_fold_loop0_spec F.hn F.hWf.2.2.1 F.hreps operands)
  cases Result.ok_injective (eq.symm.trans scan)
  obtain ⟨given,flags⟩ := done rfl
  simp only [foldFlags,Prod.mk.injEq] at flags
  have full : readPrefix gs R ops = ops := by
    rcases readPrefix_self_or_stop (gs := gs) (R := R) ops with eq | ⟨q,mem,stop⟩
    · exact eq
    have empty : ((readPrefix gs R ops).map fun ρ => (R ρ).rep).any ARep.isEmptyB = true :=
      List.any_eq_true.mpr ⟨_,List.mem_map_of_mem mem,stop.2⟩
    exact (Bool.false_ne_true (flags.1.trans empty)).elim
  rw [full] at given flags
  have gate : FoldGate R π ops := ⟨maker,flags.2.1.symm⟩
  let L := foldEnv ctx h w R gs π ops cost
  have input := StepInput.of_representable F.hR
  have H := foldLoopHyp stepAtAll F.hH F.hann F.hC F.hWf input F.hδ F.hn F.hreps F.hlimit
    F.hfo F.hp F.hfam F.hfits F.hx F.hsz F.hA F.hg F.hgπ F.hRF F.hcost F.hCost F.hCostN
    (F.hroomL gate) (.of_wide F.hLim) gate.2
  have bill : L.heap0.cells.val.length + uniformCharge L L.T + unheld L.nodes L.heap0 L.Ob ≤ Hcells P A N := by
    rw [foldGrowth,ite_eq_left gate] at budget
    change h.cells.val.length + L.T * (cost + 5) + unheld _ _ [] ≤ _
    rw [unheld_nil,Nat.add_zero]
    exact budget
  have dom : DoneDom L := doneDom_stepRes rfl
  have space (s) (inv : LoopInvAt L (uniformCharge L) s) :=
    searchBuffers plan s inv (.inl rfl) H.wit dom (by exact Nat.zero_le _)
      (by exact Nat.zero_le _) cap bill
  obtain ⟨⟨a,hv,dv,more⟩,call,values,okv,-⟩ := spec_imp_exists
    (strict_fold_hs stepAtAll F.hH F.hann F.hC F.hWf input F.hδ F.hn F.hcs F.hD F.hreps F.hlimit
      F.hfo F.hp F.hfam F.hfits F.hx F.hsz F.hA F.hg F.hgπ F.hRF F.hcost F.hCost F.hCostN
      F.hroomL (.of_wide F.hLim) maker given gate.2)
  change a = .Ok values at okv
  subst a
  exact ⟨values,hv,dv,more,call,searchRun (look := ⟨ctx,rr,limit⟩) word H
    (uniform_searchCharge _ _ _) (rawLeaves (StepInput.of_representable F.hR) F.hx (.inr (folded_of_operands F.hfo)))
    (visitOther ⟨w.ctx,F.hC.1,input.1,
      .of_wide F.hR.1.1 input.1.2.1.2.1,F.hH.setup.planned.haccepted.htyped.2.1⟩
      (rawSite (StepInput.of_representable F.hR) F.hx F.hp.2) F.hp.2 (by
      have folded := folded_of_operands F.hfo
      cases eq : π.expr <;> rw [eq] at folded <;> trivial)) space
    (cap.trans (limitsFit plan).places) dom rfl rfl F.hWf.2.2.1 F.hcs F.hD call⟩

theorem foldRun (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap)
    (F : FoldPrem stepAtAll B LL w ctx h dt limit rr gs R p π ops cost lim)
    (cap : gs.length ≤ Pid P A N)
    (budget : h.cells.val.length + foldGrowth R π ops (foldEnv ctx h w R gs π ops cost) ≤ Hcells P A N)
    {fold : Fold} {a hv dv}
    (operands : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) fold.operands.val ops)
    (vio : fold.violate = foldViolate π.expr)
    (call : strict_fold ctx h dt limit rr p fold = ok (a,hv,dv)) :
    FoldRun ⟨ctx,rr,limit⟩ h dt p fold (a,hv,dv,freshMore) := by
  let nodes := ctx.program.exprs.nodes.val
  have cells := (recordCounts plan (Nat.le_trans (Nat.le_add_right _ _) budget) (Nat.zero_le _)).1
  unfold strict_fold at call
  obtain ⟨⟨empty,top,fin,vals,need⟩,scan,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨empty,top,fin,vals,need,scan,?_⟩
  simp only [Std.uncurry_apply_pair] at call
  cases need with
  | some q => cases Result.ok_injective call; rfl
  | none =>
    obtain ⟨g,new,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨g,freshGathered word new,?_⟩
    cases empty with
    | true =>
      simp only [↓reduceIte,Gathered.into_result,bind_ok] at call
      cases Result.ok_injective call
      rfl
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte] at call ⊢
      obtain ⟨⟨h1,d1,y⟩,make,call⟩ := (bind_eq_ok ..).mp call
      have initial : GatherBound nodes h g 0 := GatherBound.fresh new
      have built : FoldMade ⟨ctx,rr,limit⟩ p h dt g top fin vals fold.violate h1 d1 y ∧
          GatherBound nodes h1 y 0 ∧ h1.cells.val.length ≤ 2^55 := by
        cases top with
        | true =>
          obtain ⟨parts,init,make⟩ := (bind_eq_ok ..).mp make
          cases Result.ok_injective make
          exact ⟨⟨parts,init,rfl⟩,initial.replace true init,cells⟩
        | false =>
          obtain ⟨x,prior,make⟩ := (bind_eq_ok ..).mp make
          have pre : (if fin then ∃ parts, Parts.empty = ok parts ∧ x = replaceParts g false parts
              else x = g) ∧ GatherBound nodes h x 0 := by
            cases fin with
            | false => cases Result.ok_injective prior; exact ⟨rfl,initial⟩
            | true =>
              obtain ⟨parts,init,prior⟩ := (bind_eq_ok ..).mp prior
              cases Result.ok_injective prior
              exact ⟨⟨parts,init,rfl⟩,initial.replace false init⟩
          have point := pre.2.point word cells (by decide)
          cases vals with
          | false =>
            cases Result.ok_injective make
            exact ⟨⟨_,pre.1,point,rfl⟩,pre.2,cells⟩
          | true =>
            obtain ⟨⟨hh,dd,r,b⟩,act,make⟩ := (bind_eq_ok ..).mp make
            cases Result.ok_injective make
            cases isV : fold.violate with
            | true =>
              rw [isV] at act
              obtain ⟨parts,init,act⟩ := (bind_eq_ok ..).mp act
              cases Result.ok_injective act
              exact ⟨⟨_,pre.1,point,parts,init,rfl⟩,pre.2.replace false init,cells⟩
            | false =>
              obtain ⟨values,h2,d2,more,searchEq,run⟩ :=
                foldSearch word plan F cap budget operands scan (vio.symm.trans isV)
              simp only [isV,Bool.false_eq_true,↓reduceIte,lift,bind_ok] at act
              rw [searchEq,bind_ok] at act
              obtain ⟨z,join,act⟩ := (bind_eq_ok ..).mp act
              have flag : (if x.any then ok true else ok values.any : Result Bool) =
                  ok (x.any || values.any) := by cases x.any <;> rfl
              simp only [flag,bind_ok] at act
              cases Result.ok_injective act
              obtain ⟨localMore,wf,small,ext,stored⟩ := searchSuccess run
              obtain ⟨v,rep⟩ := stored.rep
              have joined := (pre.2.extend ext).join word wf small rep join
              exact ⟨⟨_,pre.1,point,values,more,_,searchEq,run,localMore,join,
                joinWork word small (pre.2.extend ext).rep.choose_spec rep,rfl⟩,
                ⟨joined.rep,joined.made,joined.reads,joined.table⟩,small⟩
      obtain ⟨history,bound,small⟩ := built
      have point := bound.point word small (by decide)
      simp only [Std.uncurry_apply_pair,Gathered.into_result,bind_ok] at call
      split at call
      · rename_i any
        obtain ⟨z,reads,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        obtain ⟨i,len,path,last,-⟩ := foldReads word small bound
          (by have := operands.length_eq.le.trans (foldLength F); unfold graphLimit; omega) reads
        exact ⟨y,history,point,z,by rw [ite_eq_left any]; exact ⟨reads,i,len,path⟩,last,rfl⟩
      · rename_i any
        cases Result.ok_injective call
        exact ⟨y,history,point,y,by rw [ite_eq_right any],point,rfl⟩

theorem foldCall (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap)
    (F : FoldPrem stepAtAll B LL w ctx h dt limit rr gs R p π ops cost lim)
    (cap : gs.length ≤ Pid P A N)
    (budget : h.cells.val.length + foldGrowth R π ops (foldEnv ctx h w R gs π ops cost) ≤ Hcells P A N)
    {r} (elem : is_element ctx h p = ok false)
    (call : abstract_step ctx h dt limit rr p freshMore = ok r) :
    ∃ n, ctx.program.exprs.nodes.val[p.expr.val]? = some n ∧ FoldCall ⟨ctx,rr,limit⟩ h dt p r n := by
  obtain ⟨n,ids,fold,slot,source,places,operands,vio,eq⟩ := foldSource F elem freshMore
  rw [eq] at call
  obtain ⟨⟨a,hv,dv⟩,step,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  have len := operands.length_eq.le.trans (foldLength F)
  obtain ⟨x,make,contents⟩ := spec_imp_exists (Lists.places_of_spec p.frame ids.deref)
  cases Result.ok_injective (places.symm.trans make)
  have size := len
  rw [contents,List.length_map,QueryAStep.deref_val] at size
  exact ⟨n,slot,ids,fold,source,places,wideRoomOf (size.trans (by decide)) (by decide),
    wideRoomOf (len.trans (by decide)) (by decide),step,rfl,foldRun word plan F cap budget operands vio step⟩

end Lemma.Machine.GlobalBytes
