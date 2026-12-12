module
public import Proofs.Machine.BytesMaterial
public import Proofs.Query.RoomLedgerCanon

/-! Private canonicalization and materialization under the query ledger.
The caller supplies the same invariant and slot proofs as at advance. -/

@[expose] public section

open Classical
open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.HeapSpec Lemma.Link.QueryWorld Lemma.Link.RoomLedger Lemma.Ir.Demand

namespace Lemma.Machine.GlobalBytes

theorem chargeSteps {S T : Type} {body : S → Result (ControlFlow S T)}
    {src dst : S → ControlFlow S T → Prop} {z t} (run : History body src z t)
    (pay : ∀ z step, src z step → dst z step) : History body dst z t := by
  induction run with
  | stop eq tag => exact .stop eq (pay _ _ tag)
  | more eq tag _ ih => exact .more eq (pay _ _ tag) ih

variable {P : Program} {A : Annotations} {N : Nat}

theorem visitSpace {z} (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap)
    (run : Visit RootRun (RenameRun P A N) z) : Visit RootStorage RenameSpace z := by
  obtain ⟨W,h,cur,swaps,start,more,eq,room,visit⟩ := run
  refine ⟨W,h,cur,swaps,start,more,eq,room,fun live => ?_⟩
  obtain ⟨i,path,segs,j,o,frame,read,space,add,root,branch⟩ := visit live
  refine ⟨i,path,segs,j,o,frame,read,space,add,root,?_⟩
  cases o with
  | none => exact trivial
  | some len =>
    obtain ⟨pre,rt,hx,r,V,hy,borrow,intern,call,trace,chosen⟩ := branch
    refine ⟨pre,rt,hx,r,V,hy,borrow,intern,call,classStorage word trace,?_⟩
    cases r with
    | Err p => exact trivial
    | Ok val =>
      rcases chosen with same | ⟨diff,below,ss,p,rn,last,v,push,size,place,rename,segs⟩
      · exact .inl same
      exact .inr ⟨diff,below,ss,p,rn,last,v,push,size,place,renameSpace word plan rename,segs⟩

def CanonSpace (W : eval.query.world.World) (h : eval.heap.Heap) (id : Usize) (q : CanonAnswer) : Prop :=
  (∀ heap top root, BelowWork heap top root → BelowSpace heap top root) ∧
  ∃ cur, W.table.place id = ok cur ∧
    History (visitBody id) (fun z _ => Visit RootStorage RenameSpace z)
      (ctup W h cur (alloc.vec.Vec.new _) 0#usize true) q

theorem canonicalSpace {W h id q} (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap)
    (run : CanonRun P A N W h id q) : CanonSpace W h id q := by
  obtain ⟨cur,read,trace⟩ := run
  exact ⟨fun _ _ _ => belowSpace word,cur,read,chargeSteps trace (fun _ _ tag => visitSpace word plan tag.1)⟩

theorem moveSpace {id z step} (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap)
    (run : MatMove (RenameRun P A N) id z step) : MatMove RenameSpace id z step := by
  have ids : ∀ {s W h src dst V hv}, IdSwap (RenameRun P A N) s W h src dst V hv →
      IdSwap RenameSpace s W h src dst V hv := by
    rintro s W h src dst V hv ⟨first,new,trace⟩
    refine ⟨first,new,chargeSteps trace ?_⟩
    rintro z (u | t) one
    · obtain ⟨i,x,b,slot,call,work,ins⟩ := one
      exact ⟨i,x,b,slot,call,renameSpace word plan work,ins⟩
    exact one
  have places : ∀ {s src z t}, PlaceMoves (RenameRun P A N) s src z t →
      PlaceMoves RenameSpace s src z t := by
    intro s src z t trace
    refine chargeSteps trace ?_
    rintro y (u | v) one
    · obtain ⟨p,x,slot,call,work,push⟩ := one
      exact ⟨p,x,slot,call,renameSpace word plan work,push⟩
    exact one
  have parts : ∀ {s W h src dst V hv}, PartMoves (RenameRun P A N) s W h src dst V hv →
      PartMoves RenameSpace s W h src dst V hv := by
    rintro s W h src dst V hv ⟨X,hx,Y,hy,ca,a,cb,b,cc,c⟩
    exact ⟨X,hx,Y,hy,ca,ids a,cb,ids b,cc,ids c⟩
  obtain ⟨W,h,r,e,f,d,k⟩ := z
  cases step with
  | done t => exact run
  | cont u =>
    obtain ⟨Y,hy,r',e',f',d',j⟩ := u
    obtain ⟨v,s,V,hv,X,hx,Z,hz,slot,swap,cr,rep,ce,el,cf,fa,cd,rd⟩ := run
    refine ⟨v,s,V,hv,X,hx,Z,hz,slot,swap,cr,?_,ce,ids el,cf,places fa,cd,places rd⟩
    cases r <;> cases r' <;> simp only [RepMoves] at rep ⊢
    all_goals first | exact rep | exact parts rep

theorem inverseSpace {W h id c q} (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap)
    (run : MaterialRun P A N (Pid P A N) W h id c q) : MaterialSpace RenameSpace W h id c q := by
  obtain ⟨v,src,r,e,f,d,X,r',e',f',d',is,Y,js,Z,slot,space,stored,room,cr,rc,ce,ec,cf,cd,path,rest⟩ :=
    materialSpace word plan run
  exact ⟨v,src,r,e,f,d,X,r',e',f',d',is,Y,js,Z,slot,space,stored,room,cr,rc,ce,ec,cf,cd,
    chargeSteps path (fun _ _ tag => ⟨tag.1,moveSpace word plan tag.2⟩),rest⟩

theorem placeGrowth {work s src z t} (run : PlaceMoves work s src z t) :
    z.2.2.1.val <+: t.2.2.val := by
  induction run with
  | stop eq done =>
    unfold PlaceMove at done
    simp only at done
    rw [done]
  | more eq action tail ih =>
    obtain ⟨_,_,_,_,_,push⟩ := action
    exact List.IsPrefix.trans ⟨_,(Replay.vec_push_ok_val push).symm⟩ ih

theorem renameHistory {r h s id last final first} (run : RenameSpace r h s id last final)
    (new : eval.table.KeyTable.new = ok first) (built : Inserts first r.memo) :
    IndexHistory first last.memo := by
  obtain ⟨p,n,hist⟩ := run
  suffices ∀ z t, History (fun (table,H,path,next) =>
      eval.query.canon.Renamer.cell_loop.body s table H path next)
      (CellSpace r.memo s id.val) z t → IndexHistory first t.1 from this _ _ hist
  intro z t path
  induction path with
  | more eq event tail ih => exact ih
  | stop eq event =>
    obtain ⟨_,_,_,extend,done⟩ := event
    simp only at done
    rw [done]
    exact extend first new built

/-- The two calls inside advance, for any of the ledger prefixes supplied
by ensure. Both use the caller's actual heap, slots and physical id. -/
structure PrivateCalls (nodes : List ir.program.Node) (w : World) (base : eval.heap.Heap)
    (N : Nat) : Prop where
  update : ∀ first t u key value, eval.table.KeyTable.new = ok first → Inserts first t →
    TableWrite t u key value → ClassIndex u → IndexHistory first u
  memo : ∀ r h s id last final first, RenameSpace r h s id last final →
    eval.table.KeyTable.new = ok first → Inserts first r.memo → IndexHistory first last.memo
  ids : ∀ s src z t, IdMoves RenameSpace s src z t →
    z.2.2.1.items.val <+: t.2.2.items.val ∧ Inserts z.2.2.1.index t.2.2.index
  places : ∀ s src z t, PlaceMoves RenameSpace s src z t → z.2.2.1.val <+: t.2.2.val
  canonical : ∀ (U : Univ) (Dr : Place → Nat) (wid : Bool) Wk G ρ T (W : eval.query.world.World)
      h ps rs ob (id : Usize),
    StaticFits w.ctx.prog w.ctx.ann N U Dr base → CanonModel w wid G ρ →
    CanonCover nodes w.ctx.prog w.ctx.ann N U w Wk G ρ → SlotBound w.ctx.prog w.ctx.ann N U →
    (∀ t, T <+: t → G t → CanonFunds U w t ρ) →
    CurrentWalk nodes w.ctx.prog w.ctx.ann N U base W.ctx w wid Wk →
    RequestRep h W.ctx.request w.ctx.req → SiteSpec nodes W.ctx w → WfHeap nodes h → CellsSmall h →
    WorldLedger nodes w.ctx.prog w.ctx.ann N (U.current T) base h W w wid ps T rs ob →
    G T → ps[id.val]? = some ρ →
    W.canonicalize h id ⦃ q => CanonSpace W h id q ∧
      CPostL nodes w.ctx.prog w.ctx.ann N U base w wid G ρ id W h ps T rs q ⦄
  material : ∀ (U : Univ) (Dr : Place → Nat) (wid : Bool) (W : eval.query.world.World)
      h ps T rs ob eligible images (id c : Usize) v,
    StaticFits w.ctx.prog w.ctx.ann N U Dr base → WfHeap nodes h → CellsSmall h →
    WorldLedger nodes w.ctx.prog w.ctx.ann N U base h W w wid ps T rs ob eligible images →
    W.canon.val[id.val]? = some (some c) → W.finished.val[id.val]? = some false →
    W.finished.val[c.val]? = some true → W.swaps.val[id.val]? = some v →
    ps.length ≤ Pid w.ctx.prog w.ctx.ann N →
    (∀ ks a r, SwapsRep h v.val ks → W.table.records.val[c.val]? = some r →
      RecordRep nodes h ps r a →
      (ps.toFinset ∪ ((Ren.materialize ks a).families ++ (Ren.materialize ks a).reads).toFinset).card ≤
        Pid w.ctx.prog w.ctx.ann N) →
    W.materialize h id c ⦃ q => MaterialSpace RenameSpace W h id c q ⦄

theorem privateCalls {nodes w base L} (word : Usize.max = 2^64-1)
    (E : Demand.Env w w.ctx.ann L) (wf : WfExprs nodes)
    (plan : w.ctx.prog.queryRoom w.ctx.ann L.rows ≤ roomCap)
    (room : 4 * S w.ctx.prog w.ctx.ann L.rows + 2 ≤ Usize.max) :
    PrivateCalls nodes w base L.rows := by
  constructor
  · exact fun _ _ _ _ _ => classWriteHistory word
  · exact fun _ _ _ _ _ _ _ => renameHistory
  · exact fun _ _ _ _ => idGrowth
  · exact fun _ _ _ _ => placeGrowth
  · intro U Dr wid Wk G ρ T W h ps rs ob id fit model cover bound fund walk req site hw small state good slot
    refine spec_mono (canonicalize_ledger_spec wf E word fit model cover bound fund walk req site hw
      small state good slot room) ?_
    exact fun _ post => ⟨canonicalSpace word plan (post.1 plan),post.2⟩
  · intro U Dr wid W h ps T rs ob eligible images id c v fit hw small state canon pending finished swaps initial fund
    refine spec_mono (materialize_ledger_physical E word fit wf hw small state canon pending finished
      swaps initial (limit := Pid w.ctx.prog w.ctx.ann L.rows) (by unfold S at room; omega) fund room) ?_
    exact fun _ post => inverseSpace word plan post.1

end Lemma.Machine.GlobalBytes
