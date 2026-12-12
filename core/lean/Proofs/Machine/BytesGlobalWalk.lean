module
public import Proofs.Machine.BytesGraphUnits
public import Proofs.Machine.BytesWorld
public import Proofs.Machine.BytesGlobalNested

/-! Storage of a single attempt. The step budget includes a child even
if it led to a previously indexed instance. While processing a batch,
the instance buffer can grow by at most the size of that batch. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.QueryWorld Lemma.eval.query.world Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

structure LimitsFit (ni ng np : Nat) : Prop where
  own : ni ≤ 2 ^ 55
  steps : ng ≤ 2 ^ 55
  places : np ≤ 2 ^ 55

theorem limitsFit {P : Program} {A N} (plan : P.queryRoom A N ≤ roomCap) :
    LimitsFit (Ins P A N) (Gst P A N) (Pid P A N) := by
  have own : Ins P A N * bIdSet ≤ P.queryRoom A N := by
    unfold Program.queryRoom; apply le_foldr_max; simp
  have steps : Gst P A N * bGlobalStep ≤ P.queryRoom A N := by
    unfold Program.queryRoom; apply le_foldr_max; simp
  have places := (RoomCount.queryRoom_terms P A N).2.2.1
  unfold bIdSet at own
  unfold bGlobalStep at steps
  unfold bRecord at places
  unfold roomCap at plan
  constructor <;> omega

/-- The budget for the full prefix remains available at every smaller length. -/
theorem wideRoomOf {n w : Nat} (count : n ≤ 2 ^ 55) (size : w ≤ 96) : GraphRoom n w := by
  have bound : max 8 (2*n+4) * w ≤ isizeMax :=
    (Nat.mul_le_mul_right w (show max 8 (2*n+4) ≤ 2 * 2^55 + 8 by omega)).trans
      ((Nat.mul_le_mul_left _ size).trans (by decide))
  exact ⟨(Nat.mul_le_mul_right _ (le_max_right ..)).trans bound,
    fun _ _ h k => ⟨(Nat.mul_le_mul_right _ h).trans bound,(Nat.mul_le_mul_right _ k).trans bound⟩⟩

def SetSpace (s : IdSet) : Prop :=
  SetRoom s ∧ GraphRoom s.items.val.length idBytes ∧
  GraphRoom s.index.entries.val.length keyEntryBytes ∧
  GraphRoom (max 16 (4 * s.index.entries.val.length)) slotBytes

theorem setSpace {s : IdSet} {xs} (rep : IdSetRep s xs) (cap : xs.length ≤ 2^56) : SetSpace s := by
  have room := setRoom_of_count rep cap
  exact ⟨room,graphRoom room.1 (by decide),graphRoom room.2.1 (by decide),
    graphRoom room.2.2 (by decide)⟩

theorem readsSpace {ps s} (size : List.length ps ≤ 2 ^ 55) (h : ReadsOk ps s) : SetSpace s := by
  obtain ⟨xs,rep,le⟩ := h
  exact setSpace rep ((length_le_of_rep rep le).trans (size.trans (by decide)))

def Retained (s : IdSet) : Prop :=
  SetSpace s ∧ ∃ t, KeyTable.new = ok t ∧ IndexHistory t s.index

theorem retained {s ps} (word : Usize.max = 2^64-1) (size : List.length ps ≤ 2^55)
    (read : ReadsOk ps s) (built : Built s) : Retained s := by
  obtain ⟨t,new,path⟩ := built
  refine ⟨readsSpace size read,t,new,indexHistory word new path ?_⟩
  obtain ⟨xs,rep,ids⟩ := read
  exact (QueryTable.idSetRep_entries rep).trans
    ((length_le_of_rep rep ids).trans (size.trans (by decide)))

def ChildCopies (v : alloc.vec.Vec Reached) : Prop :=
  ∀ x ∈ v.val, (∃ src : IdSet, src.copy = ok x.reads) ∧ Retained x.reads

theorem childCopies {v ps} (word : Usize.max = 2^64-1) (size : List.length ps ≤ 2^55)
    (copies : Copies v) (reads : ReadsAll ps v.val) : ChildCopies v := by
  intro x mem
  obtain ⟨src,copy⟩ := copies x mem
  exact ⟨⟨src,copy⟩,retained word size (reads x mem) (copyBuilt copy)⟩

def ChildrenSpace (v : alloc.vec.Vec Reached) : Prop :=
  GraphRoom v.val.length bReached ∧ ∀ x ∈ v.val, SetSpace x.reads

theorem childrenSpace {v : alloc.vec.Vec Reached} {ps}
    (size : List.length ps ≤ 2^55) (count : v.val.length ≤ 2^55)
    (reads : ReadsAll ps v.val) : ChildrenSpace v :=
  ⟨wideRoomOf count (by decide),fun x hx => readsSpace size (reads x hx)⟩

/-- Keep the two separate source buffers before the append, and the partial
row buffer at the generated body that returned an error. -/
def ChildStorage (W : eval.query.world.World) (i : Usize) (units : TourUnits) (leads : Slice Bool)
    (initial : IdSet) (q : core.result.Result (alloc.vec.Vec Reached) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × IdSet) : Prop :=
  Retained q.2.2.2 ∧ ∃ h1 site V h2 sizes d empty status X h3 apps,
    W.own_sizes h1 i site units initial = ok (V,h2,sizes) ∧ Retained sizes ∧
    IdSet.new = ok empty ∧ V.global_apps h2 d ⟨i,empty⟩ leads (alloc.vec.Vec.new _) =
      ok (status,X,h3,apps) ∧ ChildrenSpace apps ∧ ChildCopies apps ∧
    match status with
    | .Err e => q = (.Err e,X,h3,sizes)
    | .Ok _ => ∃ atSite res, ∃ rows : alloc.vec.Vec Reached,
        X.global_member_rows h3 i d atSite leads sizes = ok (res,q.2.1,q.2.2.1,q.2.2.2) ∧
        GraphRoom (apps.val.length + rows.val.length) bReached ∧ ChildrenSpace rows ∧
        match res with
        | .Err e => q.1 = .Err e ∧ ∃ count V' h prior k,
            member_count X.ctx d = ok count ∧
            RowPrefix X h3 i atSite leads sizes count V' h prior rows k ∧
            eval.query.world.World.global_member_rows_loop.body i atSite leads count V' h prior rows k =
              ok (.done q) ∧ Retained prior ∧ ChildCopies rows
        | .Ok v => rows = v ∧ ChildCopies rows ∧
            ∃ all, push_reached apps v.deref = ok all ∧ q.1 = .Ok all ∧ Copies all

theorem childStorage {ps cost W i units leads initial q} (size : List.length ps ≤ 2 ^ 55)
    (cap : cost ≤ 2 ^ 55) (word : Usize.max = 2^64-1) (fresh : IdSet.new = ok initial)
    (parts : ChildParts ps cost W i units leads initial q) :
    ChildStorage W i units leads initial q := by
  obtain ⟨h1,site,V,h2,sizes,d,empty,status,X,h3,apps,own,start,call,ss,aa,final,rest⟩ := parts
  have startPath := (builtNew fresh).more (t := sizes) (sizeGrowth own)
  have built : Built q.2.2.2 := by
    cases status with
    | Err e => rw [rest.2]; exact startPath
    | Ok u =>
      obtain ⟨b,res,rows,eq,-⟩ := rest
      exact startPath.more (memberGrowth eq).1
  have appsBuilt := appsCopies call
  refine ⟨retained word size final built,h1,site,V,h2,sizes,d,empty,status,X,h3,apps,own,
    retained word size ss startPath,start,call,?_,childCopies word size appsBuilt aa,?_⟩
  · apply childrenSpace size _ aa
    cases status with
    | Err e => exact rest.1.trans cap
    | Ok u =>
      obtain ⟨b,res,rows,-,len,-⟩ := rest
      omega
  cases status with
  | Err e => exact rest.2
  | Ok u =>
    obtain ⟨b,res,rows,eq,len,rr,done⟩ := rest
    refine ⟨b,res,rows,eq,wideRoomOf (len.trans cap) (by decide),childrenSpace size (by omega) rr,?_⟩
    cases res with
    | Ok v =>
      obtain ⟨rfl,all,push,endEq⟩ := done
      exact ⟨rfl,childCopies word size ((memberGrowth eq).2 _ rfl) rr,
        all,push,endEq,pushed appsBuilt push⟩
    | Err e =>
      obtain ⟨error,-,-,count,V',h,prior,k,countCall,path,body,read⟩ := done
      obtain ⟨growth,copies⟩ := prefixGrowth path
      exact ⟨error,count,V',h,prior,k,countCall,path,body,
        retained word size read (startPath.more growth),childCopies word size copies rr⟩

structure TourSpace (first : KeyTable) (gw : GlobalWalk) (out : Globals) : Prop where
  insts : GraphRoom gw.insts.val.length idBytes
  index : IndexHistory first gw.index
  own : GraphRoom gw.own.val.length bIdSet
  mine : ∀ s ∈ gw.own.val, Retained s
  steps : GraphRoom gw.steps.val.length bGlobalStep
  reads : ∀ st ∈ gw.steps.val, CanonicalSet st.2.2 ∧ Retained st.2.2
  made : IndexHistory first gw.made
  edges : GraphRoom out.edges.val.length bClassEdge
  places : out.places = (⟨alloc.vec.Vec.new _,first⟩ : IdSet)

variable {ni ng np : Nat} {first : KeyTable} {gw : GlobalWalk} {out : Globals}
  {units : TourUnits} {leads : Slice Bool}

theorem batchSpace (word : Usize.max = 2 ^ 64 - 1) (new : KeyTable.new = ok first)
    (limits : LimitsFit ni ng np) (prev : TourSpace first gw out)
    {gw' out' mine chs} (kept : Retained mine) (copies : Copies chs)
    (batch : Batch ni ng np gw out gw' out' mine chs) :
    TourSpace first gw' out' ∧ ChildrenSpace chs ∧ ChildCopies chs := by
  have all : ni + ng ≤ graphLimit := by
    have := limits.own
    have := limits.steps
    unfold graphLimit
    omega
  have count := batch.instanceLimit.trans all
  have edges := batch.edgeLimit.trans (Nat.le_add_left ng ni |>.trans all)
  have length := congrArg List.length batch.made.2
  rw [List.length_map] at length
  obtain ⟨ps,cap,-,children,news,eq,-,reads⟩ := batch.ids
  have small := cap.trans limits.places
  refine ⟨⟨graphRoomOf count (by decide),
    indexHistory word new (batch.growIndex first prev.index.1) (batch.index.2.1.le.trans count),
    wideRoomOf (batch.ownLimit.trans limits.own) (by decide),?_,
    wideRoomOf (batch.steps.trans limits.steps) (by decide),?_,
    indexHistory word new (batch.growMade first prev.made.1) (length.le.trans edges),
    graphRoomOf edges (by decide),batch.places.trans prev.places⟩,
    childrenSpace small (batch.count.trans limits.steps) children,childCopies word small copies children⟩
  · rw [batch.own]
    intro s hs
    rcases List.mem_append.mp hs with old | last
    · exact prev.mine s old
    cases List.mem_singleton.mp last
    exact kept
  · rw [eq]
    intro st hs
    rcases List.mem_append.mp hs with old | added
    · exact prev.reads st old
    obtain ⟨read,prod⟩ := reads st added
    exact ⟨prod,retained word small read (canonicalBuilt prod)⟩

def TurnSpace (first : KeyTable) (units : TourUnits) (leads : Slice Bool)
    (s : TourInput) (r : ControlFlow TourInput TourOutput) : Prop :=
  let (W,h,gw,out,k) := s
  TourSpace first gw out ∧ TourSpace first (tourBuffers r).1 (tourBuffers r).2 ∧
  (k.val = gw.insts.val.length ∨
    ∃ i initial result V h' mine, gw.insts.val[k.val]? = some i ∧ IdSet.new = ok initial ∧
      W.global_children h i units leads initial = ok (result,V,h',mine) ∧
      ChildStorage W i units leads initial (result,V,h',mine) ∧
      ∀ chs, result = .Ok chs → ChildrenSpace chs ∧ ChildCopies chs)

theorem turnSpace (word : Usize.max = 2 ^ 64 - 1) (new : KeyTable.new = ok first)
    (limits : LimitsFit ni ng np) {s r} (turn : TourTurn ni ng np units leads s r)
    (prev : TourSpace first s.2.2.1 s.2.2.2.1) : TurnSpace first units leads s r := by
  obtain ⟨W,h,gw,out,k⟩ := s
  rcases turn with ⟨stop,same⟩ | ⟨i,initial,result,V,h',mine,atI,fresh,call,
      ⟨ps,cost,cap,len,parts⟩,next⟩
  · exact ⟨prev,by rw [same]; exact prev,.inl stop⟩
  have work := childStorage (cap.trans limits.places) (len.trans limits.steps) word fresh parts
  cases result with
  | Err q =>
    exact ⟨prev,by rw [next.1]; exact prev,.inr ⟨i,initial,.Err q,V,h',mine,atI,fresh,call,work,
      fun _ eq => by cases eq⟩⟩
  | Ok chs =>
    obtain ⟨path,v,status,X,h'',-,-,-,batch⟩ := next
    have copies : Copies chs := by
      obtain ⟨-,h1,site,Y,h2,sizes,d,empty,status,Z,h3,apps,-,-,-,-,-,-,rest⟩ := work
      cases status with
      | Err e => cases rest
      | Ok a =>
        obtain ⟨b,res,rows,-,-,-,done⟩ := rest
        cases res with
        | Err e => cases done.1
        | Ok v =>
          obtain ⟨-,-,all,-,eq,built⟩ := done
          cases eq
          exact built
    obtain ⟨after,cs⟩ := batchSpace word new limits prev work.1 copies batch
    exact ⟨prev,after,.inr ⟨i,initial,.Ok chs,V,h',mine,atI,fresh,call,work,
      fun _ eq => by cases eq; exact cs⟩⟩

abbrev TourStorage (first : KeyTable) (units : TourUnits) (leads : Slice Bool) :=
  History (fun (W,h,gw,out,k) => eval.query.world.World.global_walk_loop.body units leads W h gw out k)
    (TurnSpace first units leads)

theorem tourStorage (word : Usize.max = 2 ^ 64 - 1) (new : KeyTable.new = ok first)
    (limits : LimitsFit ni ng np) {s r} (trace : TourTrace ni ng np units leads s r)
    (prev : TourSpace first s.2.2.1 s.2.2.2.1) :
    TourStorage first units leads s r ∧ TourSpace first r.2.2.2.1 r.2.2.2.2 := by
  induction trace with
  | stop call turn =>
    have step := turnSpace word new limits turn prev
    exact ⟨.stop call step,step.2.1⟩
  | more call turn _ ih =>
    have step := turnSpace word new limits turn prev
    obtain ⟨rest,last⟩ := ih step.2.1
    exact ⟨.more call step rest,last⟩

theorem tourStart (word : Usize.max = 2 ^ 64 - 1) (new : KeyTable.new = ok first)
    {v initial root added index}
    (empty : IdSet.new = ok initial) (push : (alloc.vec.Vec.new Usize).push root = ok v)
    (ins : first.insert (root,0#usize,0#usize) 0#usize = ok (added,index)) :
    TourSpace first ⟨v,index,alloc.vec.Vec.new _,alloc.vec.Vec.new _,first⟩
      ⟨initial,alloc.vec.Vec.new _⟩ := by
  obtain ⟨t,kt,zero,-⟩ := keyTable_new_ok
  rw [new,Result.ok.injEq] at kt
  subst t
  unfold IdSet.new at empty
  rw [new,bind_ok,Result.ok.injEq] at empty
  subst initial
  have bound : index.entries.val.length ≤ graphLimit := by
    have := (insertLength ins).2
    rw [zero] at this
    exact this.trans (by decide)
  refine ⟨graphRoomOf ?_ (by decide),indexHistory word new (.step .refl ins) bound,
    wideRoomOf (by simp) (by decide),by simp,wideRoomOf (by simp) (by decide),by simp,
    indexHistory word new .refl (by simp [zero]),graphRoomOf (by simp) (by decide),rfl⟩
  simp [Replay.vec_push_ok_val push,graphLimit]

end Lemma.Machine.GlobalBytes
