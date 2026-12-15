module
public import Proofs.Machine.BytesChildAppend

/-! Child storage follows the generated body trace even when the caller
discards the partial batch. All of these vectors grow by appending. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Ir.Room
open Lemma.Link.QueryWorld Lemma.eval.query.world Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

def Owned (v : Children) : Prop :=
  GraphRoom v.val.length bReached ∧ ∀ x ∈ v.val, SmallReads x.reads ∧ Retained x.reads

theorem emptyOwned : Owned (alloc.vec.Vec.new _) :=
  ⟨wideRoomOf (by simp) (by decide),by simp⟩

def Operand (s : IdSet) (id : Usize) (v : Children) : Prop :=
  Owned v ∧ ∀ x ∈ v.val, ReadStorage s id x.reads

theorem operand {s id} {v : Children} (word : Usize.max = 2^64-1) (input : SmallReads s ∧ Retained s)
    (len : v.val.length ≤ 2^55)
    (made : ∀ x ∈ v.val, ReadBuild s id x.reads) (small : ∀ x ∈ v.val, SmallReads x.reads) :
    Operand s id v := by
  have copies := fun x hx => readStorage word input (small x hx) (made x hx)
  exact ⟨⟨wideRoomOf len (by decide),fun x hx => ⟨small x hx,(copies x hx).2.1⟩⟩,copies⟩

def ElementStorage (W : eval.query.world.World) (h : eval.heap.Heap) (s : Reached)
    (a : RowsAt) (r : Record) (j : Usize) (out : Children) : Prop :=
  ElementPrefix W h s a r j out ∧ Operand s.reads a.lid out ∧
  ∀ k < j.val, ∃ t fs before after,
    r.elems.items.val[k]? = some t ∧ W.forced_insts h t = ok (.Ok fs,W,h) ∧
    GraphRoom fs.val.length 32 ∧ (∀ x ∈ fs.val, x.2 = none) ∧
    W.rows_of_element h s a fs.deref before = ok (W,h,after) ∧
    before.val <+: after.val ∧ after.val <+: out.val ∧ Owned before ∧ Owned after

theorem elementStorage {W h s a r j out} (word : Usize.max = 2^64-1)
    (path : ElementPrefix W h s a r j out) (input : SmallReads s.reads ∧ Retained s.reads)
    (len : out.val.length ≤ 2^55) (small : ∀ x ∈ out.val, SmallReads x.reads) :
    ElementStorage W h s a r j out := by
  induction path with
  | start =>
    exact ⟨.start,operand word input len (by simp) small,by simp⟩
  | @next i j v t fs u path slot force count none rows ext inc step ih =>
    obtain ⟨extra,eq,made⟩ := ext
    have pre : v.val <+: u.val := ⟨extra,eq.symm⟩
    have prior := ih (pre.length_le.trans len) (fun x hx => small x (pre.mem hx))
    have endOp : Operand s.reads a.lid u := by
      refine operand word input len ?_ small
      intro x hx
      rw [eq] at hx
      rcases List.mem_append.mp hx with old | added
      · obtain ⟨-,-,mid,b,copy,-,insert,-⟩ := prior.2.1.2 x old
        exact ⟨mid,b,copy,insert⟩
      exact made x added
    refine ⟨.next path slot force count none rows ⟨extra,eq,made⟩ inc step,endOp,?_⟩
    intro k hk
    by_cases earlier : k < i.val
    · obtain ⟨t',fs',v',u',get,call,room,no,element,p1,p2,old,new⟩ := prior.2.2 k earlier
      exact ⟨t',fs',v',u',get,call,room,no,element,p1,p2.trans pre,old,new⟩
    have last : k = i.val := by omega
    subst k
    exact ⟨t,fs,v,u,slot,force,wideRoomOf (count.trans (by decide)) (by decide),none,rows,
      pre,List.prefix_refl _,prior.2.1.1,endOp.1⟩

abbrev AppStorage : AppCheck := fun W h s n q =>
  Retained s.reads ∧ Owned (alloc.vec.Vec.new _) ∧ AppRunWith (fun V _ r => RecordStorage V r)
    (fun src pid js out => GraphRoom js.val.length idBytes ∧ Operand src pid out) W h s n q

abbrev RowStorage : RowCheck := fun W h s l k q =>
  Retained s.reads ∧ Owned (alloc.vec.Vec.new _) ∧ RowRunWith (fun V _ r => RecordStorage V r) ElementStorage W h s l k q

theorem appStorage {W h s n q} (word : Usize.max = 2^64-1)
    (input : SmallReads (Reached.reads s) ∧ Retained s.reads)
    (run : AppRun W h s n q) : AppStorage W h s n q := by
  obtain ⟨d,defn,branch⟩ := run
  refine ⟨input.2,emptyOwned,d,defn,branch.imp_right ?_⟩
  rintro ⟨owner,e,f,h1,lookup,frame,next⟩
  refine ⟨owner,e,f,h1,lookup,frame,?_⟩
  cases eq : q.1 with
  | Err p => rw [eq] at next; exact next
  | Ok out =>
    rw [eq] at next
    obtain ⟨r,V,h2,base,path,js,pid,call,rec,b,key,list,id,loopCall,count,len,reads⟩ := next
    exact ⟨r,V,h2,base,path,js,pid,call,recordStorage word rec,b,key,list,id,loopCall,
      wideRoomOf (count.trans (by decide)) (by decide),
      operand word input (len.trans (by decide)) (appBuilt loopCall) reads⟩

theorem rowStorage {W h s l k q} (word : Usize.max = 2^64-1)
    (input : SmallReads (Reached.reads s) ∧ Retained s.reads)
    (run : RowRun W h s l k q) : RowStorage W h s l k q := by
  refine ⟨input.2,emptyOwned,run.imp_right ?_⟩
  rintro ⟨lp,h1,place,next⟩
  refine ⟨lp,h1,place,?_⟩
  cases eq : q.1 with
  | Err p => rw [eq] at next; exact next
  | Ok out =>
    rw [eq] at next
    obtain ⟨r,V,h2,lid,base,key,j,call,rec,id,b,push,last,path,len,reads⟩ := next
    exact ⟨r,V,h2,lid,base,key,j,call,recordStorage word rec,id,b,push,last,
      elementStorage word path input len reads,len,reads⟩

theorem checkedHistory {S T : Type} {body : S → Result (ControlFlow S T)}
    {work paid : S → ControlFlow S T → Prop} {s r} (run : History body work s r)
    (lift : ∀ z step, work z step → paid z step) : History body paid s r := by
  induction run with
  | stop eq h => exact .stop eq (lift _ _ h)
  | more eq h _ ih => exact .more eq (lift _ _ h) ih

theorem partialStorage {v n} (word : Usize.max = 2^64-1) (bound : n ≤ 2^55)
    (copies : Copies v) (part : PartialReads n v) : PartialStorage v := by
  obtain ⟨len,ps,cap,reads⟩ := part
  exact destination (childrenSpace cap (len.trans bound) reads) (childCopies word cap copies reads)

theorem appPrefixCopies {v} (pref : AppPrefix v) : Copies v := by
  induction pref with
  | start => simp [Copies]
  | next _ push ih => exact pushed ih push

abbrev AppBatch (W : eval.query.world.World) (h : eval.heap.Heap) (d : Usize)
    (s : Reached) (leads : Slice Bool) :=
  History (appBody W.ctx d s leads) (fun z r =>
    PartialStorage z.2.2.1 ∧ AppWork AppStorage W.ctx d s leads z r)
    (W,h,alloc.vec.Vec.new _,0#usize)

theorem appBatch {W h d s leads q n} (word : Usize.max = 2^64-1)
    (new : IdSet.new = ok (Reached.reads s)) (bound : n ≤ 2^55)
    (path : AppHistory W h d s leads n q) :
    AppBatch W h d s leads q := by
  apply checkedHistory path
  rintro ⟨V,hv,ch,k⟩ step ⟨pref,part,work⟩
  refine ⟨partialStorage word bound (appPrefixCopies pref) part,?_⟩
  refine work.imp_right ?_
  rintro ⟨e,slot,skip⟩
  refine ⟨e,slot,skip.imp_right (Or.imp_right ?_)⟩
  rintro ⟨res,X,hx,defn,lead,call,run,done⟩
  exact ⟨res,X,hx,defn,lead,call,appStorage word (freshReads word new) run,done⟩

abbrev MemberBatch (W : eval.query.world.World) (h : eval.heap.Heap) (i : Usize)
    (site : Bool) (leads : Slice Bool) (mine : IdSet) (count : Usize) :=
  History (fun (V,hv,ids,ch,k) =>
    eval.query.world.World.global_member_rows_loop.body i site leads count V hv ids ch k)
    (fun z r => Retained z.2.2.1 ∧ PartialStorage z.2.2.2.1 ∧
      MemberStep RowStorage i site leads count z r) (W,h,mine,alloc.vec.Vec.new _,0#usize)

theorem memberBatch {W h i site leads mine count q n} (word : Usize.max = 2^64-1)
    (start : Built mine) (bound : n ≤ 2^55) (path : MemberHistory W h i site leads mine count n q) :
    MemberBatch W h i site leads mine count q := by
  apply checkedHistory path
  rintro ⟨V,hv,ids,ch,k⟩ step ⟨pref,⟨ps,cap,read⟩,part,work⟩
  obtain ⟨growth,copies⟩ := prefixGrowth pref
  refine ⟨retained word cap read (start.more growth),partialStorage word bound copies part,?_⟩
  refine work.imp_right ?_
  rintro ⟨res,X,hx,after,call,⟨d,l,lead,first,defn,member,skip⟩,done⟩
  refine ⟨res,X,hx,after,call,⟨d,l,lead,first,defn,member,skip.imp_right ?_⟩,done⟩
  rintro ⟨isFirst,branch⟩
  refine ⟨isFirst,?_⟩
  refine branch.imp_right (Or.imp_right ?_)
  rintro ⟨lp,h1,Y,empty,active,place,ins,new,child,run⟩
  exact ⟨lp,h1,Y,empty,active,place,ins,new,child,rowStorage word (freshReads word new) run⟩

end Lemma.Machine.GlobalBytes
