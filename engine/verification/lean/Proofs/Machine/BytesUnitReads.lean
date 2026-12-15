module
public import Proofs.Machine.BytesComputeReads

/-! The wildcard walk owns its result. Every size lookup first merges the
state's reads, then inserts the size id into that intermediate set. The
caller merges the completed unit into a different accumulator. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Link.QueryWorld
open Lemma.eval.query.table

namespace Lemma.Machine.GlobalBytes

theorem sizeStorage (word : Usize.max = 2^64-1) {states expr W h initial n V hv out}
    (path : SizePrefix SmallReads states expr W h initial n V hv out) (src : Kept initial) :
    SizePrefix Kept states expr W h initial n V hv out ∧ Kept out := by
  induction path with
  | start => exact ⟨.start src,src⟩
  | next _ slot frame write combine mid lookup ins last ih =>
    have merged := keepBuilt word mid ((keptBuilt ih.2).more (join combine))
    have stored := keepBuilt word last ((keptBuilt merged).more (single ins))
    exact ⟨.next ih.1 slot frame write combine merged lookup ins stored,stored⟩

abbrev UnitStorage := UnitRun KeyStorage Kept

theorem unitStorage (word : Usize.max = 2^64-1) {W h key m u q} (trace : RawUnit W h key m u q) :
    UnitStorage W h key m u q := by
  obtain ⟨r,V,hv,segs,call,segments,walk,result⟩ := trace
  have work := keyStorage word walk
  refine ⟨r,V,hv,segs,call,segments,work,?_⟩
  cases r with
  | Err => exact result
  | Ok pair =>
    obtain ⟨states,initial⟩ := pair
    obtain ⟨expr,out,lookup,loopCall,path,eq,-⟩ := result
    have paid := sizeStorage word path (work.2 _ rfl).2
    exact ⟨expr,out,lookup,loopCall,paid.1,eq,paid.2⟩

theorem unitHistory (word : Usize.max = 2^64-1) {fs z q}
    (trace : UnitHistory RawUnit SmallReads fs z q) (prior : Retained z.2.2.1) :
    UnitHistory UnitStorage Retained fs z q := by
  induction trace with
  | @stop z t call turn =>
    obtain ⟨W,h,reads,k⟩ := z
    refine .stop call ?_
    rcases turn with done | ⟨key,m,u,r,V,hv,slot,lookup,unit,result⟩
    · exact .inl done
    refine .inr ⟨key,m,u,r,V,hv,slot,lookup,unitStorage word unit,?_⟩
    cases r with
    | Err => exact result
    | Ok => obtain ⟨_,_,_,_,_,_,eq⟩ := result; cases eq
  | @more z next t call turn _ ih =>
    obtain ⟨W,h,reads,k⟩ := z
    rcases turn with ⟨-,eq⟩ | ⟨key,m,u,r,V,hv,slot,lookup,unit,result⟩
    · cases eq
    cases r with
    | Err => cases result
    | Ok out =>
      obtain ⟨b,d,j,insert,small,inc,eq⟩ := result
      cases eq
      have paid := keepBuilt word small ((retainedBuilt prior).more (join insert))
      exact .more call (.inr ⟨key,m,u,.Ok out,V,hv,slot,lookup,unitStorage word unit,
        b,d,j,insert,paid.2,inc,rfl⟩) (ih paid.2)

abbrev PaidCopy : CopyCheck := fun V _ r => RecordStorage V r ∧ RecordSets Retained r

theorem readTraceStorage (word : Usize.max = 2^64-1) {W h a ty sup d el q}
    (prior : Retained d) (trace : ReadTrace RawUnit SmallReads ChildRecord W h a ty sup d el q) :
    ReadTrace UnitStorage Retained PaidCopy W h a ty sup d el q := by
  cases sup with
  | some rv =>
    obtain ⟨same,r,call,⟨b,fs,shape,copy,checked,named,fit,batch,path⟩,eq⟩ := trace
    exact ⟨same,r,call,⟨b,fs,shape,copy,checked,named,fit,batch,unitHistory word path prior⟩,eq⟩
  | none =>
    obtain ⟨same,r,call,work,eq⟩ := trace
    refine ⟨same,r,call,?_,eq⟩
    unfold FallbackTrace at work ⊢
    cases fb : a.fb <;> rw [fb] at work
    · exact work
    obtain ⟨status,fetch,rest⟩ := work
    refine ⟨status,fetch,?_⟩
    cases status with
    | Err => exact rest
    | Ok => exact ⟨copiedRecord word rest.1,rest.2⟩

end Lemma.Machine.GlobalBytes
