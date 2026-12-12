module
public import Proofs.Machine.BytesKeyReads

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Ir.Room
open Lemma.Link.QueryWorld Lemma.eval.query.world Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

def Sources (states : Slice Reached) := ∀ x ∈ states.val, Kept x.reads

theorem keyApps {states n z q} (word : Usize.max = 2^64-1) (input : Sources states)
    (path : History (keyAppBody states n) (KeyAppWork AppRun MergeRun states n) z q)
    (bank : Bank (wx z).2.1 (wx z).2.2.1) :
    History (keyAppBody states n) (KeyAppWork AppStorage MergeStorage states n) z q ∧
    Owned (wx q).2.1 := by
  induction path with
  | stop eq tag =>
    obtain ⟨W,h,ch,idx,need,k,rfl,branch⟩ := tag
    rcases branch with ⟨done,finish⟩ | ⟨s,r,V,hv,j,-,-,-,finish⟩
    · cases finish
      exact ⟨.stop eq ⟨W,h,ch,idx,need,k,rfl,.inl ⟨done,rfl⟩⟩,bank.1⟩
    cases r with
    | Err p => cases finish
    | Ok add => obtain ⟨out,last,-,bad⟩ := finish; cases bad
  | more eq tag _ ih =>
    obtain ⟨W,h,ch,idx,need,k,rfl,branch⟩ := tag
    rcases branch with ⟨-,bad⟩ | ⟨s,r,V,hv,j,slot,child,run,finish⟩
    · cases bad
    have paid := appStorage word (input s (List.mem_of_getElem? slot)) run
    cases r with
    | Err p =>
      cases finish
      obtain ⟨rest,done⟩ := ih bank
      exact ⟨.more eq ⟨W,h,ch,idx,need,k,rfl,.inr ⟨s,.Err p,V,hv,j,slot,child,paid,rfl⟩⟩ rest,done⟩
    | Ok add =>
      obtain ⟨out,last,call,finish⟩ := finish
      cases finish
      have merged := mergeStorage word bank (appOwned paid) call
      obtain ⟨rest,done⟩ := ih merged.2.2.1
      exact ⟨.more eq ⟨W,h,ch,idx,need,k,rfl,
        .inr ⟨s,.Ok add,V,hv,j,slot,child,paid,out,last,merged,rfl⟩⟩ rest,done⟩

def KeyReady (z : KeyRowCursor) : Prop := Kept z.2.2.1 ∧ Bank z.2.2.2.1 z.2.2.2.2.1
def KeyReturned (q : MemberResult) : Prop := Kept q.2.2.2 ∧ ∀ v, q.1 = .Ok v → Owned v

def KeyResult : ControlFlow KeyRowCursor MemberResult → Prop
  | .cont z => KeyReady z
  | .done q => KeyReturned q

theorem secondPaid {s l j wild W h ids ch idx step} (word : Usize.max = 2^64-1)
    (input : Kept (Reached.reads s)) (lists : Kept ids) (bank : Bank ch idx)
    (run : SecondRow RowRun MergeRun s l j wild W h ids ch idx step) :
    SecondRow RowStorage MergeStorage s l j wild W h ids ch idx step ∧ KeyResult step := by
  rcases run with ⟨skip,k,rfl⟩ | ⟨live,r,V,hv,child,path,finish⟩
  · exact ⟨.inl ⟨skip,k,rfl⟩,lists,bank⟩
  have paid := rowStorage word input path
  cases r with
  | Err p =>
    cases finish
    exact ⟨.inr ⟨live,.Err p,V,hv,child,paid,rfl⟩,lists,fun _ e => by cases e⟩
  | Ok add =>
    obtain ⟨out,last,k,call,rfl⟩ := finish
    have merged := mergeStorage word bank (rowOwned paid) call
    exact ⟨.inr ⟨live,.Ok add,V,hv,child,paid,out,last,k,merged,rfl⟩,lists,merged.2.2.1⟩

theorem keyRow {states l j wild z step} (word : Usize.max = 2^64-1) (input : Sources states)
    (ready : KeyReady z) (run : KeyRowWork RowRun MergeRun ListRun states l j wild z step) :
    KeyRowWork RowStorage MergeStorage ListStorage states l j wild z step ∧ KeyResult step := by
  obtain ⟨W,h,lists,ch,idx,k⟩ := z
  rcases run with ⟨done,rfl⟩ | ⟨s,X,hx,ids,r,V,hv,slot,read,child,path,finish⟩
  · exact ⟨.inl ⟨done,rfl⟩,ready.1,fun v eq => by cases eq; exact ready.2.1⟩
  have src := input s (List.mem_of_getElem? slot)
  have joined := listStorage word ready.1 src read
  have paid := rowStorage word src path
  cases r with
  | Err p =>
    cases finish
    exact ⟨.inr ⟨s,X,hx,ids,.Err p,V,hv,slot,joined,child,paid,rfl⟩,
      joined.2.2.2.1,fun _ e => by cases e⟩
  | Ok add =>
    obtain ⟨out,last,call,next⟩ := finish
    have merged := mergeStorage word ready.2 (rowOwned paid) call
    obtain ⟨second,after⟩ := secondPaid word src joined.2.2.2.1 merged.2.2.1 next
    exact ⟨.inr ⟨s,X,hx,ids,.Ok add,V,hv,slot,joined,child,paid,out,last,merged,second⟩,after⟩

theorem keyRows {W h states l j wild lists q} (word : Usize.max = 2^64-1)
    (input : Sources states) (kept : Kept lists)
    (run : KeyRowRun RowRun MergeRun ListRun W h states l j wild lists q) :
    KeyRowRun RowStorage MergeStorage ListStorage W h states l j wild lists q ∧ KeyReturned q := by
  obtain ⟨idx,new,path⟩ := run
  have ready : KeyReady (W,h,lists,alloc.vec.Vec.new _,idx,0#usize) := ⟨kept,bankNew word new⟩
  refine And.imp_left (fun p => ⟨idx,new,p⟩) ?_
  generalize (W,h,lists,alloc.vec.Vec.new Reached,idx,0#usize) = z at path ready ⊢
  induction path with
  | stop eq tag =>
    obtain ⟨paid,after⟩ := keyRow word input ready tag
    exact ⟨.stop eq paid,after⟩
  | more eq tag _ ih =>
    obtain ⟨paid,after⟩ := keyRow word input ready tag
    obtain ⟨rest,done⟩ := ih after
    exact ⟨.more eq paid rest,done⟩

end Lemma.Machine.GlobalBytes
