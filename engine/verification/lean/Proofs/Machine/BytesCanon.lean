module
public import Proofs.Machine.BytesKeyWalk

/-! Canonicalization at a global step. The stored child remains live while
the alias loop builds a distinct set, including any repeated alias. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Ir.Room
open Lemma.Link.HeapSpec Lemma.Link.QueryWorld Lemma.eval.query.world Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

theorem classIndexHistory {first t : KeyTable} (word : Usize.max = 2^64-1)
    (new : KeyTable.new = ok first) (built : Inserts first t) (cap : ClassIndex t) :
    IndexHistory first t := indexHistory word new built (cap.1.trans (by decide))

theorem classWriteHistory {first t u : KeyTable} {key value} (word : Usize.max = 2^64-1)
    (new : KeyTable.new = ok first) (built : Inserts first t) (write : TableWrite t u key value)
    (cap : ClassIndex u) : IndexHistory first u := by
  obtain ⟨_,call⟩ := write
  exact classIndexHistory word new (.step built call) cap

def RootStorage : RootWork := fun W h root q => KeyStorage W h root false q

theorem classStorage {W h root} (word : Usize.max = 2^64-1)
    (trace : ClassTrace RootRun W h root) : ClassTrace RootStorage W h root := by
  obtain ⟨one,h1,d,rows,q,v,u,norm,site,sv,keys,su,reach,path,writes⟩ := trace
  refine ⟨one,h1,d,rows,q,v,u,norm,site,sv,keys,su,reach,?_,writes⟩
  rcases path with hit | ⟨miss,target,h2,r,segs,mk,walk,segments,run⟩
  · exact .inl hit
  exact .inr ⟨miss,target,h2,r,segs,mk,walk,segments,keyStorage word run⟩

theorem childCanonStorage {W h parent child q} (word : Usize.max = 2^64-1)
    (trace : ChildCanon RootRun W h parent child q) : ChildCanon RootStorage W h parent child q := by
  obtain ⟨ip,v,u,pb,cb,call,sv,su,p,c,branch⟩ := trace
  refine ⟨ip,v,u,pb,cb,call,sv,su,p,c,?_⟩
  rcases branch with skip | ⟨gt,pre,root,h1,r,borrow,intern,select,path,finish⟩
  · exact .inl skip
  exact .inr ⟨gt,pre,root,h1,r,borrow,intern,select,classStorage word path,finish⟩

abbrev aliasBody (W : eval.query.world.World) (src : IdSet) (z : IdSet × Usize) :=
  eval.query.world.World.canonical_ids_loop.body W.ctx.program W.ctx.annotations W.ctx.tables
    W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished
    W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths
    W.globals W.global_sets src z.1 z.2

def AliasAction (W : eval.query.world.World) (src : IdSet) (z : IdSet × Usize)
    (r : ControlFlow (IdSet × Usize) IdSet) : Prop :=
  r = .done z.1 ∨ ∃ x y b next j, src.items.val[z.2.val]? = some x ∧ W.canonical_id x = ok y ∧
    z.1.insert y = ok (b,next) ∧ r = .cont (next,j)

theorem aliasAction {W src z r} (eq : aliasBody W src z = ok r) : AliasAction W src z r := by
  obtain ⟨s,i⟩ := z
  simp only [aliasBody,eval.query.world.World.canonical_ids_loop.body] at eq
  split at eq
  · rename_i lt
    have le : i.val < src.items.val.length := by simpa using lt
    obtain ⟨x,slot⟩ : ∃ x, src.items.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem le⟩
    rw [vec_index_ok slot,bind_ok] at eq
    obtain ⟨y,lookup,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨⟨b,next⟩,ins,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨j,-,eq⟩ := (bind_eq_ok ..).mp eq
    exact .inr ⟨x,y,b,next,j,slot,lookup,ins,(Result.ok_injective eq).symm⟩
  exact .inl (Result.ok_injective eq).symm

theorem insertPrefix {s dst : IdSet} {id b} (ins : s.insert id = ok (b,dst)) :
    s.items.val <+: dst.items.val := by
  unfold IdSet.insert at ins
  obtain ⟨⟨added,t⟩,-,rest⟩ := (bind_eq_ok ..).mp ins
  cases added with
  | false => cases Result.ok_injective rest; exact List.prefix_refl _
  | true =>
    obtain ⟨v,push,rest⟩ := (bind_eq_ok ..).mp rest
    cases Result.ok_injective rest
    exact ⟨_,(Replay.vec_push_ok_val push).symm⟩

def AliasFrame (dst s : IdSet) : Prop :=
  s.items.val <+: dst.items.val ∧ GraphRoom s.items.val.length idBytes ∧
  Inserts s.index dst.index ∧ ∃ t, KeyTable.new = ok t ∧ IndexHistory t s.index

def AliasStorage : ReadCheck := fun W src dst =>
  Kept src ∧ Kept dst ∧ ∃ initial, IdSet.new = ok initial ∧
  History (aliasBody W src) (fun z r => AliasFrame dst z.1 ∧ AliasAction W src z r)
    (initial,0#usize) dst

theorem aliasFrames {W src z dst} (word : Usize.max = 2^64-1)
    (trace : History (aliasBody W src) (AliasAction W src) z dst)
    (start : Built z.1) (last : Kept dst) :
    AliasFrame dst z.1 ∧ History (aliasBody W src)
      (fun y r => AliasFrame dst y.1 ∧ AliasAction W src y r) z dst := by
  induction trace with
  | @stop z t eq action =>
    have same : t = z.1 := by
      rcases action with endStep | ⟨x,y,b,s,j,-,-,-,endStep⟩ <;> cases endStep
      rfl
    subst t
    have paid : AliasFrame z.1 z.1 := ⟨List.prefix_refl _,last.2.1.2.1,.refl,last.2.2⟩
    exact ⟨paid,.stop eq ⟨paid,action⟩⟩
  | @more z u t eq action _ ih =>
    have one : z.1.items.val <+: u.1.items.val ∧ Inserts z.1.index u.1.index := by
      rcases action with bad | ⟨x,y,b,s,j,-,-,ins,finish⟩
      · cases bad
      cases finish
      exact ⟨insertPrefix ins,single ins⟩
    obtain ⟨after,rest⟩ := ih (start.more one.2) last
    have pre := one.1.trans after.1
    have grow := one.2.trans after.2.2.1
    obtain ⟨first,new,path⟩ := start
    obtain ⟨ps,cap,xs,rep,ids⟩ := last.1
    have len := (length_le_of_rep rep ids).trans cap
    have size : t.items.val.length ≤ 2^55 := by rw [← rep.1,List.length_map] at len; exact len
    have paid : AliasFrame t z.1 :=
      ⟨pre,wideRoomOf (pre.length_le.trans size) (by decide),grow,first,new,indexHistory word new path
        (grow.length.trans ((QueryTable.idSetRep_entries rep).trans len) |>.trans (by decide))⟩
    exact ⟨paid,.more eq ⟨paid,action⟩ rest⟩

theorem aliasStorage {W : eval.query.world.World} {src dst} (word : Usize.max = 2^64-1)
    (input : Kept src) (call : W.canonical_ids src = ok (dst,W)) (small : SmallReads dst) :
    AliasStorage W src dst := by
  have last := keepBuilt word small (canonicalBuilt ⟨W,src,call⟩)
  unfold eval.query.world.World.canonical_ids at call
  obtain ⟨first,new,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨out,path,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  have run : loop (aliasBody W src) (first,0#usize) = ok dst := path
  have trace := okHistory (work := AliasAction W src) run (fun _ _ eq => aliasAction eq)
  exact ⟨input,last,first,new,(aliasFrames word trace (builtNew new) last).2⟩

theorem canonDetailStorage {path children z} (word : Usize.max = 2^64-1)
    (sources : Sources children) (trace : CanonDetail RootRun ReadRun path children z) :
    CanonDetail RootStorage AliasStorage path children z := by
  obtain ⟨W,h,gw,out,need,i,eq,branch⟩ := trace
  refine ⟨W,h,gw,out,need,i,eq,?_⟩
  rcases branch with stop | stop | ⟨ch,r,V,hv,slot,call,paid,rest⟩
  · exact .inl stop
  · exact .inr (.inl stop)
  refine .inr (.inr ⟨ch,r,V,hv,slot,call,childCanonStorage word paid,?_⟩)
  cases r with
  | Err p => trivial
  | Ok v =>
    obtain ⟨dst,copy,small⟩ := rest
    exact ⟨dst,copy,aliasStorage word (sources ch (List.mem_of_getElem? slot)) copy small⟩

theorem canonStorage {k path children z t} (word : Usize.max = 2^64-1)
    (sources : Sources children) (run : CanonHistory RootRun ReadRun k path children z t) :
    CanonHistory RootStorage AliasStorage k path children z t := by
  induction run with
  | stop eq tag => exact .stop eq (canonDetailStorage word sources tag)
  | more eq tag _ ih => exact .more eq (canonDetailStorage word sources tag) ih

end Lemma.Machine.GlobalBytes
