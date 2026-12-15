module
public import Proofs.Machine.BytesMerge

/-! The list that a row step accumulates is separate from the reads
in each child. Both survive a suspended second lookup. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Ir.Room
open Lemma.Link.QueryWorld Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.eval.query.world Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

abbrev Kept (s : IdSet) := SmallReads s ∧ Retained s

theorem keptBuilt {s : IdSet} (kept : Kept s) : Built s := by
  obtain ⟨t,new,path⟩ := kept.2.2
  exact ⟨t,new,path.1⟩

theorem keepBuilt {s : IdSet} (word : Usize.max = 2^64-1) (small : SmallReads s)
    (built : Built s) : Kept s := by
  obtain ⟨ps,cap,read⟩ := small
  exact ⟨⟨ps,cap,read⟩,retained word cap read built⟩

theorem insertedSmall {a b c d : IdSet} {id changed added}
    (word : Usize.max = 2^64-1) (left : SmallReads a) (right : SmallReads b)
    (ins : b.insert id = ok (added,c)) (joinCall : a.insert_all c = ok (changed,d))
    (endSet : SmallReads d) : SmallReads c := by
  obtain ⟨ps,cap,xs,hx,ids⟩ := left
  obtain ⟨qs,lim,ys,hy,other⟩ := right
  have xlen := (length_le_of_rep hx ids).trans cap
  have ylen := (length_le_of_rep hy other).trans lim
  obtain ⟨r,eq,-,rep⟩ := spec_imp_exists (idSet_insert_spec hy id (by omega))
  cases Result.ok_injective (eq.symm.trans ins)
  have size : (if id.val ∈ ys then ys else ys ++ [id.val]).length ≤ 2^55 + 1 := by
    split <;> simp <;> omega
  obtain ⟨r,eq,-,all⟩ := spec_imp_exists (idSet_insert_all_spec hx rep (by omega))
  cases Result.ok_injective (eq.symm.trans joinCall)
  obtain ⟨rs,bound,zs,hz,final⟩ := endSet
  refine ⟨rs,bound,_,rep,fun x mem => final x ?_⟩
  rw [← hz.1,all.1]
  exact mem_idUnion.mpr (.inr mem)

def ListStorage : ListCheck := fun W h s l lists V hv out =>
  W.list_read h s l lists = ok (V,hv,out) ∧ Kept lists ∧ Kept s.reads ∧ Kept out ∧
  ((RowsAbsent W h s.«instance» l hv ∧ lists = out) ∨
    ∃ p mid ids b, RowsMade W h s.«instance» l p hv ∧
      s.reads.copy = ok mid ∧ Kept mid ∧ W.insert_id p mid = ok (V,ids) ∧ Kept ids ∧
      Inserts mid.index ids.index ∧ lists.insert_all ids = ok (b,out) ∧ Inserts lists.index out.index)

theorem listStorage {W h s l lists V hv out} (word : Usize.max = 2^64-1)
    (init : Kept lists) (input : Kept (Reached.reads s)) (run : ListRun W h s l lists V hv out) :
    ListStorage W h s l lists V hv out := by
  obtain ⟨call,cap,endSet⟩ := run
  refine ⟨call,init,input,?_⟩
  unfold eval.query.world.World.list_read at call
  obtain ⟨⟨lp,h1⟩,place,call⟩ := (bind_eq_ok ..).mp call
  cases lp with
  | none =>
    cases Result.ok_injective call
    exact ⟨init,.inl ⟨rowsAbsent place cap,rfl⟩⟩
  | some p =>
    obtain ⟨mid,copy,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨X,ids⟩,insert,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨b,last⟩,union,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    have tmp := copiedReads word input.1 copy
    have growth := insertGrowth insert
    refine ⟨keepBuilt word endSet ((keptBuilt init).more (join union)),
      .inr ⟨p,mid,ids,b,rowsMade place cap,copy,tmp,insert,?_,growth,union,join union⟩⟩
    unfold eval.query.world.World.insert_id at insert
    obtain ⟨⟨id,Y⟩,-,insert⟩ := (bind_eq_ok ..).mp insert
    obtain ⟨⟨changed,result⟩,ins,insert⟩ := (bind_eq_ok ..).mp insert
    cases Result.ok_injective insert
    exact keepBuilt word (insertedSmall word init.1 tmp.1 ins union endSet)
      ((keptBuilt tmp).more growth)

theorem appOwned {W h s n v X hx} (paid : AppStorage W h s n (.Ok v,X,hx)) : Owned v := by
  obtain ⟨-,-,d,-,branch⟩ := paid
  rcases branch with ⟨-,eq⟩ | ⟨owner,e,f,h1,-,-,r,V,h2,base,path,js,pid,-,-,-,-,-,-,-,-,op⟩
  · cases eq
    exact emptyOwned
  exact op.1

theorem rowOwned {W h s l k v X hx} (paid : RowStorage W h s l k (.Ok v,X,hx)) : Owned v := by
  rcases paid.2.2 with ⟨-,eq⟩ | ⟨lp,h1,-,r,V,h2,lid,base,key,j,-,-,-,-,-,-,paid,-⟩
  · cases eq
    exact emptyOwned
  exact paid.2.1.1

end Lemma.Machine.GlobalBytes
