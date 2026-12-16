module
public import Proofs.Machine.BytesRename

/-! Inverse materialization. At a transition the source frame and
destination frame coexist. Every output id set owns a fresh index. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Ir.Room
open Lemma.Link.HeapSpec Lemma.Link.QueryWorld Lemma.Link.RoomLedger
open Lemma.eval.query.table Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

theorem retainSetAtCapacity {s : IdSet} (space : s.index.entries.val.length + 1 ≤ Usize.max) (room : SetRoom s) (built : Built s) :
    Retained s := by
  obtain ⟨t,new,path⟩ := built
  exact ⟨⟨room,graphRoom room.1 (by decide),graphRoom room.2.1 (by decide),
    graphRoom room.2.2 (by decide)⟩,t,new,indexAtCapacity space new path room.2⟩

theorem retainSet {s : IdSet} (word : Usize.max = 2^64-1) (room : SetRoom s) (built : Built s) :
    Retained s := by
  have cap := room.2.1
  unfold VecFits keyEntryBytes isizeMax at cap
  exact retainSetAtCapacity (by omega) room built

/-- A new index is appended only by a successful PlaceTable.add miss. -/
inductive Padding : List Record → List Record → Prop
  | refl {xs} : Padding xs xs
  | append {W : eval.query.world.World} {p i V r} :
      W.id p = ok (i,V) → Record.empty = ok r →
      V.table.records.val = W.table.records.val ++ [r] →
      Padding W.table.records.val V.table.records.val
  | trans {xs ys zs} : Padding xs ys → Padding ys zs → Padding xs zs

theorem idPadding {W V : eval.query.world.World} {p i} (call : W.id p = ok (i,V)) :
    Padding W.table.records.val V.table.records.val := by
  have lookup := call
  unfold eval.query.world.World.id at call
  obtain ⟨⟨id,pt⟩,add,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨a,b,c,d,e⟩,_,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  unfold PlaceTable.add at add
  obtain ⟨slot,_,add⟩ := (bind_eq_ok ..).mp add
  cases slot with
  | some id =>
    cases Result.ok_injective add
    exact .refl
  | none =>
    obtain ⟨⟨_,t⟩,_,add⟩ := (bind_eq_ok ..).mp add
    obtain ⟨places,_,add⟩ := (bind_eq_ok ..).mp add
    obtain ⟨r,empty,add⟩ := (bind_eq_ok ..).mp add
    obtain ⟨records,push,add⟩ := (bind_eq_ok ..).mp add
    cases Result.ok_injective add
    exact .append lookup empty (Replay.vec_push_ok_val push)

theorem idsHistory {W : eval.query.world.World} {ps s V} (call : W.ids_of ps = ok (s,V)) :
    Built s ∧ Padding W.table.records.val V.table.records.val := by
  unfold eval.query.world.World.ids_of at call
  obtain ⟨first,new,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨p,a,t,r,b,i,j,pt,v,w,b1,c,d,e,f,g,x,y,rn,dt,q,gs,h⟩,run,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  unfold eval.query.world.World.ids_of_loop at run
  refine QueryCanon.loop_ok_inv (fun z => Built z.2.1 ∧ Padding W.table.records.val z.1.table.records.val)
    (fun (_,_,_,_,_,_,_,table,_,_,_,_,_,_,_,_,_,_,_,_,_,_,out) =>
      Built out ∧ Padding W.table.records.val table.records.val) ?_ ⟨builtNew new,.refl⟩ run
  rintro ⟨X,out,k⟩ prior step eq
  simp only [eval.query.world.World.ids_of_loop.body] at eq
  split at eq
  · obtain ⟨place,-,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨⟨id,Y⟩,lookup,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨⟨added,next⟩,ins,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨l,-,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    exact ⟨Built.more prior.1 (single ins),prior.2.trans (idPadding lookup)⟩
  cases Result.ok_injective eq
  exact prior

theorem idsBuilt {W : eval.query.world.World} {ps s V} (call : W.ids_of ps = ok (s,V)) :
    Built s := (idsHistory call).1

theorem idGrowth {work s src z t} (run : IdMoves work s src z t) :
    z.2.2.1.items.val <+: t.2.2.items.val ∧ Inserts z.2.2.1.index t.2.2.index := by
  induction run with
  | stop eq done =>
    unfold IdMove at done; simp only at done; rw [done]
    exact ⟨List.prefix_refl _,.refl⟩
  | more eq action tail ih =>
    obtain ⟨_,_,_,_,_,_,ins⟩ := action
    exact ⟨(insertPrefix ins).trans ih.1,(single ins).trans ih.2⟩

theorem swapBuilt {work s W h src dst V hv} (run : IdSwap work s W h src dst V hv) : Built dst := by
  obtain ⟨first,new,path⟩ := run
  exact (builtNew new).more (idGrowth path).2

def PartSets (check : IdSet → Prop) (p : Parts) := check p.lists ∧ check p.insts ∧ check p.other

def RepSets (check : IdSet → Prop) : Rep → Prop
  | .Single _ => True
  | .Top p | .Plain _ p => PartSets check p

theorem partsBuilt {work s W h src dst V hv} (run : PartMoves work s W h src dst V hv) :
    PartSets Built dst := by
  obtain ⟨_,_,_,_,_,x,_,y,_,z⟩ := run
  exact ⟨swapBuilt x,swapBuilt y,swapBuilt z⟩

theorem repBuilt {work s W h src dst V hv} (run : RepMoves work s W h src dst V hv) :
    RepSets Built dst := by
  cases src <;> cases dst <;> simp only [RepMoves,RepSets] at run ⊢
  all_goals exact partsBuilt run

theorem repStart {src r : Rep} (copy : src.copy = ok r) : RepSets Built r := by
  have parts {x y : Parts} (eq : x.copy = ok y) : PartSets Built y := by
    unfold Parts.copy at eq
    obtain ⟨a,ca,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨b,cb,eq⟩ := (bind_eq_ok ..).mp eq
    obtain ⟨c,cc,eq⟩ := (bind_eq_ok ..).mp eq
    cases Result.ok_injective eq
    exact ⟨copyBuilt ca,copyBuilt cb,copyBuilt cc⟩
  cases src <;> simp only [Rep.copy] at copy
  case Single => cases Result.ok_injective copy; exact trivial
  all_goals
    obtain ⟨p,eq,copy⟩ := (bind_eq_ok ..).mp copy
    cases Result.ok_injective copy
    exact parts eq

theorem retainRep {r} (word : Usize.max = 2^64-1) (room : RepRoom r) (built : RepSets Built r) :
    RepSets Retained r := by
  cases r <;> simp only [RepRoom,RepSets] at room built ⊢
  all_goals exact ⟨retainSet word room.1 built.1,retainSet word room.2.1 built.2.1,
    retainSet word room.2.2 built.2.2⟩

def MatSpace (z : MatCursor) : Prop :=
  RepRoom z.2.2.1 ∧ RepSets Retained z.2.2.1 ∧ Retained z.2.2.2.1 ∧
    GraphRoom z.2.2.2.2.1.val.length 16 ∧ GraphRoom z.2.2.2.2.2.1.val.length 16

theorem matSpace {P : Program} {A N} {a : ARec} {z : MatCursor} (word : Usize.max = 2^64-1)
    (plan : P.queryRoom A N ≤ roomCap) (fam : a.families.length ≤ 2^55)
    (reads : a.reads.length ≤ 2^55) (frame : MatFrame P A N a z)
    (rep : RepSets Built z.2.2.1) (elems : Built z.2.2.2.1) : MatSpace z := by
  obtain ⟨nodes,b,bound,⟨hr,⟨ts,ht,ft⟩,hf,hd⟩,f,d⟩ := frame
  have cells := (cells_budget plan bound).trans (show 2^55 ≤ 2^56 by decide)
  have room := repRoom_of_rep hr cells
  refine ⟨room,retainRep word room rep,retainSet word (setRoom_of_count ht ?_) elems,
    wideRoomOf ((hf.length_eq.trans f).le.trans fam) (by decide),
    wideRoomOf ((hd.length_eq.trans d).le.trans reads) (by decide)⟩
  rw [← ht.1,List.length_map]
  apply QueryAStep.idSet_len_le ht
  intro i hi
  obtain ⟨t,_,held⟩ := QuerySearch.forall₂_mem_left ft hi
  exact (Lists.thunk_lt held).trans_le cells

abbrev MatStorage (work : RenameCheck) (id : Usize) :=
  History (fun (W,h,r,e,f,d,k) => eval.query.world.World.materialize_loop.body id W h r e f d k)
    (fun z t => MatSpace z ∧ MatMove work id z t)

theorem matStorage {P : Program} {A N id z t} {a : ARec} (word : Usize.max = 2^64-1)
    (plan : P.queryRoom A N ≤ roomCap) (fam : a.families.length ≤ 2^55)
    (reads : a.reads.length ≤ 2^55) (run : MatMoves P A N a id z t)
    (rep : RepSets Built z.2.2.1) (elems : Built z.2.2.2.1) :
    MatSpace z ∧ MatStorage (RenameRun P A N) id z t := by
  induction run with
  | stop eq facts =>
    have paid := matSpace word plan fam reads facts.1 rep elems
    exact ⟨paid,.stop eq ⟨paid,facts.2⟩⟩
  | @more z u t eq facts tail ih =>
    have paid := matSpace word plan fam reads facts.1 rep elems
    refine ⟨paid,.more eq ⟨paid,facts.2⟩ ?_⟩
    obtain ⟨W,h,r,e,f,d,k⟩ := z
    obtain ⟨Y,hy,r',e',f',d',j⟩ := u
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,part,_,ids,_⟩ := facts.2
    exact (ih (repBuilt part) (swapBuilt ids)).2

def MaterialSpace (work : RenameCheck) (W : eval.query.world.World) (h : eval.heap.Heap)
    (id c : Usize) (q : eval.query.world.World × eval.heap.Heap) : Prop :=
  ∃ v src r e f d, ∃ X : eval.query.world.World, ∃ r' e', ∃ f' d' : PlaceVec,
    ∃ is, ∃ Y : eval.query.world.World, ∃ js Z,
    W.swaps.val[id.val]? = some v ∧ GraphRoom v.val.length 16 ∧
    W.table.records.val[c.val]? = some src ∧ RecordRoom src ∧
    src.rep.copy = ok r ∧ CopiesOfRep r ∧ src.elems.copy = ok e ∧ CopiedIndex e ∧
    eval.query.world.places_in W.table src.families = ok f ∧
    eval.query.world.places_in W.table src.reads = ok d ∧
    MatStorage work id (W,h,r,e,f,d,v.len) (tup X (q.2,r',e',f',d')) ∧
    X.ids_of f'.deref = ok (is,Y) ∧ Y.ids_of d'.deref = ok (js,Z) ∧
    Retained is ∧ Retained js ∧
    q.1.renamer = X.renamer ∧ q.1.classes = W.classes ∧ q.1.reached = W.reached ∧
    q.1.table.records.val[id.val]? = some {src with rep := r', elems := e', families := is, reads := js} ∧
    RecordRoom {src with rep := r', elems := e', families := is, reads := js} ∧
    X.table = W.table ∧
    Z.table.set id {src with rep := r', elems := e', families := is, reads := js} = ok q.1.table ∧
    q.1.table.records.val = Z.table.records.val.set id.val {src with rep := r', elems := e', families := is, reads := js}

theorem materialSpace {P : Program} {A N W h id c q} (word : Usize.max = 2^64-1)
    (plan : P.queryRoom A N ≤ roomCap) (run : MaterialRun P A N (Pid P A N) W h id c q) :
    MaterialSpace (RenameRun P A N) W h id c q := by
  obtain ⟨nodes,ps,out,v,src,a,r,e,f,d,X,r',e',f',d',is,Y,js,Z,b,slot,sw,stored,rep,cells,places,
    fam,reads,cr,ce,cf,cd,path,fi,di,memo,classes,reach,write,last,dest,same,set,replace,final⟩ := run
  have cap := (limitsFit plan).places
  have size := places.trans cap
  have before := recordRoom_of_rep rep ((cells_budget plan cells).trans (by decide)) (size.trans (by decide))
  have after := recordRoom_of_rep final ((cells_budget plan last).trans (by decide)) (dest.trans (cap.trans (by decide)))
  obtain ⟨init,trace⟩ := matStorage word plan (fam.trans size) (reads.trans size) path
    (repStart cr) (copyBuilt ce)
  exact ⟨v,src,r,e,f,d,X,r',e',f',d',is,Y,js,Z,slot,wideRoomOf (cells_budget plan sw) (by decide),
    stored,before,cr,repCopies word cr init.1,ce,copiedIndex word ce init.2.2.1.1.1,cf,cd,trace,
    fi,di,retainSet word after.2.2.1 (idsBuilt fi),retainSet word after.2.2.2 (idsBuilt di),memo,classes,reach,write,after,same,set,replace⟩

end Lemma.Machine.GlobalBytes
