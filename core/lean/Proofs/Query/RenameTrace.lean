module
public import Proofs.Query.RustCanonBelow
public import Proofs.Query.RustWorldSwap
public import Proofs.Query.RoomLedger

/-! Generated calls during inverse swaps. Each child traversal starts
at the memo and heap left by its immediate predecessor. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryCanon
open Lemma.Ir Lemma.Ir.Room Lemma.Link.RoomLedger Lemma.Machine
open Lemma.eval.query.canon Lemma.eval.query.table

namespace Lemma.Link.QueryWorld

abbrev RenameCheck := Renamer → eval.heap.Heap → Swap → Usize → Renamer → eval.heap.Heap → Prop

def RenameRun (P : Program) (A : Annotations) (N : Nat) : RenameCheck := fun r h s id last final =>
  ∃ nodes a b B p n, WfHeap nodes h ∧ CellsSmall h ∧ Stands nodes h id.val ∧
    PathRep h s.a.val a ∧ PathRep h s.b.val b ∧
    h.cells.val.length + missingR r s h id.val * B ≤ Hcells P A N ∧
    r.memo.entries.val.length + missingR r s h id.val ≤ Hren P A N ∧
    CellTrace nodes h r s id.val B (r.memo,h,p,n) (last.memo,final)

abbrev SwapCursor (α : Type) := Renamer × eval.heap.Heap × α × Usize
abbrev SwapEnd (α : Type) := Renamer × eval.heap.Heap × α
abbrev PlaceVec := alloc.vec.Vec eval.outcome.Place

def IdMove (work : RenameCheck) (s : Swap) (src : IdSet) (z : SwapCursor IdSet)
    (step : ControlFlow (SwapCursor IdSet) (SwapEnd IdSet)) : Prop :=
  match step with
  | .done q => q = (z.1,z.2.1,z.2.2.1)
  | .cont u => ∃ id x b, src.items.val[z.2.2.2.val]? = some id ∧
      z.1.cell z.2.1 s id = ok (x,u.1,u.2.1) ∧ work z.1 z.2.1 s id u.1 u.2.1 ∧
      z.2.2.1.insert x = ok (b,u.2.2.1)

abbrev IdMoves (work : RenameCheck) (s : Swap) (src : IdSet) :=
  History (fun (r,h,out,i) => eval.query.world.World.swap_ids_loop.body s src r h out i)
    (IdMove work s src)

def IdSwap (work : RenameCheck) (s : Swap) (W : eval.query.world.World) (h : eval.heap.Heap)
    (src dst : IdSet) (V : eval.query.world.World) (hv : eval.heap.Heap) : Prop :=
  ∃ first, IdSet.new = ok first ∧
    IdMoves work s src (W.renamer,h,first,0#usize) (V.renamer,hv,dst)

def PlaceMove (work : RenameCheck) (s : Swap) (src : Slice eval.outcome.Place)
    (z : SwapCursor PlaceVec) (step : ControlFlow (SwapCursor PlaceVec) (SwapEnd PlaceVec)) : Prop :=
  match step with
  | .done q => q = (z.1,z.2.1,z.2.2.1)
  | .cont u => ∃ p x, src.val[z.2.2.2.val]? = some p ∧
      z.1.place z.2.1 s p = ok (x,u.1,u.2.1) ∧ work z.1 z.2.1 s p.frame u.1 u.2.1 ∧
      z.2.2.1.push x = ok u.2.2.1

abbrev PlaceMoves (work : RenameCheck) (s : Swap) (src : Slice eval.outcome.Place) :=
  History (fun (r,h,out,i) => eval.query.world.World.swap_places_loop.body s src r h out i)
    (PlaceMove work s src)

def PartMoves (work : RenameCheck) (s : Swap) (W : eval.query.world.World) (h : eval.heap.Heap)
    (src dst : Parts) (V : eval.query.world.World) (hv : eval.heap.Heap) : Prop :=
  ∃ X hx Y hy,
    W.swap_ids h s src.lists = ok (dst.lists,X,hx) ∧ IdSwap work s W h src.lists dst.lists X hx ∧
    X.swap_ids hx s src.insts = ok (dst.insts,Y,hy) ∧ IdSwap work s X hx src.insts dst.insts Y hy ∧
    Y.swap_ids hy s src.other = ok (dst.other,V,hv) ∧ IdSwap work s Y hy src.other dst.other V hv

def RepMoves (work : RenameCheck) (s : Swap) (W : eval.query.world.World) (h : eval.heap.Heap)
    (src dst : Rep) (V : eval.query.world.World) (hv : eval.heap.Heap) : Prop :=
  match src,dst with
  | .Single _, .Single _ => src = dst ∧ V = W ∧ hv = h
  | .Top p,.Top q | .Plain _ p,.Plain _ q => PartMoves work s W h p q V hv
  | _,_ => False

abbrev MatCursor := eval.query.world.World × eval.heap.Heap × Rep × IdSet × PlaceVec × PlaceVec × Usize
abbrev MatEnd := WTup (eval.heap.Heap × Rep × IdSet × PlaceVec × PlaceVec)

def MatMove (work : RenameCheck) (id : Usize) (z : MatCursor)
    (step : ControlFlow MatCursor MatEnd) : Prop :=
  let (W,h,r,e,f,d,k) := z
  match step with
  | .done t => k.val = 0 ∧ t = tup W (h,r,e,f,d)
  | .cont (Y,hy,r',e',f',d',j) =>
    ∃ v s V hv X hx Z hz, W.swaps.val[id.val]? = some v ∧ v.val[j.val]? = some s ∧
      W.swap_rep h s r = ok (r',V,hv) ∧ RepMoves work s W h r r' V hv ∧
      V.swap_ids hv s e = ok (e',X,hx) ∧ IdSwap work s V hv e e' X hx ∧
      X.swap_places hx s f.deref = ok (f',Z,hz) ∧
      PlaceMoves work s f.deref (X.renamer,hx,alloc.vec.Vec.new _,0#usize) (Z.renamer,hz,f') ∧
      Z.swap_places hz s d.deref = ok (d',Y,hy) ∧
      PlaceMoves work s d.deref (Z.renamer,hz,alloc.vec.Vec.new _,0#usize) (Y.renamer,hy,d')

open Lemma.Ir.Demand Lemma.Link.QueryTable

def MatFrame (P : Program) (A : Annotations) (N : Nat) (a : ARec) (z : MatCursor) : Prop :=
  ∃ nodes b, z.2.1.cells.val.length ≤ Hcells P A N ∧
    MatRep nodes z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 b ∧
    b.families.length = a.families.length ∧ b.reads.length = a.reads.length

abbrev MatMoves (P : Program) (A : Annotations) (N : Nat) (a : ARec) (id : Usize) :=
  History (fun (W,h,r,e,f,d,k) => eval.query.world.World.materialize_loop.body id W h r e f d k)
    (fun z t => MatFrame P A N a z ∧ MatMove (RenameRun P A N) id z t)

def MaterialRun (P : Program) (A : Annotations) (N limit : Nat) (W : eval.query.world.World)
    (h : eval.heap.Heap) (id c : Usize) (q : eval.query.world.World × eval.heap.Heap) : Prop :=
  ∃ nodes ps out v src a r e f d, ∃ X : eval.query.world.World, ∃ r' e', ∃ f' d' : PlaceVec, ∃ is, ∃ Y : eval.query.world.World, ∃ js Z b,
    W.swaps.val[id.val]? = some v ∧ v.val.length ≤ Hcells P A N ∧
    W.table.records.val[c.val]? = some src ∧ RecordRep nodes h ps src a ∧
    h.cells.val.length ≤ Hcells P A N ∧ ps.length ≤ Pid P A N ∧
    a.families.length ≤ ps.length ∧ a.reads.length ≤ ps.length ∧
    src.rep.copy = ok r ∧ src.elems.copy = ok e ∧
    eval.query.world.places_in W.table src.families = ok f ∧
    eval.query.world.places_in W.table src.reads = ok d ∧
    MatMoves P A N a id (W,h,r,e,f,d,v.len) (tup X (q.2,r',e',f',d')) ∧
    X.ids_of f'.deref = ok (is,Y) ∧ Y.ids_of d'.deref = ok (js,Z) ∧
    q.1.renamer = X.renamer ∧ q.1.classes = W.classes ∧ q.1.reached = W.reached ∧
    q.1.table.records.val[id.val]? = some {src with rep := r', elems := e', families := is, reads := js} ∧
    q.2.cells.val.length ≤ Hcells P A N ∧ out.length ≤ limit ∧
    X.table = W.table ∧
    Z.table.set id {src with rep := r', elems := e', families := is, reads := js} = ok q.1.table ∧
    q.1.table.records.val = Z.table.records.val.set id.val {src with rep := r', elems := e', families := is, reads := js} ∧
    RecordRep nodes q.2 out {src with rep := r', elems := e', families := is, reads := js} b

end Lemma.Link.QueryWorld
