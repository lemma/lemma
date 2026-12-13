module
public import Proofs.Machine.BytesKeyPrefix
public import Proofs.Machine.BytesLookup

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

namespace Lemma.Machine.GlobalBytes

def ChoiceWork (a : At) (h : eval.heap.Heap) (x : Usize) (run out : KeyRun) :=
  eval.cells.instance_of_value h x = ok none ∨
    ∃ i len hv keys ans, eval.cells.instance_of_value h x = ok (some i) ∧
      eval.keyed.key_len a.ctx h i = ok len ∧ len.val ≤ 2^20 ∧
      choice_of_loop0 h a.ctx.program a.ctx.annotations a.ctx.tables a.ctx.request i len
        (alloc.vec.Vec.new _) 0#usize = ok (hv,keys) ∧ keys.val.length = len.val ∧
      KeyFrames a.ctx h i len.val hv ∧
      GraphRoom keys.val.length placeBytes ∧ reps_in_order a.look keys.deref = ok ans ∧
      OrderedResult a.look keys.deref ans ∧
      match ans with
      | .Err _ => out = run
      | .Ok rs => ∃ c t f b, choice_of_loop1 rs (rs.len = keys.len) false false true 0#usize = ok (c,t,f,b) ∧
        if c then choice_of_loop2 run.reads keys 0#usize = ok out.reads ∧
          out.reads.val = run.reads.val ++ keys.val ∧ GraphRoom out.reads.val.length placeBytes ∧
          run.pool.push ⟨x,keys,b⟩ = ok out.pool ∧ GraphRoom out.pool.val.length 40
        else out = run

def PaidChoice (a : At) (xs : IdVec) (z : ScanState) (out : ControlFlow ScanState ScanEnd) :=
  match out with
  | .done _ => True
  | .cont (h,r,_,_) =>
    ∃ x ans, xs.val[z.2.2.2.val]? = some x ∧ choice_of z.1 a x z.2.1 = ok (ans,h,r) ∧
      ChoiceWork a z.1 x z.2.1 r

def PaidChoices (a : At) (xs : IdVec) (nr np : Nat) (z : ScanState) (r : ScanEnd) :=
  GraphRoom xs.val.length idBytes ∧ GraphRoom z.2.1.starts.val.length idBytes ∧
  GraphRoom z.2.1.reads.val.length placeBytes ∧ GraphRoom nr placeBytes ∧ GraphRoom np 40 ∧
  History (choiceBody a xs) (PaidChoice a xs) z r

theorem choiceWork (word : Usize.max = 2^64-1) {P a h x run ans hv out}
    (arity : ∀ j ps, keyPlaces P j = some ps → ps.length ≤ 2^20)
    (copies : KeyCopies a.look) {grow} (s : ChoiceSlice P a h x grow)
    (funded : h.cells.val.length + grow ≤ 2^55)
    (reads : run.reads.val.length ≤ 2^56) (pool : run.pool.val.length < 2^56)
    (call : choice_of h a x run = ok (ans,hv,out)) : ChoiceWork a h x run out := by
  rcases s with miss | ⟨i,j,ps,len,h1,keys,r,inst,places,size,n,made,k,ordered,frames⟩
  · exact .inl miss
  have cap := arity j ps places
  refine .inr ⟨i,len,h1,keys,r,inst,size,by omega,made,k.trans n.symm,by rw [n]; exact frames funded,
    graphRoomOf (by unfold graphLimit; omega) (by decide),ordered,
    copies _ (by rw [QueryAStep.deref_val]; omega) _ ordered,?_⟩
  unfold choice_of at call
  simp only [inst,bind_ok,size,made,Std.uncurry_apply_pair,ordered] at call
  cases r with
  | Err q =>
    simp only [branch_err',bind_ok,from_residual_err'] at call
    cases Result.ok_injective call
    rfl
  | Ok rs =>
    simp only [branch_ok',bind_ok] at call
    obtain ⟨⟨c,t,f,b⟩,flags,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨c,t,f,b,flags,?_⟩
    cases c with
    | false =>
      simp only [Std.uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] at call
      cases Result.ok_injective call
      simp
    | true =>
      simp only [Std.uncurry_apply_pair,↓reduceIte] at call ⊢
      obtain ⟨t1,_,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨f1,_,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨rd,push,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨v,add,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      obtain ⟨y,eq,append⟩ := spec_imp_exists (choice_push_spec run.reads keys (by omega))
      cases Result.ok_injective (eq.symm.trans push)
      refine ⟨push,append,graphRoomOf ?_ (by decide),add,graphRoomOf ?_ (by decide)⟩
      · dsimp only
        rw [append,List.length_append]
        unfold graphLimit; omega
      · dsimp only
        rw [Replay.vec_push_ok_val add,List.length_append,List.length_singleton]
        unfold graphLimit; omega

def PaidElement (a : At) (v : Usize) (z : ScanState) (out : ControlFlow ScanState ScanEnd) :=
  match out with
  | .done _ => True
  | .cont (h,r,_,_) =>
    KeyRunBytes z.2.1 ∧ ∃ ans extra count, element_keys z.1 a v z.2.2.2 z.2.1 = ok (ans,h,r) ∧
      (∃ t hv, ElementWrites z.1 v z.2.2.2 t hv) ∧
      ElementScanWith (PaidChoices a) a z.1 v z.2.2.2 z.2.1 extra count

theorem paidElements {w heap gs R Φ l val ts a v n r}
    (prem : KeyedPrem w heap gs R Φ l) (pin : ∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val val)
    (hv : val.asList? = some ts) (copies : KeyCopies a.look)
    (funds : heap.cells.val.length + (ts.map (elemGrow w.ctx.prog (repOf (hideR gs R)))).sum ≤ 2^55)
    (path : ElementVisits w.ctx.prog a v n (repOf (hideR gs R)) ts heap r) :
    History (elementBody a v n) (PaidElement a v) (heap,freshKeyRun,none,0#usize) r := by
  obtain ⟨-,-,-,-,reads,pool⟩ := prem.2.2 val ts pin hv
  apply checkedHistory path
  rintro z (u|u) proof
  case done => trivial
  obtain ⟨before,ans,extra,count,step,le,lt,charge,t,h,elt,scan⟩ := proof
  have prior := (keyRunBytesOf prem pin hv before).1
  have wrote := elementStores elt
  have cap : h.cells.val.length + extra ≤ 2^55 := (Nat.add_le_add_right wrote.2.1 extra).trans (charge.trans funds)
  refine ⟨prior,ans,extra,count,step,⟨t,h,wrote.2.2 (by omega)⟩,t,h,elt,?_⟩
  rcases scan with miss | ⟨xs,start,rd,top,res,nr,np,src,push,len,rle,ple,call,visits⟩
  · exact .inl miss
  have bound : rd.val.length ≤ z.2.1.reads.val.length + 1 := by
    rcases src with ⟨x,-,-,rfl,-⟩ | ⟨p,r,-,-,add,-⟩
    · omega
    rw [Replay.vec_push_ok_val add,List.length_append,List.length_singleton]
  refine .inr ⟨xs,start,rd,top,res,nr,np,src,push,len,rle,ple,call,
    graphRoomOf (by unfold graphLimit; omega) (by decide),?_,
    graphRoomOf (by dsimp only; unfold graphLimit; omega) (by decide),
    graphRoomOf (by unfold graphLimit; omega) (by decide),
    graphRoomOf (by unfold graphLimit; omega) (by decide),?_⟩
  · dsimp only
    rw [Replay.vec_push_ok_val push,List.length_append,List.length_singleton]
    exact graphRoom prior.starts (by decide)
  apply checkedHistory visits
  rintro y (u|u) visit
  case done => trivial
  obtain ⟨rc,pc,x,b,idx,eq,grow,paid,slice⟩ := visit
  exact ⟨x,b,idx,eq,choiceWork prem.1 prem.2.1 copies slice (paid.trans cap) (by omega) (by omega) eq⟩

end Lemma.Machine.GlobalBytes
