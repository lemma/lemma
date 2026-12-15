module
public import Proofs.Machine.BytesRecords

/-! The two tables modified by class_root, including the early return. -/

@[expose] public section

open Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Aeneas Aeneas.Std Result WP ControlFlow Lemma.Link.QueryWorld Lemma.eval.table

namespace Lemma.Machine.GlobalBytes

theorem writeStep (word : Usize.max = 2^64-1) {a b key value}
    (write : TableWrite a b key value) (size : ClassIndex b) : MemoStep a b := by
  refine ⟨?_,fun _ new prior => classWriteHistory word new prior.1 write size⟩
  obtain ⟨added,insert⟩ := write
  exact .step .refl insert

def TableSteps (W V : eval.query.world.World) : Prop :=
  MemoStep W.classes V.classes ∧ MemoStep W.reached V.reached

theorem idUnchanged {W : eval.query.world.World} {p i X}
    (call : W.id p = ok (i,X)) : X.classes = W.classes ∧ X.reached = W.reached ∧ X.renamer = W.renamer := by
  unfold eval.query.world.World.id at call
  obtain ⟨⟨id,pt⟩,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨a,b,c,d,e⟩,_,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  exact ⟨rfl,rfl,rfl⟩

/-- A path includes duplicate inserts. Its action on an incoming history
pays for the actual spare slots, even on a segment with no growth. -/
structure IndexSteps (a b : CanonIndices) : Prop where
  tables : MemoStep a.1 b.1 ∧ MemoStep a.2.1 b.2.1
  memo : MemoStep a.2.2.1 b.2.2.1
  records : RecordSteps a.2.2.2 b.2.2.2

theorem IndexSteps.refl {a} : IndexSteps a a := ⟨⟨.refl,.refl⟩,.refl,.refl⟩

theorem IndexSteps.trans {a b c} (x : IndexSteps a b) (y : IndexSteps b c) : IndexSteps a c :=
  ⟨⟨x.1.1.trans y.1.1,x.1.2.trans y.1.2⟩,x.2.trans y.2,x.records.trans y.records⟩

theorem IndexSteps.keep {W V} (steps : IndexSteps (indices W) (indices V))
    (prior : CanonHistory W) : CanonHistory V := by
  obtain ⟨first,new,classes,reached,memo⟩ := prior
  exact ⟨first,new,steps.1.1.keep first new classes,steps.1.2.keep first new reached,
    steps.2.keep first new memo⟩

theorem ImageHistory.steps {W V} (image : ImageHistory W V)
    (path : RecordSteps W.table.records.val V.table.records.val) :
    IndexSteps (indices W) (indices V) := by
  unfold indices
  rw [image.1,image.2.1]
  exact ⟨⟨.refl,.refl⟩,image.2.2,path⟩

theorem idSteps {W : eval.query.world.World} {p i X} (call : W.id p = ok (i,X)) :
    IndexSteps (indices W) (indices X) := by
  obtain ⟨cl,re,rn⟩ := idUnchanged call
  unfold indices
  rw [cl,re,rn]
  exact ⟨⟨.refl,.refl⟩,.refl,.pad (idPadding call)⟩

open Lemma.Ir Lemma.Ir.Room

variable {P : Program} {A : Annotations} {N : Nat}

theorem recallSteps (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap)
    {W h p q} (run : RecallRun P A N W h p q) : IndexSteps (indices W) (indices q.2.1) := by
  obtain ⟨i,V,lookup,hit | wait | image⟩ := run
  · rw [hit.2]
    exact idSteps lookup
  · rw [wait.2]
    exact idSteps lookup
  obtain ⟨c,_,_,_,call,inverse⟩ := image
  have space := inverseSpace word plan inverse
  exact (idSteps lookup).trans ((materialHistory space).steps (materialRecords call space))

theorem readSteps (word : Usize.max = 2^64-1) {a b} (run : FundedReads a b) :
    IndexSteps a b := by
  obtain ⟨P,A,N,plan,chain⟩ := run
  induction chain with
  | refl => exact .refl
  | lookup call => exact idSteps call
  | @read W h p q call run source =>
    have steps := recallSteps word plan run
    obtain ⟨result,V,hv⟩ := q
    cases result with
    | Err => exact steps
    | Ok r =>
      exact ⟨steps.tables,steps.memo,steps.records.trans (.copy call (source plan r rfl) trivial)⟩
  | trans _ _ left right => exact left.trans right

theorem classSteps (word : Usize.max = 2^64-1) {W h root r V hv}
    (trace : ClassTrace RootStorage W h root) (call : W.class_root h root = ok (r,V,hv)) :
    IndexSteps (indices W) (indices V) := by
  obtain ⟨one,h1,d,rows,⟨answer,X,hx⟩,v,u,norm,site,sv,keys,su,reach,path,reads,change,same,_,cap,_,write⟩ := trace
  have reached : MemoStep W.reached X.reached := by
    rcases change with eq | ⟨bit,ins⟩
    · change X.reached = W.reached at eq
      rw [eq]
      exact .refl
    exact writeStep word ins cap
  have path := readSteps word reads
  have memo : MemoStep W.renamer.memo X.renamer.memo := path.memo
  have records : RecordSteps W.table.records.val X.table.records.val := path.records
  change X.classes = W.classes at same
  simp only [eval.query.world.World.class_root,uncurry_apply_pair,norm.1,site,keys,reach,bind_ok] at call
  cases answer with
  | Err p =>
    simp only [branch_err',from_residual_err',bind_ok] at call
    cases Result.ok_injective call
    exact ⟨⟨by change MemoStep W.classes V.classes; rw [same]; exact .refl,reached⟩,memo,records⟩
  | Ok found =>
    obtain ⟨t,x,insert,size,read⟩ := write
    have classes : MemoStep W.classes t := by rw [← same]; exact writeStep word insert size
    obtain ⟨added,ins⟩ := insert
    simp only [branch_ok',bind_ok] at call
    obtain ⟨b,_,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
    cases found <;> simp only [Bool.false_eq_true,↓reduceIte] at ins read <;>
      simp only [ite_self,Bool.false_eq_true,↓reduceIte,bind_ok,ins,uncurry_apply_pair,read] at call <;>
      cases Result.ok_injective call <;> exact ⟨⟨classes,reached⟩,memo,records⟩

theorem globalSteps (word : Usize.max = 2^64-1) {a b} (changes : CanonChanges a b) :
    IndexSteps a b := by
  induction changes with
  | refl => exact .refl
  | reads path => exact readSteps word path
  | select call trace => exact classSteps word (classStorage word trace) call
  | trans _ _ left right => exact left.trans right

/-- Only the class call can change these two indices. A rename, when
needed, starts at its returned memo, including any nested walk changes. -/
def ScanStep (z : CState) (step : ControlFlow CState CanonAnswer) : Prop :=
  IndexSteps (indices (scanWorld z)) (indices (scanTarget step)) ∧
    ((scanTarget step).renamer = (scanWorld z).renamer ∨
      ∃ h root r V hv, (scanWorld z).class_root h root = ok (r,V,hv) ∧
        IndexSteps (indices (scanWorld z)) (indices V) ∧
        MemoStep V.renamer.memo (scanTarget step).renamer.memo)

theorem scanWorldAt (W h cur swaps start more) :
    scanWorld (ctup W h cur swaps start more) = W := rfl

theorem scanFalse {id W h cur swaps start step}
    (call : visitBody id (ctup W h cur swaps start false) = ok step) :
    ScanStep (ctup W h cur swaps start false) step := by
  simp only [visitBody,ctup,eval.query.world.World.canonicalize_loop.body,
    Bool.false_eq_true,↓reduceIte] at call
  obtain ⟨⟨c,X⟩,lookup,call⟩ := (bind_eq_ok ..).mp call
  have rn := (idUnchanged lookup).2.2
  have kept := idSteps lookup
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨_,back⟩,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨_,save⟩,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨o,_,call⟩ := (bind_eq_ok ..).mp call
  split at call
  · obtain ⟨⟨_,set⟩,_,call⟩ := (bind_eq_ok ..).mp call
    rw [← Result.ok_injective call]
    exact ⟨kept,.inl rn⟩
  rw [← Result.ok_injective call]
  exact ⟨kept,.inl rn⟩

theorem scanStep (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap) {id z step}
    (call : visitBody id z = ok step) (run : CanonFrame P A N z step) :
    ScanStep z step := by
  cases run.2 with
  | finish => exact scanFalse call
  | skip =>
    simp only [ScanStep,scanTarget,scanWorldAt]
    exact ⟨.refl,.inl trivial⟩
  | suspend select trace =>
    simp only [ScanStep,scanTarget,scanWorldAt]
    have steps := classSteps word (classStorage word trace) select
    exact ⟨steps,.inr ⟨_,_,_,_,_,select,steps,.refl⟩⟩
  | select selected trace =>
    simp only [ScanStep,scanTarget,scanWorldAt]
    have steps := classSteps word (classStorage word trace) selected
    exact ⟨steps,.inr ⟨_,_,_,_,_,selected,steps,.refl⟩⟩
  | rename select trace rename =>
    simp only [ScanStep,scanTarget,scanWorldAt]
    have tables := classSteps word (classStorage word trace) select
    have moved := renameStep (renameSpace word plan rename)
    exact ⟨⟨tables.1,tables.2.trans moved,tables.records⟩,.inr ⟨_,_,_,_,_,select,tables,moved⟩⟩

theorem scanHistory (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap) {id z t}
    (path : History (visitBody id) (CanonFrame P A N) z t) :
    IndexSteps (indices (scanWorld z)) (indices t.2.1) ∧ History (visitBody id) ScanStep z t := by
  induction path with
  | stop eq tag =>
    have step := scanStep word plan eq tag
    exact ⟨step.1,.stop eq step⟩
  | more eq tag tail ih =>
    have step := scanStep word plan eq tag
    exact ⟨step.1.trans ih.1,.more eq step ih.2⟩

def PaidCanon (W : eval.query.world.World) (h : eval.heap.Heap) (id : Usize) (q : CanonAnswer) : Prop :=
  CanonSpace W h id q ∧ TableSteps W q.2.1 ∧ MemoStep W.renamer.memo q.2.1.renamer.memo ∧
    ∃ cur, W.table.place id = ok cur ∧ History (visitBody id) ScanStep
      (ctup W h cur (alloc.vec.Vec.new _) 0#usize true) q

theorem paidCanon (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap) {W h id q}
    (run : CanonRun P A N W h id q) : PaidCanon W h id q := by
  refine ⟨canonicalSpace word plan run,?_⟩
  obtain ⟨cur,read,path⟩ := run
  have charged := scanHistory word plan path
  rw [scanWorldAt] at charged
  exact ⟨charged.1.1,charged.1.2,cur,read,charged.2⟩

end Lemma.Machine.GlobalBytes
