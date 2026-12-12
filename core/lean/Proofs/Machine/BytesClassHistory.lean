module
public import Proofs.Machine.BytesPrivateHistory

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

theorem classSteps (word : Usize.max = 2^64-1) {W h root r V hv}
    (trace : ClassTrace RootStorage W h root) (call : W.class_root h root = ok (r,V,hv)) :
    TableSteps W V := by
  obtain ⟨one,h1,d,rows,⟨answer,X,hx⟩,v,u,norm,site,sv,keys,su,reach,path,change,same,_,cap,_,write⟩ := trace
  have reached : MemoStep W.reached X.reached := by
    rcases change with eq | ⟨bit,ins⟩
    · change X.reached = W.reached at eq
      rw [eq]
      exact .refl
    exact writeStep word ins cap
  change X.classes = W.classes at same
  simp only [eval.query.world.World.class_root,uncurry_apply_pair,norm.1,site,keys,reach,bind_ok] at call
  cases answer with
  | Err p =>
    simp only [branch_err',from_residual_err',bind_ok] at call
    cases Result.ok_injective call
    exact ⟨by rw [same]; exact .refl,reached⟩
  | Ok found =>
    obtain ⟨t,x,insert,size,read⟩ := write
    have classes : MemoStep W.classes t := by rw [← same]; exact writeStep word insert size
    obtain ⟨added,ins⟩ := insert
    simp only [branch_ok',bind_ok] at call
    obtain ⟨b,_,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
    cases found <;> simp only [Bool.false_eq_true,↓reduceIte] at ins read <;>
      simp only [ite_self,Bool.false_eq_true,↓reduceIte,bind_ok,ins,uncurry_apply_pair,read] at call <;>
      cases Result.ok_injective call <;> exact ⟨classes,reached⟩

theorem idUnchanged {W : eval.query.world.World} {p i X}
    (call : W.id p = ok (i,X)) : X.classes = W.classes ∧ X.reached = W.reached ∧ X.renamer = W.renamer := by
  unfold eval.query.world.World.id at call
  obtain ⟨⟨id,pt⟩,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨a,b,c,d,e⟩,_,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  exact ⟨rfl,rfl,rfl⟩

/-- Only the class call can change these two indices. A rename, when
needed, starts at its returned memo, including any nested walk changes. -/
def ScanStep (z : CState) (step : ControlFlow CState CanonAnswer) : Prop :=
  TableSteps (scanWorld z) (scanTarget step) ∧
    ((scanTarget step).renamer = (scanWorld z).renamer ∨
      ∃ h root r V hv, (scanWorld z).class_root h root = ok (r,V,hv) ∧
        MemoStep V.renamer.memo (scanTarget step).renamer.memo)

theorem scanWorldAt (W h cur swaps start more) :
    scanWorld (ctup W h cur swaps start more) = W := rfl

theorem scanFalse {id W h cur swaps start step}
    (call : visitBody id (ctup W h cur swaps start false) = ok step) :
    ScanStep (ctup W h cur swaps start false) step := by
  simp only [visitBody,ctup,eval.query.world.World.canonicalize_loop.body,
    Bool.false_eq_true,↓reduceIte] at call
  obtain ⟨⟨c,X⟩,lookup,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨cl,re,rn⟩ := idUnchanged lookup
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨_,back⟩,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨_,save⟩,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨o,_,call⟩ := (bind_eq_ok ..).mp call
  split at call
  · obtain ⟨⟨_,set⟩,_,call⟩ := (bind_eq_ok ..).mp call
    rw [← Result.ok_injective call]
    exact ⟨⟨by change MemoStep W.classes X.classes; rw [cl]; exact .refl,
      by change MemoStep W.reached X.reached; rw [re]; exact .refl⟩,.inl rn⟩
  rw [← Result.ok_injective call]
  exact ⟨⟨by change MemoStep W.classes X.classes; rw [cl]; exact .refl,
    by change MemoStep W.reached X.reached; rw [re]; exact .refl⟩,.inl rn⟩

open Lemma.Ir Lemma.Ir.Room

variable {P : Program} {A : Annotations} {N : Nat}

theorem scanStep (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap) {id z step}
    (call : visitBody id z = ok step) (run : CanonFrame P A N z step) :
    ScanStep z step := by
  cases run.2 with
  | finish => exact scanFalse call
  | skip =>
    simp only [ScanStep,scanTarget,scanWorldAt]
    exact ⟨⟨.refl,.refl⟩,.inl trivial⟩
  | suspend select trace =>
    simp only [ScanStep,scanTarget,scanWorldAt]
    exact ⟨classSteps word (classStorage word trace) select,.inr ⟨_,_,_,_,_,select,.refl⟩⟩
  | select selected trace =>
    simp only [ScanStep,scanTarget,scanWorldAt]
    exact ⟨classSteps word (classStorage word trace) selected,.inr ⟨_,_,_,_,_,selected,.refl⟩⟩
  | rename select trace rename =>
    simp only [ScanStep,scanTarget,scanWorldAt]
    have tables := classSteps word (classStorage word trace) select
    exact ⟨tables,
      .inr ⟨_,_,_,_,_,select,renameStep (renameSpace word plan rename)⟩⟩

theorem scanHistory (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap) {id z t}
    (path : History (visitBody id) (CanonFrame P A N) z t) :
    TableSteps (scanWorld z) t.2.1 ∧ History (visitBody id) ScanStep z t := by
  induction path with
  | stop eq tag =>
    have step := scanStep word plan eq tag
    exact ⟨step.1,.stop eq step⟩
  | more eq tag tail ih =>
    have step := scanStep word plan eq tag
    exact ⟨⟨step.1.1.trans ih.1.1,step.1.2.trans ih.1.2⟩,.more eq step ih.2⟩

def PaidCanon (W : eval.query.world.World) (h : eval.heap.Heap) (id : Usize) (q : CanonAnswer) : Prop :=
  CanonSpace W h id q ∧ TableSteps W q.2.1 ∧
    ∃ cur, W.table.place id = ok cur ∧ History (visitBody id) ScanStep
      (ctup W h cur (alloc.vec.Vec.new _) 0#usize true) q

theorem paidCanon (word : Usize.max = 2^64-1) (plan : P.queryRoom A N ≤ roomCap) {W h id q}
    (run : CanonRun P A N W h id q) : PaidCanon W h id q := by
  refine ⟨canonicalSpace word plan run,?_⟩
  obtain ⟨cur,read,path⟩ := run
  have charged := scanHistory word plan path
  rw [scanWorldAt] at charged
  exact ⟨charged.1,cur,read,charged.2⟩

end Lemma.Machine.GlobalBytes
