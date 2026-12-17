module
public import Proofs.Machine.BytesProbe
public import Proofs.Machine.BytesShape
public import Proofs.Machine.BytesRatio
public import Proofs.Machine.BytesRawAmount

/-! The two endpoints are separate calls. In particular, keep the left
result even when the caller can only return the right endpoint's Need. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.given Lemma.Ir

namespace Lemma.Machine.GlobalBytes

def ReadCap (cost : Nat) (s : eval.outcome.Stepped) : Prop :=
  ∀ v o, s = .Done v o → v.val.length ≤ cost ∧ GraphRoom v.val.length placeBytes

theorem readCap {ctx h c es Φ I l Tm T x s hv}
    (cap : (x : ReqVal).cost + 64 ≤ 2^32) (sound : RsfSoundC ctx h c es Φ I l Tm T x s hv) :
    ReadCap x.cost s := by
  rintro v o rfl
  obtain ⟨-,-,-,-,⟨rs,out,done⟩,all⟩ := sound
  have le := done.1.length_eq.trans_le (Lemma.Bytes.readsSup_reads_le (all rs out done))
  exact ⟨le,requestRoom (by omega) (by decide)⟩

def LeafRaw (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo) (sup : Sup)
    (e : ir.syntax.Elem) (id : Usize) (cost : Nat) (s : eval.outcome.Stepped) (hv : eval.heap.Heap) :=
  reads_leaf ctx h m sup e id = ok (s,hv) ∧ ReadCap cost s ∧
  ∃ rv b, ctx.request.values.val[id.val]? = some rv ∧ ShapeLeaf ctx h sup e rv b ∧
    if b then
      match rv with
      | .Bool bit => ∃ v, DraftCall h (.Bool bit) v hv ∧ s = .Done (alloc.vec.Vec.new _) (.Val v)
      | .Text t => ∃ v, t.val.length < 2^32 ∧ DraftCall h (.Text t.deref) v hv ∧
          s = .Done (alloc.vec.Vec.new _) (.Val v)
      | .Num q => ∃ v, math.rationals.Rational.Insts.CoreCloneClone.clone q = ok q ∧ ClonePath q ∧
          NumberCall h q v hv ∧ s = .Done (alloc.vec.Vec.new _) (.Val v)
      | .Ratio n u => RatioPath ctx h sup n u (s,hv)
      | .Amount n fs => reads_amount ctx h m sup n fs.deref = ok (s,hv) ∧
          fs.val.length ≤ cost ∧
          AmountRaw ctx h m sup n fs.deref (s,hv)
      | _ => False
    else WrongPath ctx h sup (s,hv)

theorem supplyLeafShape : GvShapeLeaf :=
  gvShapeLeaf_proof gvSite_proof gvSizeRow_proof gvUnitRank_proof gvMemberRank_proof gvFactorsDim_proof

theorem supplyElemShape : GvShapeElem :=
  gvShapeElem_proof gvSite_proof gvSizeRow_proof gvUnitRank_proof gvMemberRank_proof gvFactorsDim_proof

theorem supplyAmount (H : AmHyps) : Helper.readsAmountNamed :=
  helper_readsAmountNamed_proof H.classify H.pathRead H.classifyGrow H.pathReadGrow
    H.sizePlaces H.sizeSmall H.supplied H.factorsDim H.raise

variable {ctx : eval.context.Ctx} {h hv : eval.heap.Heap} {c : Ctx} {L : Limits}
  {m : eval.outcome.Memo} {es : List Entry} {sup : Sup} {e : ir.syntax.Elem}
  {id : Usize} {Φ : Frame} {l : Nat} {T : Ty} {E : Elem} {x : ReqVal} {s : eval.outcome.Stepped}

theorem leafRaw (H : AmHyps) (env : StepEnvCore ctx h c L m es) (pd : PendingOk c (Memo.ofEntries es))
    (sz : SizeNodes ctx c) (mem : ∃ D md, c.prog.definitions[Φ.instance.definition]? = some D ∧
      D.member l = some md) (rep : SupRep ctx.program.exprs.nodes.val h sup Φ Φ.instance l T)
    (el : ElemRep e E) (nr : ∀ r, E ≠ .range r) (val : ReqValRep ctx.request.values.val h id.val x)
    (cap : x.cost + 64 ≤ 2^32) (named : x.Named) (room : h.cells.val.length + x.cost + 8 < Usize.max)
    (small : CellsSmall h) (space : TypeSpace sup.ty) (cells : h.cells.val.length + x.cost ≤ visitCells)
    (call : reads_leaf ctx h m sup e id = ok (s,hv)) :
    LeafRaw ctx h m sup e id x.cost s hv ∧ RsfSoundC ctx h c es Φ Φ.instance l T (.elem E) x s hv := by
  have leaf := helper_readsLeaf_proof H.raise supplyLeafShape (supplyAmount H)
    gvPrimOutSBounded_proof gvRatioUnitSize_proof
  have sound : RsfSoundC ctx h c es Φ Φ.instance l T (.elem E) x s hv :=
    (leaf ctx h c L m es sup e id Φ Φ.instance l T E x env pd sz mem rep el nr val cap named room small).1
      s hv call
  have bytes := visitBytes sound.2.1 sound.2.2.1 (by have := sound.2.2.2.1; omega)
  obtain ⟨rv,slot⟩ := gvr_reqval_get val
  obtain ⟨b,test,shape⟩ := supplyLeafShape ctx h c L m es sup e id rv Φ Φ.instance l T E x env
    mem rep el nr slot val cap
  refine ⟨⟨call,readCap cap sound,rv,b,slot,shapeLeaf ⟨c,F1.envParts env⟩ env.2.1.2.2.1
    val cap slot test,?_⟩,sound⟩
  unfold reads_leaf at call
  rw [gv_index_ok slot,bind_ok,test,bind_ok] at call
  split
  case isFalse no =>
    rw [ite_eq_right no] at call
    exact wrongPath env rep small (by omega) (by omega) space call
  rename_i yes
  rw [ite_eq_left yes] at call
  have trueShape := shape.mp yes
  cases val with
  | @bool i bit get =>
    rw [slot] at get
    obtain rfl := Option.some.inj get
    obtain ⟨⟨v,h1⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨v,draftCall put (storePrefix (heapExtends_refl _) bytes),rfl⟩
  | @text i t ps get hp =>
    rw [slot] at get
    obtain rfl := Option.some.inj get
    have len : t.val.length < 2^32 := by
      cases named with
      | text _ hc => rw [← hp,List.length_map] at hc; exact hc
    obtain ⟨⟨v,h1⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨v,len,draftCall put (storePrefix (heapExtends_refl _) bytes),rfl⟩
  | @num i r q get valid rat =>
    rw [slot] at get
    obtain rfl := Option.some.inj get
    have fit : Fits q := by cases trueShape; assumption
    simp only [rational_clone_eq,bind_ok] at call
    obtain ⟨⟨v,h1⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    have good := Rational.valid_iff.mpr ⟨valid,by rw [rat]; exact fit⟩
    exact ⟨v,rational_clone_eq _,clonePath (rationalRoom good),numberCall good bytes put,rfl⟩
  | @ratio i r u q get valid rat =>
    rw [slot] at get
    obtain rfl := Option.some.inj get
    have fit : Fits q := by cases trueShape; assumption
    exact ratioPath env rep small (by simp [ReqVal.cost] at room; omega) (by simp [ReqVal.cost] at cells; omega)
      (Rational.valid_iff.mpr ⟨valid,by rw [rat]; exact fit⟩) bytes call
  | @amount i n fs nq fl get valid rat factors =>
    rw [slot] at get
    obtain rfl := Option.some.inj get
    refine ⟨call,?_⟩
    obtain ⟨M,rfl⟩ : ∃ M, E = .measure M := by cases trueShape; exact ⟨_,rfl⟩
    have fit : Fits nq := by cases trueShape; assumption
    have meas : M.Named := by
      cases e with
      | Measure => exact gvr_measRep_named el
      | _ => simp [ElemRep] at el
    let A : AmIn := ⟨ctx,h,c,L,m,es,sup,Φ,Φ.instance,l,T,n,fs.deref,nq,fl,M⟩
    refine ⟨?_,?_⟩
    · have factorsLength := factors.length_eq
      rw [factorsLength, ReqVal.cost]
      exact A.length_le_fsum.trans (Nat.le_add_left _ _)
    exact amountRaw H A ⟨env,pd,sz,rep,Rational.valid_iff.mpr ⟨valid,by rw [rat]; exact fit⟩,
      rat,by simpa [A] using factors,trueShape,meas,cap,room,small⟩ space cells call
  | range get ra rb => cases trueShape; exact absurd rfl (nr _)
  | list get items | rows get count => cases trueShape

/-- The comparison reads the heap after both endpoints, which may have
allocated cells absent from the initial heap of the step. -/
def RangeOrder (h : eval.heap.Heap) (vs : Slice Usize) (hv : eval.heap.Heap) :=
  ∃ a b i cmp, vs.index_usize 0#usize = ok a ∧ vs.index_usize 1#usize = ok b ∧
    eval.lists.range_out h vs = ok (some (.Val i),hv) ∧ eval.orders.ordered_range h a b = ok (i,hv) ∧
    eval.orders.op_cmp h a b = ok cmp ∧ ProbeOrder h a b cmp ∧
    DraftCall h (match cmp with | some .Greater => .Range b a | _ => .Range a b) i hv

theorem rangeOrder {nodes h vs o hv} (wf : WfHeap nodes h) (small : CellsSmall h) (bytes : HeapBytes hv)
    (call : eval.lists.range_out h vs = ok (some o,hv)) : RangeOrder h vs hv := by
  have run := call
  dsimp only [eval.lists.range_out] at run
  split at run
  case isFalse => cases Result.ok_injective run
  obtain ⟨a,left,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨b,right,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨⟨i,last⟩,order,run⟩ := (bind_eq_ok ..).mp run
  cases Result.ok_injective run
  obtain ⟨cmp,test,put⟩ := (bind_eq_ok ..).mp order
  refine ⟨a,b,i,cmp,left,right,call,order,test,probeOrder wf (matchReads wf small) test,?_⟩
  have store := storePrefix (heapExtends_refl _) bytes
  obtain _ | (_ | _ | _) := cmp <;> exact draftCall put store

def RangeRaw (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (sup : Sup) (r : ir.syntax.RangeOf) (id : Usize) (cost : Nat) (y : SupplyResult) : Prop :=
  (∃ rv b, ctx.request.values.val[id.val]? = some rv ∧ ShapeElement ctx h sup (.Range r) rv b) ∧
  (∀ rv, ctx.request.values.val[id.val]? = some rv → shape_elem ctx h sup (.Range r) rv = ok false →
    WrongPath ctx h sup y) ∧
  ∀ rv, ctx.request.values.val[id.val]? = some rv → shape_elem ctx h sup (.Range r) rv = ok true →
    ∃ a b en x z left h1, rv = .Range a b ∧ range_end_elem r = ok en ∧ x+z ≤ cost ∧
      LeafRaw ctx h m sup en a x left h1 ∧
      match left with
      | .Need p _ => y = (.Need p 0#usize,h1)
      | .Done va oa => ∃ right h2, LeafRaw ctx h1 m sup en b z right h2 ∧
        match right with
        | .Need p _ => y = (.Need p 0#usize,h2)
        | .Done vb ob => ∃ w u os, gvrRangeFin h2 va vb oa ob = ok y ∧
            Appended va vb w ∧ (alloc.vec.Vec.new _).push oa = ok u ∧ u.push ob = ok os ∧
            os.val = [oa,ob] ∧ GraphRoom u.val.length outcomeBytes ∧ GraphRoom os.val.length outcomeBytes ∧
            ∃ result h3, eval.outcomes.strict h2 os.deref = ok (result,h3) ∧ StrictSources h2 os.deref result h3 ∧
              ∀ vs, result = .Values vs → ValuePath os.deref vs ∧ RangeOrder h3 vs.deref y.2

def ElementRaw (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (sup : Sup) (e : ir.syntax.Elem) (id : Usize) (cost : Nat) (s : eval.outcome.Stepped)
    (hv : eval.heap.Heap) :=
  reads_elem ctx h m sup e id = ok (s,hv) ∧ ReadCap cost s ∧
  match e with
  | .Range r => RangeRaw ctx h m sup r id cost (s,hv)
  | _ => LeafRaw ctx h m sup e id cost s hv

theorem elementRaw (H : AmHyps) (env : StepEnvCore ctx h c L m es) (pd : PendingOk c (Memo.ofEntries es))
    (sz : SizeNodes ctx c) (mem : ∃ D md, c.prog.definitions[Φ.instance.definition]? = some D ∧
      D.member l = some md) (rep : SupRep ctx.program.exprs.nodes.val h sup Φ Φ.instance l T)
    (el : ElemRep e E) (val : ReqValRep ctx.request.values.val h id.val x) (dim : GvDimElem E)
    (cap : x.cost + 64 ≤ 2^32) (named : x.Named) (room : h.cells.val.length + x.cost + 8 < Usize.max)
    (small : CellsSmall h) (space : TypeSpace sup.ty) (cells : h.cells.val.length + x.cost ≤ visitCells)
    (call : reads_elem ctx h m sup e id = ok (s,hv)) :
    ElementRaw ctx h m sup e id x.cost s hv ∧ RsfSoundC ctx h c es Φ Φ.instance l T (.elem E) x s hv := by
  have elem := helper_readsElem_proof H.raise supplyLeafShape supplyElemShape (supplyAmount H)
    gvPrimOutSBounded_proof gvRatioUnitSize_proof
  have sound : RsfSoundC ctx h c es Φ Φ.instance l T (.elem E) x s hv :=
    (elem ctx h c L m es sup e id Φ Φ.instance l T E x env pd sz mem rep el val dim cap named room small).1
      s hv call
  refine ⟨⟨call,readCap cap sound,?_⟩,sound⟩
  by_cases range : ∃ rr, E = .range rr
  case neg =>
    have nr : ∀ r, E ≠ .range r := fun r eq => range ⟨r,eq⟩
    have ne : ∀ r, e ≠ .Range r := by
      rintro r rfl
      cases E <;> simp [ElemRep] at el
      exact range ⟨_,rfl⟩
    rw [gvr_elem_leaf ne] at call
    have leaf := (leafRaw H env pd sz mem rep el nr val cap named room small space cells call).1
    cases e <;> first | exact leaf | exact (ne _ rfl).elim
  obtain ⟨rr,rfl⟩ := range
  cases e with
  | Range r =>
    refine ⟨?_,?_,?_⟩
    · dsimp only [reads_elem] at call
      obtain ⟨rv,idx,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨b,check,-⟩ := (bind_eq_ok ..).mp call
      have get := QueryCanon.vec_index_eq_ok idx
      exact ⟨rv,b,get,shapeElement ⟨c,F1.envParts env⟩ env.2.1.2.2.1
        (elementSpace el) val cap get check⟩
    · intro rv slot test
      simp only [reads_elem,gv_index_ok slot,bind_ok,test,Bool.false_eq_true,↓reduceIte] at call
      exact wrongPath env rep small (by omega) (by omega) space call
    intro rv slot test
    obtain ⟨b,eq,shape⟩ := supplyElemShape ctx h c L m es sup (.Range r) id rv Φ Φ.instance
      l T (.range rr) x env mem rep el slot val cap
    have trueShape := shape.mp (Result.ok_injective (eq.symm.trans test))
    cases trueShape with
    | @range rr' a b ha hb =>
      cases val with
      | @range i u v a' b' get ra rb =>
        rw [slot] at get
        obtain rfl := Option.some.inj get
        obtain ⟨en,endEq,rel,nr⟩ := gvr_range_end (show RangeOfRep r rr from el)
        have na : a.Named := by cases named; assumption
        have nb : b.Named := by cases named; assumption
        simp only [ReqVal.cost] at cap room cells
        simp only [reads_elem,gv_index_ok slot,bind_ok,test,↓reduceIte,endEq] at call
        obtain ⟨⟨left,h1⟩,lc,call⟩ := gvr_bind_ok_inv call
        obtain ⟨lw,ext,wf,small1,len,-⟩ := leafRaw H env pd sz mem rep rel nr ra
          (by omega) na (by omega) small space (by omega) lc
        refine ⟨u,v,en,a.cost,b.cost,left,h1,rfl,endEq,by simp [ReqVal.cost],lw,?_⟩
        cases left with
        | Need => simp only [uncurry,eval.given.split,bind_ok] at call; exact (Result.ok_injective call).symm
        | Done va oa =>
          simp only [Std.uncurry_apply_pair,eval.given.split,bind_ok] at call
          obtain ⟨⟨right,h2⟩,rc,call⟩ := gvr_bind_ok_inv call
          obtain ⟨rwk,-,wf2,small2,len2,-⟩ := leafRaw H (gvr_stepEnv_ext env ext wf) pd sz mem (gvr_supRep_ext ext rep)
            rel nr (gv_reqValRep_ext ext rb) (by omega) nb (by omega) small1 space (by omega) rc
          refine ⟨right,h2,rwk,?_⟩
          cases right with
          | Need => simp only [uncurry,bind_ok] at call; exact (Result.ok_injective call).symm
          | Done vb ob =>
            simp only [uncurry,bind_ok] at call
            change gvrRangeFin h2 va vb oa ob = ok (s,hv) at call
            have fin := call
            unfold gvrRangeFin at call
            obtain ⟨w,append,call⟩ := (bind_eq_ok ..).mp call
            obtain ⟨one,push,call⟩ := (bind_eq_ok ..).mp call
            obtain ⟨os,two,call⟩ := (bind_eq_ok ..).mp call
            obtain ⟨⟨result,h3⟩,test,finish⟩ := (bind_eq_ok ..).mp call
            have la := (lw.2.1 va oa rfl).1
            have lb := (rwk.2.1 vb ob rfl).1
            rw [gvr_elem_loop_eq] at append
            have first := Replay.vec_push_ok_val push
            have both := Replay.vec_push_ok_val two
            refine ⟨w,one,os,fin,appended (by omega) append,push,two,by simp [both,first],
              rawRoom (by simp [first]) (by decide),rawRoom (by simp [both,first]) (by decide),
              result,h3,test,strictSources test
                (fun _ _ => ⟨_,h2,heapExtends_refl _,wf2,le_trans (by omega : h2.cells.val.length ≤ visitCells) (by decide),
                  .inr ⟨wf2,small2,by omega,by omega⟩⟩),
              ?_⟩
            rintro vs rfl
            refine ⟨valuePath (by simp [both,first]) test,?_⟩
            cases s1_strict_values_heap test
            obtain ⟨⟨opt,h4⟩,run,finish⟩ := (bind_eq_ok ..).mp finish
            cases opt with
            | none => simp [uncurry] at finish
            | some o =>
              cases Result.ok_injective finish
              have bytes := visitBytes sound.2.1 sound.2.2.1 (by have := sound.2.2.2.1; simp only [ReqVal.cost] at this; omega)
              exact rangeOrder wf2 small2 bytes run
  | _ => simp [ElemRep] at el

end Lemma.Machine.GlobalBytes
