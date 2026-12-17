module
public import Proofs.Machine.BytesRawItems
public import Proofs.Query.GivenTypeSpace
public import Proofs.Query.SearchLaunch

/-! Concrete step_given under the environment of the current search
visit. The abstract rule for widening a record is a separate producer. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.given Lemma.Ir

namespace Lemma.Machine.GlobalBytes

def TopRaw (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (sup : Sup) (id : Usize) (y : SupplyResult) : Prop :=
  reads_top ctx h m sup id 0#usize = ok y ∧
  ∃ x rv b, ReqValRep ctx.request.values.val h id.val x ∧ x.cost + 64 ≤ 2^32 ∧
    ctx.request.values.val[id.val]? = some rv ∧ shape_top ctx h sup rv = ok b ∧
    TypeSpace sup.ty ∧ ShapeTop ctx h sup rv b ∧
    if b then
      match sup.ty,rv with
      | .Elem e,_ => ElementRaw ctx h m sup e id x.cost y.1 y.2
      | .List e,.List items => ListRaw ctx h m sup e items y
      | .List (.Inst ds),.Rows n => ∃ d, ds.val[0]? = some d ∧ RowsRaw h sup d n y
      | .List (.Row d),.Rows n => RowsRaw h sup d n y
      | _,_ => False
    else WrongPath ctx h sup y

theorem topRaw (H : AmHyps) {ctx h c L m es sup id Φ l T x} {y : SupplyResult}
    (env : StepEnvCore ctx h c L m es) (space : TypeSpace (sup : Sup).ty)
    (pd : PendingOk c (Memo.ofEntries es))
    (mem : ∃ D md, c.prog.definitions[(Φ : Frame).instance.definition]? = some D ∧ D.member l = some md)
    (rep : SupRep ctx.program.exprs.nodes.val h sup Φ Φ.instance l T)
    (val : ReqValRep ctx.request.values.val h (id : Usize).val x) (dim : GvDimTy T)
    (cap : x.cost + 64 ≤ 2^32) (named : x.Named) (room : h.cells.val.length + 2*x.cost + 8 < Usize.max)
    (small : CellsSmall h) (cells : h.cells.val.length + 2*x.cost ≤ visitCells)
    (spare : y.2.cells.val.length < Usize.max) (post : DoneStorage y.1 y.2)
    (call : reads_top ctx h m sup id 0#usize = ok y) :
    TopRaw ctx h m sup id y := by
  obtain ⟨s,hv⟩ := y
  have shape := gvShapeTop_proof gvSite_proof gvSizeRow_proof gvUnitRank_proof gvMemberRank_proof
    gvFactorsDim_proof
  have sz := sizeNodes_of_program env.1.1
  obtain ⟨rv,slot⟩ := gvr_reqval_get val
  obtain ⟨b,test,iff⟩ := shape ctx h c L m es sup id rv Φ Φ.instance l T x env mem rep slot val cap
  refine ⟨call,x,rv,b,val,cap,slot,test,space,
    shapeTop ⟨c,F1.envParts env⟩ env.2.1.2.2.1 space val cap slot test,?_⟩
  unfold reads_top at call
  rw [gv_index_ok slot,bind_ok,test,bind_ok] at call
  split
  case isFalse no =>
    rw [ite_eq_right no] at call
    exact wrongPath env rep small (by omega) (by omega) space call
  rename_i yes
  rw [ite_eq_left yes] at call
  have good := iff.mp yes
  obtain ⟨f,i,d,lb,ty⟩ := sup
  have rel : TyRep ty T := rep.2.2.2.2.2
  cases ty with
  | Elem e =>
    cases T with
    | elem E =>
      simp only [copy_elem_ok,bind_ok] at call
      exact (elementRaw H env pd sz mem rep rel val dim cap named (by omega) small space (by omega) call).1
    | _ => exact rel.elim
  | List e =>
    cases T with
    | list E =>
      have el : ElemRep e E := rel
      cases good with
      | list =>
        cases val with
        | list get hit =>
          rw [slot] at get
          obtain rfl := Option.some.inj get
          simp only [copy_elem_ok,bind_ok] at call
          exact listRaw H env pd sz mem rep el dim hit cap named room small space cells spare post call
      | rowsInst =>
        cases val with
        | @rows idx n count get hn =>
          rw [slot] at get
          obtain rfl := Option.some.inj get
          simp only [ReqVal.cost] at cap
          have eq := hn.1
          cases e with
          | Inst ds =>
            dsimp only at call
            obtain ⟨u,first,run⟩ := (bind_eq_ok ..).mp call
            have pos := QueryCanon.vec_index_eq_ok first
            exact ⟨u,by simpa using pos,rowsRaw (by omega) env.2.1.2.2.1 spare post run⟩
          | _ => exact el.elim
      | rowsRow =>
        cases val with
        | @rows idx n count get hn =>
          rw [slot] at get
          obtain rfl := Option.some.inj get
          simp only [ReqVal.cost] at cap
          have eq := hn.1
          cases e with
          | Row => exact rowsRaw (by omega) env.2.1.2.2.1 spare post call
          | _ => exact el.elim
    | _ => exact rel.elim
  | Keyed =>
    cases T with
    | keyed => cases good
    | _ => exact rel.elim

def GivenRaw (ctx : eval.context.Ctx) (h : eval.heap.Heap) (m : eval.outcome.Memo)
    (p : eval.outcome.Place) (u : Usize) (fb : Option Usize) (y : SupplyResult) : Prop :=
  step_given ctx h m p u fb 0#usize = ok y ∧
  ∃ inst arg, eval.cells.frame_instance h p.frame = ok inst ∧
    eval.cells.instance_argument h inst u = ok arg ∧
    match arg with
    | some t => ∃ forced, eval.reads.force h m t = ok forced ∧
        ∀ v o, forced = .Got v o → v.val.length ≤ 1 ∧ GraphRoom v.val.length placeBytes
    | none => ∃ base key h1 opt, eval.cells.instance_path h inst = ok base ∧
        eval.cells.path_push h base (.Label u) = ok (key,h1) ∧ DraftCall h (.PathPush base (.Label u)) key h1 ∧
        ctx.request.lookup key = ok opt ∧
        match opt with
        | none => (fb = none → ∃ o, y.1 = .Done (alloc.vec.Vec.new _) o ∧
              RaisePath ctx h1 p.frame .Present o y.2) ∧
            ∀ e, fb = some e → eval.reads.pass m {p with expr := e} = ok y.1 ∧
            y.2 = h1 ∧ ReadCap 1 y.1
        | some id => ∃ d md, eval.cells.instance_definition h1 inst = ok d ∧
            ctx.member d u = ok (some md) ∧ TypeSpace md.ty ∧ TypeCopy md.ty ∧
            TopRaw ctx h1 m ⟨p.frame,inst,d,u,md.ty⟩ id y

theorem givenRaw {ctx h m p u fb} {y : SupplyResult} (ready : QueryAStep.GivenReady ctx p h m u)
    (cells : 96 * h.cells.val.length ≤ 2^61)
    (spare : y.2.cells.val.length < Usize.max) (post : DoneStorage y.1 y.2)
    (call : step_given ctx h m p u fb 0#usize = ok y) : GivenRaw ctx h m p u fb y := by
  obtain ⟨c,L,es,Φ,l,env,pd,frame,label⟩ := ready
  have small := env.cellsSmall
  have core := env.core
  obtain ⟨⟨prog,-,req⟩,⟨wp,-,wf,-,tables⟩,repr,-,setup,-,-,room,-⟩ := env
  have := room.slack
  obtain ⟨inst,read,ir⟩ := gv_spec_ok (gv_frame_instance frame)
  obtain ⟨arg,get,-⟩ := gv_spec_ok (gv_instance_argument ir u)
  refine ⟨call,inst,arg,read,get,?_⟩
  unfold step_given at call
  rw [read,bind_ok,get,bind_ok] at call
  cases arg with
  | some t =>
    obtain ⟨forced,force,-⟩ := (bind_eq_ok ..).mp call
    refine ⟨forced,force,?_⟩
    rintro v o rfl
    have le := forcedLength force
    exact ⟨le,rawRoom (by omega) (by decide)⟩
  | none =>
    obtain ⟨base,baseEq,br⟩ := gv_spec_ok (gv_instance_path ir)
    obtain ⟨key,h1,push,ext,len,small1,wf1,kr,-⟩ := gv_path_push_small (gvInternAt_of wp.1) wf
      (by omega) br (show SegRep (.Label u) (.label l) from label) small
    obtain ⟨opt,lookup,found⟩ := gv_spec_ok (given_request_lookup wf1 (gv_requestRep_ext ext req) kr)
    have bytes := visitBytes wf1 small1 (by unfold visitCells; omega)
    refine ⟨base,key,h1,opt,baseEq,push,draftCall (d := .PathPush base (.Label u)) push
      (storePrefix (heapExtends_refl _) bytes),lookup,?_⟩
    simp only [baseEq,push,bind_ok,uncurry,lookup] at call
    cases opt with
    | none =>
      constructor
      · rintro rfl
        obtain ⟨⟨o,hv⟩,make,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        obtain ⟨progRep,good,-,delta,tbl⟩ := gvr_env_parts core
        obtain ⟨out,last,eq,-,le,sm,post,-⟩ := Lists.gvRaise_proof ctx h1 c p.frame Φ .Present .present
          ⟨progRep,good,wf1,delta,tbl⟩ (Lists.frameMono ext frame) trivial
          (by simp [ReqSmall,reqValueLens]) (by omega) small1
        cases Result.ok_injective (eq.symm.trans make)
        exact ⟨o,rfl,raisePath wf1 (by omega) (visitBytes post sm (by dsimp only; unfold visitCells; omega))
          (Replay.wf_room post) (by intro t eq; cases eq) make⟩
      rintro e rfl
      obtain ⟨s,pass,call⟩ := (bind_eq_ok ..).mp call
      cases Result.ok_injective call
      refine ⟨pass,rfl,?_⟩
      rintro v o rfl
      unfold eval.reads.pass eval.reads.pass_with_reads at pass
      simp only [ite_true] at pass
      obtain ⟨opt,-,pass⟩ := (bind_eq_ok ..).mp pass
      cases opt with
      | none => simp at pass
      | some =>
        obtain ⟨w,one,pass⟩ := (bind_eq_ok ..).mp pass
        cases Result.ok_injective pass
        have eq := spec_at (s1_one_place _) one
        exact ⟨by simp [eq],rawRoom (by simp [eq]) (by decide)⟩
    | some id =>
      rcases found with ⟨bad,-⟩ | ⟨id',x,eq,val,atKey⟩
      · cases bad
      cases Option.some.inj eq
      have cap := repr.2.2.2.2.1 _ _ atKey
      have cost := repr.2.2.2.2.2.2.2.2 _ _ atKey
      have named := (repr.2.2.2.1 _ _ atKey).2.2
      have ir1 := gv_instanceRep_ext ext ir
      obtain ⟨d,defn,dr⟩ := gv_spec_ok (gv_instance_definition ir1)
      obtain ⟨opt,member,rel⟩ := gv_spec_ok (given_member prog tables d u)
      simp only [defn,member,bind_ok] at call
      cases opt with
      | none => simp at call
      | some md =>
        rw [dr.1,label.1] at rel
        split at rel
        · cases rel
        rename_i D hd
        split at rel
        · cases rel
        rename_i decl hm
        obtain ⟨md',eq,rep⟩ := rel
        cases Option.some.inj eq
        have ty := memberTypeSpace (F1.envParts core).2.1 hd hm rep.2.1
        refine ⟨d,md,defn,member,ty,typeCopy ty,?_⟩
        simp only [ty.1,bind_ok] at call
        have sup : SupRep ctx.program.exprs.nodes.val h1 ⟨p.frame,inst,d,u,md.ty⟩ Φ Φ.instance l decl.ty :=
          ⟨Lists.frameMono ext frame,ir1,rfl,dr,label,rep.2.1⟩
        have dim := gv_dimTy_of_wf ((setup.planned.haccepted.htyped.2.2 _ D hd).2.1 decl
          (List.mem_of_find?_eq_some hm)).1
        have H : AmHyps := ⟨helper_classify_proof gvSite_proof gvSealed_proof,
          helper_pathRead_proof gvPathSegments_proof gvApplication_proof,
          gvClassifyGrow_proof gvSite_proof gvSealed_proof,
          gvPathReadGrow_proof gvPathSegments_proof gvApplication_proof,
          gvSizePlaces_proof,gvSuppliedOut_proof,gvFactorsDim_proof,Lists.gvRaise_proof,gvSizeSmall_proof⟩
        exact topRaw H (gv_stepEnv_ext core ext wf1) ty pd ⟨D,decl,hd,hm⟩ sup val dim cap named
          (by omega) small1 (by unfold visitCells; omega) spare post call

end Lemma.Machine.GlobalBytes
