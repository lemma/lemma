module
public import Proofs.Machine.BytesKeyList

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger

open Lemma.Link.QueryTable Lemma.Link.QueryDecide Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
namespace Lemma.Machine.GlobalBytes

abbrev keyScan (a : At) (h : eval.heap.Heap) (b : Bool) (g : Gathered) (vs : IdVec) :=
  keyed_loop a.ctx.program.exprs.nodes a.ctx.program.exprs.slots a.ctx.program.definitions
    a.ctx.program.measures a.ctx.program.root a.ctx.annotations a.ctx.tables a.ctx.request h
    a.look.ctx.program a.look.ctx.annotations a.look.ctx.tables a.look.ctx.request a.look.reps b g
    a.look.limit a.place.frame a.place.expr a.rho.frame a.rho.expr vs none 0#usize

def KeyedRun (look : Look) (h : eval.heap.Heap) (p : eval.outcome.Place) (l : Usize)
    (b : Bool) (out : core.result.Result AResult eval.outcome.Place × eval.heap.Heap) :=
  keyed look.ctx h look p l = ok out ∧
  ∃ ans, rep_of look {p with expr := l} = ok ans ∧
    match ans with
    | .Err q => out = (.Err q,h)
    | .Ok val => ∃ g test start vs y need,
      FreshGathered g ∧ eval.query.decide.may_violation val = ok test ∧
      (if test then ∃ r z, violation_rep val = ok r ∧ Joined g r z ∧ z.read {p with expr := l} = ok start
       else start = g) ∧ GatherPoint start ∧
      lists_of val = ok vs ∧ GraphRoom vs.val.length idBytes ∧
      let a : At := ⟨look.ctx,look,p,{p with expr := l}⟩
      keyScan a h b start vs = ok (out.2,y,need) ∧
      ((vs.val = [] ∧ (out.2,y,need) = (h,start,none)) ∨
        ∃ v r, vs.val = [v] ∧ KeyListWork h a v b start r ∧ (out.2,y,need) = (r.2.1,r.2.2,needOf r.1)) ∧
      out.1 = match need with | some q => .Err q | none => .Ok ⟨y.rep,y.reads⟩

theorem keyedRun {w A LL ctx h dt limit rr gs R p Φ x l b lI D out}
    (E : AStepEnv w A LL ctx h dt limit rr gs R)
    (hp : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,x⟩)
    (kind : (x = .unique l ∧ b = false) ∨ (x = .index l ∧ b = true))
    (slot : ctx.program.exprs.nodes.val[p.expr.val]? = some (if b then .Index lI else .Unique lI))
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (prem : KeyedPrem w h gs R Φ l)
    (funds : ∀ v ts, (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) → v.asList? = some ts →
      keyedListGrow w.ctx.prog (repOf (hideR gs R)) ts ≤ D)
    (budget : h.cells.val.length + D ≤ 2^55)
    (fit : VecFits (h.cells.val.length + D) keyedIndexBytes) (storage : GivenStorage rr)
    (call : keyed ctx h ⟨ctx,rr,limit⟩ p lI = ok out) :
    KeyedRun ⟨ctx,rr,limit⟩ h p lI b out := by
  let look : Look := ⟨ctx,rr,limit⟩
  let rho : eval.outcome.Place := {p with expr := lI}
  let a : At := ⟨ctx,look,p,rho⟩
  have word := prem.1
  have cells : h.cells.val.length ≤ 2^55 := by omega
  have copies : KeyCopies look := fun _ len _ step => repsOrdered word cells E.hrr storage len step
  have hrho : PlaceRep ctx.program.exprs.nodes.val h rho ⟨Φ,l⟩ := ⟨hp.1,hl⟩
  obtain ⟨ans,fetch,-,valid⟩ := spec_imp_exists (rep_of_spec (look := look) E.hn E.hw E.hrr hrho)
  refine ⟨call,ans,fetch,?_⟩
  unfold keyed at call
  rw [fetch,bind_ok] at call
  cases ans with
  | Err q =>
    simp only [branch_err',bind_ok,from_residual_err'] at call
    exact (Result.ok_injective call).symm
  | Ok val =>
    obtain ⟨mem,rep⟩ := valid val rfl
    have exactRep := E.hA _ mem
    simp only [branch_ok',bind_ok,s1_node_index ctx p _ slot] at call
    obtain ⟨idx,choose,call⟩ := (bind_eq_ok ..).mp call
    have sel : idx = b := by cases b <;> exact (Result.ok_injective choose).symm
    subst idx
    obtain ⟨g,new,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨test,check,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨start,add,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨vs,copy,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨hv,y,need⟩,scan,call⟩ := (bind_eq_ok ..).mp call
    have first : (if test then ∃ r z, violation_rep val = ok r ∧ Joined g r z ∧ z.read rho = ok start
        else start = g) ∧ GatherPoint start := by
      have zero : GatherBound ctx.program.exprs.nodes.val h g 0 := GatherBound.fresh new
      cases test with
      | false =>
        cases Result.ok_injective add
        exact ⟨rfl,zero.point word cells (by decide)⟩
      | true =>
        simp only [↓reduceIte] at add
        obtain ⟨r,make,add⟩ := (bind_eq_ok ..).mp add
        obtain ⟨z,join,read⟩ := (bind_eq_ok ..).mp add
        obtain ⟨work,next⟩ := joined word E.hw cells zero (by decide) (violationPaid word cells make) join
        exact ⟨⟨r,z,make,work,read⟩,(next.read read).point word cells (by decide)⟩
    have result : out.2 = hv ∧ out.1 = match need with | some q => .Err q | none => .Ok ⟨y.rep,y.reads⟩ := by
      cases need <;> simp only [Std.uncurry_apply_pair,Gathered.into_result,bind_ok] at call <;>
        cases Result.ok_injective call <;> exact ⟨rfl,rfl⟩
    obtain ⟨rfl,last⟩ := result
    obtain ⟨u,eq,values⟩ := spec_imp_exists (lists_of_spec rep)
    cases Result.ok_injective (eq.symm.trans copy)
    have casesList : repLists (R ⟨Φ,l⟩).rep = [] ∨
        ∃ v ts, repLists (R ⟨Φ,l⟩).rep = [v] ∧ v.asList? = some ts ∧
          (∀ o, MayOut w ⟨Φ,l⟩ o ↔ o = .val v) ∧ test = false := by
      by_cases top : MayBePresent w ⟨Φ,l⟩
      · exact .inl (repLists_top exactRep top)
      rcases pinned_lists exactRep top (fun _ _ => qWorld_pinned E.hW (E.hg _ mem) top)
          (repLists_nodup E.hw rep) with nil | ⟨v,ts,one,hv,pin,no⟩
      · exact .inl nil
      refine .inr ⟨v,ts,one,hv,pin,?_⟩
      obtain ⟨flag,eq,rfl⟩ := spec_imp_exists (may_violation_spec rep)
      cases Result.ok_injective (eq.symm.trans check)
      exact Bool.eq_false_iff.mpr fun bad =>
        let ⟨o,ho⟩ := (mayViolation_iff exactRep top).mp bad
        no o ho
    have len : vs.val.length ≤ 1 := by
      rw [values.length_eq]
      rcases casesList with nil | ⟨v,ts,one,-⟩
      · simp [nil]
      simp [one]
    refine ⟨g,test,start,vs,y,need,freshGathered word new,check,first.1,first.2,copy,
      wideRoomOf (by omega) (by decide),scan,?_,by cases need <;> exact last⟩
    rcases casesList with nil | ⟨v,ts,one,list,pin,no⟩
    · rw [nil] at values
      have empty := List.forall₂_nil_right_iff.mp values
      have spec : keyScan a h b start vs ⦃ r => r = (h,start,none) ⦄ :=
        keyed_loop_nil (lists := vs) (hl := empty) ..
      obtain ⟨z,eq,done⟩ := spec_imp_exists spec
      cases Result.ok_injective (eq.symm.trans scan)
      exact .inl ⟨empty,done⟩
    rw [one] at values
    obtain ⟨vI,tl,valRep,empty,singleton⟩ := List.forall₂_cons_right_iff.mp values
    rw [List.forall₂_nil_right_iff.mp empty] at singleton
    have same := first.1
    simp only [no,Bool.false_eq_true,↓reduceIte] at same
    have made : Gathered.new = ok start := by rw [same]; exact new
    obtain ⟨small,keys,ranges,localCells,reads,pool⟩ := prem.2.2 v ts pin list
    have spec := keys_of_list_spec kdRaiseAllR_proof a E.hn (astepEnv_pureEnvR E)
      (readRepsRep_hide E.hrr) E.hW
      (fun q mem => by rw [hideR_of_mem mem]; exact E.hA q mem) E.hg (hide_nodup E.hw E.hrr)
      (fun _ absent => hideR_hid absent) (fun q mem => by rw [hideR_of_mem mem]; exact E.hsz q mem)
      kind pin list valRep hp.1 hrho keys prem.2.1 ranges (.of_wide word localCells reads pool small) small
      (by
        obtain ⟨z,eq,valid⟩ := spec_imp_exists (gathered_new_spec ctx.program.exprs.nodes.val h)
        cases Result.ok_injective (eq.symm.trans made)
        exact valid)
    have paid : keys_of_list h a vI b start ⦃ KeyListWork h a vI b start ⦄ := by
      refine WP.spec_mono (with_call spec) ?_
      rintro r ⟨eq,path,grew,-⟩
      exact keyListWork prem pin list copies made ((Nat.add_le_add_left (funds v ts pin list) _).trans budget)
        E.hcs (VecFits.mono fit (grew.2.2.1.trans (Nat.add_le_add_left (funds v ts pin list) _)) le_rfl)
        eq path grew
    have loopSpec : keyScan a h b start vs ⦃ z =>
        ∃ r, KeyListWork h a vI b start r ∧ z = (r.2.1,r.2.2,needOf r.1) ⦄ :=
      keyed_loop_one (lists := vs) (hl := singleton) (hK := paid) ..
    obtain ⟨z,eq,r,work,done⟩ := spec_imp_exists loopSpec
    cases Result.ok_injective (eq.symm.trans scan)
    exact .inr ⟨vI,r,singleton,work,done⟩

end Lemma.Machine.GlobalBytes
