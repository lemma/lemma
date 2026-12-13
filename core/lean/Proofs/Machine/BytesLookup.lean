module
public import Proofs.Machine.BytesLookupKeys

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Proofs Lemma.Link Lemma.Ir
open Lemma.Link.QuerySearch Lemma.Link.QueryWorld Lemma.eval.query.astep Lemma.eval.query.table
open Lemma.eval.query.astep.lists Lemma.Link.QueryLists Lemma.Link.QueryAStep
open Lemma.Ir.AbsStep Lemma.Ir.Room Lemma.Link.RoomLedger
open Lemma.Ir.Demand Lemma.Link.QueryTable Lemma.Link.QueryDecide

namespace Lemma.Machine.GlobalBytes

def LookupRun (look : Look) (h : eval.heap.Heap) (dt : DepthTable) (p : eval.outcome.Place)
    (t : Usize) (ks : IdVec) (r : OperatorAnswer) :=
  lookup look.ctx h dt look p freshMore = ok r ∧
  ∃ es a, alloc.slice.Slice.to_vec core.clone.CloneUsize ks.deref = ok es ∧
    es.val = ks.val ∧ es.val.length ≤ 2^20 ∧ GraphRoom es.val.length idBytes ∧
    rep_copy look {p with expr := t} = ok a ∧
    match a with
    | .Err q => r = (.Err q,h,dt,freshMore)
    | .Ok table => ∃ src empty, GivenCopy look.reps {p with expr := t} src table ∧
      table.is_empty = ok empty ∧
      if empty then ∃ g, FreshGathered g ∧ r = (.Ok ⟨g.rep,g.reads⟩,h,dt,freshMore)
      else ∃ ps ids i ans,
        lookup_loop0 p.frame es (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize = ok (ps,ids) ∧
        Positions p.frame es ps ids i ∧ ps.val.length ≤ es.val.length ∧ ids.val.length = es.val.length ∧
        GraphRoom ps.val.length placeBytes ∧ GraphRoom ids.val.length idBytes ∧
        reps_in_order look ps.deref = ok ans ∧ OrderedResult look ps.deref ans ∧
        match ans with
        | .Err q => r = (.Err q,h,dt,freshMore)
        | .Ok reps => ∃ e k b, lookup_loop1 reps false false 0#usize = ok (e,k) ∧
          table.is_top = ok b ∧
          if b || k then ∃ g, FreshGathered g ∧
            if e then r = (.Ok ⟨g.rep,g.reads⟩,h,dt,freshMore)
            else LookupTop look h dt {p with expr := t} table ps ids reps g r
          else ∃ a, search h dt look p .Pass noFixed freshMore = ok (a,r.2) ∧
            SearchRun look p .Pass h dt (a,r.2) ∧ r.2.2.2 = freshMore ∧
            r.1 = match a with | .Err q => .Err q | .Ok g => .Ok ⟨g.rep,g.reads⟩

theorem lookupRun (word : Usize.max = 2^64-1) {P : Program} {A A' N}
    (plan : P.queryRoom A' N ≤ roomCap) {w LL ctx h dt limit rr gs R p Φ t ks out}
    (E : AStepEnv w A LL ctx h dt limit rr gs R)
    (good : GoodP w A ⟨Φ,.lookup t ks⟩)
    (hp : PlaceRep ctx.program.exprs.nodes.val h p ⟨Φ,.lookup t ks⟩)
    (dem : ∀ q ∈ gs, Demands w ⟨Φ,.lookup t ks⟩ q)
    (room : ∀ rows, MayOut w ⟨Φ,t⟩ (.val (.keyed rows)) → h.cells.val.length + rows.length + 8 ≤ Usize.max)
    (count : gs.length ≤ Pid P A' N) (budget : h.cells.val.length + lookupBill ks ≤ Hcells P A' N)
    (storage : GivenStorage rr)
    (call : lookup ctx h dt ⟨ctx,rr,limit⟩ p freshMore = ok out) :
    ∃ ti ids, ctx.program.exprs.nodes.val[p.expr.val]? = some (.Lookup ti ids) ∧
      LookupRun ⟨ctx,rr,limit⟩ h dt p ti ids out := by
  have cap := (recordCounts plan budget count).1
  have cells : h.cells.val.length ≤ 2^55 := by omega
  have keys := lookup_keys_le E.H good
  have charged := lookup_charged (more := freshMore) E hp good dem cells
    (by change 0 + lookupBill ks ≤ _; omega) word
  have copies : KeyCopies ⟨ctx,rr,limit⟩ :=
    fun _ len _ step => repsOrdered word cells E.hrr storage len step
  obtain ⟨ans,eq,-,miss,-⟩ := spec_imp_exists (lookup_read_spec (lookupEnv ctx h w R gs Φ t ks)
    _ E.hn E.hw E.hcs E.hD E.hrr E.hA E.hsz hp.1 hp.2 E.hlimit
    (fun hnp hin o o' a b => qWorld_pinned E.hW (E.hg _ hin) hnp a b)
    (lookupTab_of E.H good E.hg) (fun _ => room) (by omega) (by omega) charged)
  cases Result.ok_injective (eq.symm.trans call)
  cases hp.2 with
  | lookup slot ht hes =>
  rename_i ti ids
  obtain ⟨es,copy,items⟩ := spec_imp_exists (to_vec_usize_spec ids.deref)
  have rel : List.Forall₂ (fun (x : Usize) e => ExprRep ctx.program.exprs.nodes.val x.val e)
      es.val ks := by
    rw [items]
    simpa [alloc.vec.Vec.deref,Lemma.Link.ids,List.forall₂_map_left_iff] using hes
  have len := rel.length_eq.le.trans keys
  have tau : PlaceRep ctx.program.exprs.nodes.val h {p with expr := ti} ⟨Φ,t⟩ := ⟨hp.1,ht⟩
  obtain ⟨a,get,-,someRep⟩ := spec_imp_exists
    (rep_copy_lists_spec (look := ⟨ctx,rr,limit⟩) E.hn E.hw E.hrr E.hsz tau)
  refine ⟨ti,ids,slot,call,es,a,copy,by simpa using items,len,wideRoomOf (by omega) (by decide),get,?_⟩
  unfold lookup at call
  simp only [s1_node_index ctx p _ slot,copy,get,bind_ok] at call
  cases a with
  | Err q =>
    simp only [branch_err',from_residual_err',bind_ok] at call
    exact (Result.ok_injective call).symm
  | Ok val =>
    obtain ⟨mem,rep⟩ := someRep _ rfl
    have made : ∃ src, GivenCopy rr {p with expr := ti} src val := by
      unfold rep_copy at get
      obtain ⟨o,fetch,get⟩ := (bind_eq_ok ..).mp get
      cases o with
      | none => cases Result.ok_injective get
      | some src =>
        obtain ⟨v,make,get⟩ := (bind_eq_ok ..).mp get
        cases Result.ok_injective get
        exact ⟨src,(givenCopy word cells E.hrr storage fetch make).1⟩
    simp only [branch_ok',bind_ok] at call
    obtain ⟨b,empty,call⟩ := (bind_eq_ok ..).mp call
    refine ⟨made.choose,b,made.choose_spec,empty,?_⟩
    cases b with
    | true =>
      simp only [↓reduceIte] at call
      obtain ⟨g,new,call⟩ := (bind_eq_ok ..).mp call
      simp only [Gathered.into_result,bind_ok] at call
      exact ⟨g,freshGathered word new,(Result.ok_injective call).symm⟩
    | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at call ⊢
    obtain ⟨⟨ps,idx⟩,scan,places,-⟩ := spec_imp_exists (lookup_keys_spec E.hn hp.1 rel)
    obtain ⟨⟨i,path⟩,size,full⟩ := positions len scan
    have distinctLen := size.trans len
    obtain ⟨ans,run,-,complete⟩ := spec_imp_exists
      (reps_in_order_spec (look := ⟨ctx,rr,limit⟩) E.hn E.hw E.hrr E.hsz
        (v := ps.deref) (by rw [QueryAStep.deref_val]; exact places))
    refine ⟨ps,idx,i,ans,scan,path,size,full,wideRoomOf (by omega) (by decide),
      wideRoomOf (by omega) (by decide),run,copies _ (by rw [QueryAStep.deref_val]; omega) _ run,?_⟩
    simp only [scan,Std.uncurry_apply_pair,run,bind_ok] at call
    cases ans with
    | Err q =>
      simp only [branch_err',from_residual_err',bind_ok] at call
      exact (Result.ok_injective call).symm
    | Ok reps =>
    obtain ⟨m,-,hin,hreps,-,last⟩ := complete _ rfl
    obtain ⟨fl,flags,hfl⟩ := spec_imp_exists (lookup_flags_spec hreps false)
    subst fl
    obtain ⟨bt,top,htop⟩ := spec_imp_exists (rep_is_top_spec rep)
    rw [isTop_of htop] at top
    simp only [Bool.false_or] at flags
    refine ⟨_,_,_,flags,top,?_⟩
    simp only [branch_ok',bind_ok,flags,Std.uncurry_apply_pair,top,lookup_loop4_eq',
      lookup_loop5_eq,ite_ite_same] at call
    split at call
    · rename_i yes
      rw [ite_eq_left yes]
      obtain ⟨g,new,call⟩ := (bind_eq_ok ..).mp call
      refine ⟨g,freshGathered word new,?_⟩
      split at call
      · rename_i emp
        rw [ite_eq_left emp]
        simp only [Gathered.into_result,bind_ok] at call
        exact (Result.ok_injective call).symm
      · rename_i ne
        rw [ite_eq_right ne]
        exact lookupTop word E good mem rep hreps distinctLen cells new call
    · rename_i no
      rw [ite_eq_right no]
      obtain ⟨hbtf,hat⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr no)
      have gate : LookGate w gs R Φ t ks := by
        refine ⟨mem,hbtf,m,fun σ hσ => ⟨hin σ hσ,?_⟩,?_⟩
        · simpa using List.any_eq_false.mp hat _ (List.mem_map_of_mem hσ)
        rcases last with hlen | ⟨σ,hσ,hm,he⟩
        · left; simpa using hlen
        have hσm : σ ∈ ((lookupKeys ks).1.map fun e => (⟨Φ,e⟩ : Place)).take m := List.mem_iff_getElem?.mpr ⟨m-1,by
          rw [List.getElem?_take,ite_eq_left (by omega)]; exact hσ⟩
        exact .inr ⟨σ,hσm,fun x hx => (Decide.rep_isEmpty (E.hA _ (hin _ hσm))).mp he ⟨x,hx⟩⟩
      simp only [lift,bind_ok] at call
      obtain ⟨⟨res,hv,dv,more⟩,searchEq,call⟩ := (bind_eq_ok ..).mp call
      have source : RawSite ctx p := by
        intro n node
        rw [(hp.2.parts_rep node).length_eq]
        simp only [Expr.parts,List.length_cons]
        omega
      have paid := passRun word plan E (charged gate) (visitOther (visitDimensions E) source hp.2 (by simp)) (fun M rs o step => by
        rw [(lookup_step_reads step).1]
        unfold Lemma.Bytes.readsCap longest nameLimit
        omega) count budget searchEq
      cases res with
      | Err q =>
        simp only [Std.uncurry_apply_pair,branch_err',from_residual_err',bind_ok] at call
        cases Result.ok_injective call
        exact ⟨_,searchEq,paid,(miss q rfl).1,rfl⟩
      | Ok g =>
        simp only [Std.uncurry_apply_pair,branch_ok',bind_ok,Gathered.into_result] at call
        cases Result.ok_injective call
        exact ⟨_,searchEq,paid,(searchSuccess paid).1,rfl⟩

end Lemma.Machine.GlobalBytes
