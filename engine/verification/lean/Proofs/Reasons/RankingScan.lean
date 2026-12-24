module
public import Proofs.Reasons.RankingRows
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow WP
namespace Lemma.Link

open Lemma.Ir Lemma.Proofs

open Classical

open SC.DiscoveryWriter plan.ranking_reasons

theorem rr_rank_rows (hTy : Decide.typedAs)
    {rp : ir.program.Program} {ra : ir.annotations.Annotations} {P : Program} {A : Annotations}
    (hin : PlanInputs rp ra P A) (hAll : AnnRepAll ra A)
    {members : eval.table.KeyTable} (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    {roots : eval.table.KeyTable} (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {d m u : Usize} {dl ml ul : Nat} (hd : NatRep d dl) (hm : NatRep m ml) (hu : NatRep u ul)
    {D : Definition} (hD : P.definitions[dl]? = some D)
    {ann : plan.AnnRef} (evidence : (∃ tb ∈ D.tables, tb.measure = ml ∧ ∃ rw ∈ tb.rows, rw.name = ul) →
      AnnRefRep ra ann (A.size dl ml ul))
    {paths : Bool} (fit : paths = true → ∀ tb ∈ D.tables, tb.measure = ml →
      ∀ rw ∈ tb.rows, rw.name = ul → Ann.Fits (A.size dl ml ul) rw.size) :
    Spec' (rank_rows SC.directReports () members roots rp ra (d,m,u) (ann,paths)) (fun v =>
      ∃ (found : RankFailures) (any : Bool), ∃ fs, v = (.Ok (found,any),()) ∧ FoundRep found.val fs ∧
        Agg (RankRowBefore P A dl ml ul) fs (fun ns => ∃ t ∈ D.tables, t.measure = ml ∧
            ∃ rw ∈ t.rows, rw.name = ul ∧ RowF P A dl ml ul paths rw ns)
          (fun ns => ∃ t ∈ D.tables, t.measure = ml ∧
            ∃ rw ∈ t.rows, rw.name = ul ∧ RowS P A dl ml ul paths rw ns) ∧
        (any = true ↔ ∃ t ∈ D.tables, t.measure = ml ∧ ∃ rw ∈ t.rows, rw.name = ul)) := by
  obtain ⟨rd,hrd,hdr⟩ := forall₂_getElem?' hin.1.1 hD
  rw [← hd.1] at hrd
  obtain ⟨rows,pairs⟩ := rows_of_definition hin.2.2.2.2.1 hD hdr ml ul
  have scan : RowsRead rp d (m,u) D ml ul := next_row_spec hrd hdr hm.1 hu.1
  let pos := rowIndex D ml ul
  unfold rank_rows rank_rows_loop
  apply loop_spec'
    (measure := fun (q : Unit × RankFailures × Bool × RowCursor) => rows.val.length - pos q.2.2.2)
    (inv := fun ⟨_,found,any,k⟩ => RowCursorAt D ml ul k (pos k) ∧ pos k ≤ rows.val.length ∧
      (any = true ↔ 0 < pos k) ∧ ∃ fs, FoundRep found.val fs ∧ RankRows P A D dl ml ul paths rows (pos k) fs)
  · rintro ⟨⟨⟩,found,any,k⟩ ⟨valid,bound,seen,fs,hfs,agg⟩
    unfold rank_rows_loop.body
    obtain ⟨result,call,post⟩ := scan k _ valid
    by_cases more : pos k < rows.val.length
    · obtain ⟨i,j,t,r,rt,rr,hit,ht,hr,measure,rowName,hrt,hrr,_,rep⟩ := row_get hdr pairs more
      obtain ⟨rfl,j1,inc,after⟩ := post.next pairs hit
      have count : pos (i,j1) = pos k + 1 := after.2.2
      have validNext : RowCursorAt D ml ul (i,j1) (pos (i,j1)) := ⟨after.1,after.2.1,rfl⟩
      have decreases : rows.val.length - pos (i,j1) < rows.val.length - pos k := by omega
      have seenNext : true = true ↔ 0 < pos (i,j1) := by simp [count]
      simp only [call,bind_ok,uncurry]
      cases paths with
      | false =>
        simp only [Bool.false_eq_true,ite_false,inc,bind_ok]
        apply Spec'.of_ok
        refine ⟨⟨validNext,by show pos (i,j1) ≤ rows.val.length; omega,seenNext,fs,hfs,?_⟩,decreases⟩
        rw [count]
        exact RankRows.step agg hD pairs hit ht measure hr rowName (more := []) (fun h => nomatch h) (fun _ => rfl)
      | true =>
        have tb := List.mem_of_getElem? ht
        have row := List.mem_of_getElem? hr
        have size := size_tree_lt hin.2.2.2.2.2.1 hD tb row
        rw [measure,rowName] at size
        obtain ⟨here,run,_,moreFs,hfr,ranked,_,len⟩ := rr_rank_paths hTy hin hAll hMembers hRoots
          hd rep.2 (evidence ⟨t,tb,measure,r,row,rowName⟩)
          (fit rfl t tb measure r row rowName) size
        simp only [ite_true,vecIndexOk _ _ hrd,vecIndexOk _ _ hrt,vecIndexOk _ _ hrr,run,bind_ok,
          uncurry,core.result.Result.Insts.CoreOpsTry.branch,add_found]
        have space : found.val.length + (here.val.length - (0#usize).val) < 2 * nodeLimit := by
          have countFound := congrArg List.length hfs
          simp only [List.length_map] at countFound
          have := RankRows.bound agg
          have limit := nodeLimit_room
          omega
        obtain ⟨next,add,_,correct⟩ := rr_add_found_loop here found 0#usize space
        simp only [add,bind_ok,inc,uncurry]
        apply Spec'.of_ok
        refine ⟨⟨validNext,by show pos (i,j1) ≤ rows.val.length; omega,seenNext,addFound fs moreFs,?_,?_⟩,decreases⟩
        · rw [← hfr]
          simpa using correct fs hfs
        · rw [count]
          exact RankRows.step agg hD pairs hit ht measure hr rowName (fun _ => ranked) (fun h => nomatch h)
    · have endPos : pos k = rows.val.length := by omega
      rw [post.finished pairs endPos] at call
      simp only [call,bind_ok]
      apply Spec'.of_ok
      rw [endPos] at agg seen
      refine ⟨found,any,fs,rfl,hfs,RankRows.finish agg pairs,seen.trans ?_⟩
      constructor
      · intro positive
        obtain ⟨_,_,t,r,_,_,_,tableHit,rowHit,measure,rowName,_⟩ := row_get hdr pairs positive
        exact ⟨t,List.mem_of_getElem? tableHit,measure,r,
          List.mem_of_getElem? rowHit,rowName⟩
      · rintro ⟨t,tb,measure,r,row,rowName⟩
        obtain ⟨i,lt,_⟩ := (rows_exists_iff pairs (fun _ _ => True)).mp ⟨t,tb,measure,r,row,rowName,trivial⟩
        omega
  · have zero : pos (0#usize,0#usize) = 0 := (RowCursorAt.start D ml ul).2.2
    simp only [zero]
    exact ⟨RowCursorAt.start D ml ul,Nat.zero_le _,by simp,[],rfl,RankRows.start⟩

end Lemma.Link
