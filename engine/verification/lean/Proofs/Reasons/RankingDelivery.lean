module
public import Proofs.Reasons.RankingReasons
public import Proofs.Reasons.TypingDelivery
import Proofs.Plan.DecisionsOnly
import Proofs.RankParts

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.SC.Writer

open plan.ranking_reasons DiscoveryWriter

variable {M : Type} {w : Writer M} {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {members roots : eval.table.KeyTable} {out : ReportsVec}
    {P : Program} {A : Annotations} {d m u : Usize} {dl ml ul : Nat} {ann : plan.AnnRef}

theorem Tracks.rankDiscovery (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits)
    (hin : PlanInputs rp ra P A) (ready : w.Covers rp ra P A) (hAll : AnnRepAll ra A)
    (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    {expr : Usize} {e : Expr} {x : Ann} (hd : NatRep d dl)
    (expression : ExprRep rp.exprs.nodes.val expr.val e) (annotation : AnnRefRep ra ann x)
    (fits : Ann.Fits x e) (size : x.size < nodeLimit)
    (ranked : Accepted P A → Ranked P A ⟨dl,[]⟩ [] e x)
    {left : core.result.Result RankFailures eval.storage.Stop × Unit → Emission Unit}
    {right : core.result.Result RankFailures eval.storage.Stop × M → Emission M}
    (stops : ∀ reason s, right (.Err reason,s) = ok (.Err reason,s))
    (tail : ∀ found : RankFailures, (found.val.length ≠ 0 → w.invalid) → found.val.length < nodeLimit →
      ∀ fs, FoundRep found.val fs → RankOut P A dl e x fs → w.Tracks out (left (.Ok found,())) (fun s => right (.Ok found,s))) :
    w.Tracks out (Std.bind (rank_paths directReports () members roots rp ra (d,expr,ann)) left)
      (fun state => Std.bind (rank_paths (plan.reports.ReportBuffer.Blanket w.host)
        state members roots rp ra (d,expr,ann)) right) := by
  obtain ⟨found,call,delivery,fs,hfs,post,_,small⟩ := rr_rank_paths typedAs_final hin hAll
    hMembers hRoots hd expression annotation fits size
  obtain ⟨b,checked,delivery⟩ := delivery
  simp only [rank_paths,uncurry,Std.bind_assoc]
  apply Tracks.check checked
  · intro reason mid
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,stops]
  rcases delivery with ⟨rfl,rfl⟩ | ⟨rfl,failure,walk⟩
  · simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,ite_true]
    exact tail _ (by simp) small fs hfs post
  · have invalid := (ready (fun h => failure (ranked h))).1
    have read := checked.1
    dsimp only at read
    simp only [rank_paths,uncurry,read,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
      Bool.false_eq_true,ite_false] at call ⊢
    apply Tracks.walk .ranking call invalid _ stops (tail found (fun _ => invalid) small fs hfs post)
    intro base
    exact walk (w.discoveryWriter .ranking base) physical width

private theorem rows_unfold (inst : plan.reports.ReportBuffer M)
    (state : M) (paths : Bool) (found : RankFailures) (any : Bool) (i : RowCursor) :
    rank_rows_loop inst state members roots rp ra d m u ann paths found any i.1 i.2 = (do
      let action ← rank_rows_loop.body inst members roots rp ra d m u ann paths state found any i.1 i.2
      match action with
      | .cont t => rank_rows_loop inst t.1 members roots rp ra d m u ann paths t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2
      | .done result => ok result) := by
  unfold rank_rows_loop
  rw [loop.eq_def]
  congr 1
  funext a
  cases a <;> rfl

theorem tracks_rank_rows (physical : FreshHost Usize w.host w.machine w.live w.word)
    (width : w.machine.bits = Usize.numBits)
    (hin : PlanInputs rp ra P A) (ready : w.Covers rp ra P A) (hAll : AnnRepAll ra A)
    (hMembers : KeyTableRep members (onTwo (memberAt rp)))
    (hRoots : KeyTableRep roots (onTwo (memberAnnAt ra)))
    (hd : NatRep d dl) {D : Definition} (hD : P.definitions[dl]? = some D)
    (scan : RowsRead rp d (m,u) D ml ul)
    (annotation : AnnRefRep ra ann (A.size dl ml ul))
    {rows : Slice RowCursor} (pairs : rows.val.map (fun p => (p.1.val,p.2.val)) = rowPairsIn D ml ul)
    {paths : Bool} (fit : paths = true → RkFit A D dl ml ul)
    {left : core.result.Result (RankFailures × Bool) eval.storage.Stop × Unit → Emission Unit}
    {right : core.result.Result (RankFailures × Bool) eval.storage.Stop × M → Emission M}
    (stops : ∀ reason s, right (.Err reason,s) = ok (.Err reason,s))
    (tail : ∀ v, w.Tracks out (left (.Ok v,())) (fun s => right (.Ok v,s)))
    (found : RankFailures) (any : Bool) (i : RowCursor) (k : Nat) (valid : RowCursorAt D ml ul i k)
    (fs : List (List Nat × Bool)) (hfs : FoundRep found.val fs)
    (agg : RankRows P A D dl ml ul paths rows k fs) :
    w.Tracks out (Std.bind (rank_rows_loop directReports () members roots rp ra d m u ann paths
      found any i.1 i.2) left)
      (fun state => Std.bind (rank_rows_loop (plan.reports.ReportBuffer.Blanket w.host)
        state members roots rp ra d m u ann paths found any i.1 i.2) right) := by
  rw [rows_unfold (i := i)]
  conv => arg -1; ext state; rw [rows_unfold (i := i)]
  obtain ⟨result,call,post⟩ := scan i k valid
  cases result with
  | none =>
    simp only [rank_rows_loop.body,call,bind_ok]
    exact tail (found,any)
  | some pair =>
    rcases pair with ⟨t,r⟩
    obtain ⟨hit,j,inc,step⟩ := post
    have matched := hit
    rw [← pairs,List.getElem?_map] at matched
    obtain ⟨⟨t1,r1⟩,atRow,same⟩ := Option.map_eq_some_iff.mp matched
    simp only [Prod.mk.injEq] at same
    obtain ⟨et,er⟩ := And.intro (UScalar.eq_of_val_eq same.1) (UScalar.eq_of_val_eq same.2)
    subst t1 r1
    have progress := (List.getElem?_eq_some_iff.mp hit).1
    obtain ⟨tb,row,tableAt,measure,rowAt,rowName⟩ :=
      (mem_rowPairsIn ..).mp (List.mem_of_getElem? hit)
    obtain ⟨rd,defAt,defRep⟩ := forall₂_getElem?' hin.1.1 hD
    rw [← hd.1] at defAt
    obtain ⟨rt,tAt,tRep⟩ := forall₂_getElem?' defRep.2.2 tableAt
    obtain ⟨rr,rAt,rRep⟩ := forall₂_getElem?' tRep.2 rowAt
    simp only [rank_rows_loop.body,uncurry,call,Std.bind_assoc,inc,bind_ok,
      vecIndexOk _ _ defAt,vecIndexOk _ _ tAt,vecIndexOk _ _ rAt]
    cases paths with
    | false =>
      simp only [Bool.false_eq_true,ite_false,bind_ok]
      exact tracks_rank_rows physical width hin ready hAll hMembers hRoots hd hD scan annotation pairs fit
        stops tail found true (t,j) (k+1) step fs hfs
        (RankRows.step agg hD pairs atRow tableAt measure rowAt rowName (more := []) (fun h => nomatch h) (fun _ => rfl))
    | true =>
      simp only [ite_true,Std.bind_assoc]
      have tableMem := List.mem_of_getElem? tableAt
      have rowMem := List.mem_of_getElem? rowAt
      have size := size_tree_lt hin.2.2.2.2.2.1 hD tableMem rowMem
      rw [measure,rowName] at size
      have ranked : Accepted P A → Ranked P A ⟨dl,[]⟩ [] row.size (A.size dl ml ul) := by
        intro accepted
        rw [← measure,← rowName]
        exact (accepted.hranked dl D hD).1 _
          (Definition.mem_roots.mpr (.inr ⟨tb,tableMem,row,rowMem,rfl⟩))
      apply Tracks.rankDiscovery physical width hin ready hAll hMembers hRoots hd rRep.2 annotation
        (fit rfl tb tableMem measure row rowMem rowName) size ranked
      · intros reason s
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,stops]
      intro extra failed small moreFs represented rankedPaths
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Std.bind_assoc,add_found]
      have cap : found.val.length + (extra.val.length - (0#usize).val) < 2 * nodeLimit := by
        have countFound := congrArg List.length hfs
        simp only [List.length_map] at countFound
        have := RankRows.bound agg
        omega
      obtain ⟨merged,_,safe,correct⟩ := rr_add_found_loop extra found 0#usize cap
      apply safe w width (by simpa using failed)
      · intros reason state
        simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,stops]
      simp only [bind_ok]
      apply tracks_rank_rows physical width hin ready hAll hMembers hRoots hd hD scan annotation pairs fit
        stops tail merged true (t,j) (k+1) step (addFound fs moreFs)
      · rw [← represented]
        simpa using correct fs hfs
      · exact RankRows.step agg hD pairs atRow tableAt measure rowAt rowName (fun _ => rankedPaths) (fun h => nomatch h)
termination_by (rowPairsIn D ml ul).length - k
decreasing_by all_goals omega

end Lemma.Link.SC.Writer
