module
public import Proofs.Query.DecisionWrites
public import Proofs.ExecutionConflict
public import Proofs.Memo.Denial
public import Proofs.Query.RustLists2LookRows

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Merge QueryLists QueryDecide Lemma.eval PlanRoom QueryTable Lemma.eval.query.table Lemma.eval.query.astep.lists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {word entry : Usize} {bound : Nat} {h : heap.Heap} {keys : Slice Usize}
    {places : Slice query.table.Rep} {rows values : heap.Span}

variable {nodes : List ir.program.Node} {aps : List ARep}

theorem comparison_budget {n stride writes} (cost : SortWrites 0 stride writes) :
    ConflictCost n stride writes := by
  refine .sort ?_
  induction cost with
  | empty => exact .empty
  | compare bill => exact .compare bill
  | positions few => exact .positions (by omega)
  | append _ _ a b => exact .append a b

/-- Each row borrows a slice. A comparison may stop before that row
is inserted, and an insertion may stop after the comparison. -/
theorem MergeHost.matching_rows {state : M} {prior : List Event} (b : MergeHost host m live word entry)
    (limbs : FreshHost U32 host m live 4#usize)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hkr : List.Forall₂ (RepRep nodes h) places.val aps)
    {rl : List (Instance × List Value)}
    (hs : SpanIn h.rows.val rows) (hsv : SpanIn h.ids.val values)
    (hR : RowsRep nodes h (spanIds h values) (spanOf h.rows.val rows) rl)
    {s dst : IdSet} {xs : List Nat} (rep : IdSetRep s xs)
    {i : Usize} (count : xs.length + (rows.len.val - i.val) ≤ bound)
    (room : bound + 2 ≤ Usize.max)
    (ordinary : matching_rows_loop directIds SortHost.direct.limbs h keys places rows values s () i =
      ok (.Ok (),dst,())) :
    ∃ writes, ConflictCost bound word.val writes ∧ ∃ next,
      (matching_rows_loop (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) h keys places rows values s state i = ok (.Ok (),dst,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason partialSet, matching_rows_loop (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) h keys places rows values s state i = ok (.Err reason,partialSet,next) ∧
          GrowthStop m (prior ++ writes) reason := by
  unfold matching_rows_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  rw [matching_rows_loop.body] at ordinary ⊢
  by_cases done : i ≥ rows.len
  · simp [done] at ordinary
    subst dst
    exact ⟨[],.empty,state,.inl ⟨by simp [done],by simpa using here,by simpa using paid⟩⟩
  have lt : i.val < rows.len.val := by scalar_tac
  simp only [done,ite_false,Std.bind_assoc] at ordinary ⊢
  have lengths := (spanOf_length hs).symm.trans (Lemma.Proofs.kd_rowsRep_length hR)
  obtain ⟨⟨row,parts⟩,slice,_,I,ks,_,_,hp⟩ :=
    spec_imp_exists (lookup_slice h rows values hs hsv hR i (by omega))
  obtain ⟨rs,read,slice⟩ := (bind_eq_ok ..).mp slice
  obtain ⟨row',pick,slice⟩ := (bind_eq_ok ..).mp slice
  obtain ⟨vs,ids,slice⟩ := (bind_eq_ok ..).mp slice
  obtain ⟨stop,add,slice⟩ := (bind_eq_ok ..).mp slice
  obtain ⟨parts',select,slice⟩ := (bind_eq_ok ..).mp slice
  cases ok_injective slice
  rw [read,bind_ok,pick,bind_ok,ids,bind_ok,add,bind_ok,select,bind_ok] at ordinary ⊢
  let runner := (b.keys width limbs).sort
  obtain ⟨⟨out,next⟩,run,post⟩ := spec_imp_exists
    (lookup_row_checked hkr keys hp
      (SortHost.begin_call (c := runner) (prior := prior) (s := state) ⟨here,paid⟩))
  change query.decide.lookup_row (plan.premises.TableBuffer.Blanket U32 host)
    h places keys parts state = _ at run
  have direct := lookup_row_spec places hkr keys parts hp
  simp only [direct,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
  simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases out with
  | Err reason =>
    obtain ⟨writes,bill,bytes,bad⟩ := post
    refine ⟨_,comparison_budget bill,next,.inr ⟨reason,s,?_,?_⟩⟩
    · simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    · rcases bad with ⟨rfl,fail⟩ | ⟨rfl,fail⟩ <;> exact ⟨bytes,fail⟩
  | Ok found =>
  obtain ⟨⟨compared,comparison,active,pass⟩,eqFound⟩ := post
  rw [← eqFound] at ordinary
  simp only [bind_ok]
  suffices later : ∃ writes, ConflictCost bound word.val writes ∧ ∃ finalState,
      (matching_rows_loop (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) h keys places rows values s state i =
        ok (.Ok (),dst,finalState) ∧ live finalState ((prior ++ compared) ++ writes) ∧
        Passed m ((prior ++ compared) ++ writes)) ∨
      ∃ reason partialSet, matching_rows_loop (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) h keys places rows values s state i =
        ok (.Err reason,partialSet,finalState) ∧ GrowthStop m ((prior ++ compared) ++ writes) reason by
    obtain ⟨later,bill,finalState,result⟩ := later
    refine ⟨_,.append (comparison_budget comparison) bill,finalState,?_⟩
    rw [← List.append_assoc]
    unfold matching_rows_loop at result
    rw [loop.eq_1] at result
    dsimp only at result
    rw [matching_rows_loop.body] at result
    simp only [done,ite_false,read,pick,ids,add,select,run,
      uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at result
    exact result
  unfold matching_rows_loop
  rw [loop.eq_1]
  dsimp only
  rw [matching_rows_loop.body]
  simp only [done,ite_false,read,pick,ids,add,select,run,
    uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨j,inc,eq⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
  have hj : j.val = i.val + 1 := by simpa using eq
  cases found
  · simp only [Bool.false_eq_true,ite_false,inc,bind_ok] at ordinary ⊢
    exact b.matching_rows (i := j) limbs width active pass hkr hs hsv hR rep (by omega) room ordinary
  simp only [ite_true,Std.bind_assoc] at ordinary ⊢
  obtain ⟨opt,find,ordinary⟩ := (bind_eq_ok ..).mp ordinary
  obtain ⟨id,expectId,ordinary⟩ := (bind_eq_ok ..).mp ordinary
  rw [find,bind_ok,expectId,bind_ok]
  obtain ⟨writes,charge,mid,⟨fresh,t,call,active,pass,insert⟩ | ⟨reason,t,call,stopAt⟩⟩ :=
    b.decision_insert (bound := bound) width active pass rep (by omega) (by omega) id
  case inr =>
    refine ⟨_,.table charge,mid,.inr ⟨reason,t,?_,stopAt⟩⟩
    simp [call,uncurry,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  obtain ⟨rowResult,eqOut,_,kept⟩ := spec_imp_exists (idSet_insert_spec rep id (by omega))
  rw [insert] at eqOut
  cases ok_injective eqOut
  have nextCount : (if id.val ∈ xs then xs else xs ++ [id.val]).length +
      (rows.len.val - j.val) ≤ bound := by
    split
    · omega
    · rw [List.length_append,List.length_singleton]; omega
  simp only [direct_insert_id,insert,uncurry,bind_ok,
    inc] at ordinary
  obtain ⟨later,bill,next,run⟩ :=
    b.matching_rows (i := j) limbs width active pass hkr hs hsv hR kept nextCount room ordinary
  refine ⟨_,.append (.table charge) bill,next,?_⟩
  rw [← List.append_assoc]
  simp only [call,uncurry,bind_ok,inc]
  exact run
termination_by rows.len.val - i.val
decreasing_by all_goals omega

open QueryLists AbsStep RecordJoin

variable
    {tabs : List (List (Instance × List Value))} {tables : Slice Usize} {answer : Rep}

/-- Tables share the same accumulating index. The final two empty indexes
are allocated only after the last row, in the order of the translated call. -/
theorem MergeHost.candidate_tables {state : M} {prior : List Event}
    (b : MergeHost host m live word entry)
    (limbs : FreshHost U32 host m live 4#usize)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hkr : List.Forall₂ (RepRep nodes h) places.val aps)
    (htabs : List.Forall₂ (fun (t : Usize) rl => ValueRep nodes h t.val (.keyed rl))
      tables.val tabs)
    (hw : WfHeap nodes h) (room : tabRows tabs + 3 ≤ Usize.max)
    {k : Usize} {s : IdSet} {C : List Instance} {T : Outcome → Prop}
    (rep : CandidateIds nodes h s C) (hx : Exact (Clo T) (candidates C))
    (count : C.length ≤ tabRows (tabs.take k.val))
    (ordinary : lookup_candidates_loop directIds SortHost.direct.limbs h keys places tables () s k =
      ok (.Ok answer,())) :
    ∃ writes, ConflictCost (tabRows tabs) word.val writes ∧ ∃ next,
      (lookup_candidates_loop (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) h keys places tables state s k = ok (.Ok answer,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, lookup_candidates_loop (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) h keys places tables state s k = ok (.Err reason,next) ∧
          GrowthStop m (prior ++ writes) reason := by
  unfold lookup_candidates_loop at ordinary ⊢
  rw [loop.eq_1] at ordinary
  rw [loop.eq_1]
  dsimp only at ordinary ⊢
  rw [lookup_candidates_loop.body] at ordinary ⊢
  by_cases done : k ≥ tables.len
  · obtain ⟨mid,⟨a,call,active,pass,start⟩ | ⟨reason,call,stop⟩⟩ :=
      b.empty_decision width here paid
    case inr =>
      refine ⟨_,.table (.start b.wordSize),mid,.inr ⟨reason,?_,stop⟩⟩
      simp [done,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    obtain ⟨next,run⟩ := b.empty_decision width active pass
    refine ⟨_,.append (.table (.start b.wordSize)) (.table (.start b.wordSize)),next,?_⟩
    rw [← List.append_assoc]
    rcases run with ⟨a',call',active',pass',start'⟩ | ⟨reason,call',stop⟩
    · simp [done,direct_new_ids,start,uncurry,core.result.Result.Insts.CoreOpsTry.branch] at ordinary
      subst answer
      rw [start] at start'
      cases ok_injective start'
      exact .inl ⟨by simp [done,call,call',uncurry,core.result.Result.Insts.CoreOpsTry.branch],
        active',pass'⟩
    · refine .inr ⟨reason,?_,stop⟩
      simp [done,call,call',uncurry,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  have lt : k.val < tables.val.length := by scalar_tac
  obtain ⟨t,hto⟩ : ∃ t, tables.val[k.val]? = some t :=
    ⟨_, List.getElem?_eq_getElem lt⟩
  obtain ⟨rl,hrl,hv⟩ := Lemma.Ir.forall₂_getElem? htabs hto
  have hrk : tabRows (tabs.take (k.val + 1)) = tabRows (tabs.take k.val) + rl.length := by
    rw [List.take_add_one,hrl]; simp [tabRows]
  have hsum : tabRows (tabs.take (k.val + 1)) ≤ tabRows tabs := by
    have := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop (k.val + 1) tabs)
    simp only [List.map_append,List.sum_append] at this
    unfold tabRows
    omega
  simp only [done,ite_false,Std.bind_assoc] at ordinary ⊢
  obtain ⟨result,test,ordinary⟩ := (bind_eq_ok ..).mp ordinary
  rw [test,bind_ok]
  cases result
  case Err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at ordinary
  cases hv with
  | keyed hc hs hsv hR =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      typ_slice_index tables k t hto,Lemma.Machine.scan_vec_index_ok h.cells t _ hc] at ordinary ⊢
    obtain ⟨⟨out,s1,⟨⟩⟩,scan,eq,C1,rep1,hx1,len1⟩ := spec_imp_exists
      (lookup_rows_loop_spec h keys places hkr _ _ hs hsv hR hw s rep hx
        (keyed_rows_inst hw hc) (by omega))
    change out = _ at eq
    subst out
    have lengths := (spanOf_length hs).symm.trans (Lemma.Proofs.kd_rowsRep_length hR)
    obtain ⟨xs,idx,values⟩ := rep
    have equal := values.length_eq
    obtain ⟨ws,charge,mid,⟨call,active,pass⟩ | ⟨reason,partialSet,call,stop⟩⟩ :=
      b.matching_rows (bound := tabRows tabs) limbs width here paid hkr hs hsv hR idx (by omega)
        (by omega) scan
    case inr =>
      refine ⟨_,charge,mid,.inr ⟨reason,?_,stop⟩⟩
      simp [call,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    obtain ⟨j,inc,eq⟩ := usize_add_ok (x := k) (y := 1#usize) (by scalar_tac)
    have hj : j.val = k.val + 1 := by simpa using eq
    simp only [scan,call,uncurry,bind_ok,inc] at ordinary ⊢
    obtain ⟨later,bill,next,run⟩ :=
      b.candidate_tables (k := j) limbs width active pass hkr htabs hw room rep1 hx1
        (by rw [hj,hrk]; omega) ordinary
    refine ⟨_,.append charge bill,next,?_⟩
    rw [← List.append_assoc]
    exact run
termination_by tables.val.length - k.val
decreasing_by omega

theorem MergeHost.lookup_candidates_return {state : M} {prior : List Event}
    (b : MergeHost host m live word entry)
    (limbs : FreshHost U32 host m live 4#usize)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hkr : List.Forall₂ (RepRep nodes h) places.val aps)
    (htabs : List.Forall₂ (fun (t : Usize) rl => ValueRep nodes h t.val (.keyed rl))
      tables.val tabs)
    (hw : WfHeap nodes h) (room : tabRows tabs + 3 ≤ Usize.max)
    (ordinary : lookup_candidates directIds SortHost.direct.limbs h keys places tables () = ok (.Ok answer,())) :
    ∃ writes, ConflictCost (tabRows tabs) word.val writes ∧ ∃ next,
      (lookup_candidates (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) h keys places tables state =
        ok (.Ok answer,next) ∧ live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ reason, lookup_candidates (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) h keys places tables state =
        ok (.Err reason,next) ∧ GrowthStop m (prior ++ writes) reason := by
  obtain ⟨mid,⟨s,call,active,pass,start⟩ | ⟨reason,call,stop⟩⟩ :=
    b.empty_decision width here paid
  case inr =>
    refine ⟨_,.table (.start b.wordSize),mid,.inr ⟨reason,?_,stop⟩⟩
    simp [lookup_candidates,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have rep := idSet_new_spec
  rw [start,spec_ok] at rep
  simp only [lookup_candidates,direct_new_ids,start,call,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch] at ordinary ⊢
  obtain ⟨writes,charge,next,run⟩ :=
    b.candidate_tables (k := 0#usize) (C := []) limbs width active pass hkr htabs hw room
      ⟨[],rep,.nil⟩ topR_exact (Nat.zero_le _) ordinary
  refine ⟨_,.append (.table (.start b.wordSize)) charge,next,?_⟩
  rw [← List.append_assoc]
  exact run

/-- A table admitted to the candidate scan either yields its precise
closure or encounters a real refusal after the incoming history. -/
theorem MergeHost.lookup_candidates_checked {state : M} {prior : List Event}
    (b : MergeHost host m live word entry)
    (limbs : FreshHost U32 host m live 4#usize)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hkr : List.Forall₂ (RepRep nodes h) places.val aps)
    (htabs : List.Forall₂ (fun (t : Usize) rl => ValueRep nodes h t.val (.keyed rl))
      tables.val tabs)
    (hw : WfHeap nodes h) (cap : h.cells.val.length ≤ heapRoom)
    (room : tabRows tabs + 3 ≤ Usize.max)
    (cells : (tabRows tabs + 1) * 96 < 2 ^ (m.bits - 1))
    (items : max 65536 (tabRows tabs) * 16 < 2 ^ (m.bits - 1))
    (keys : Slice Usize) :
    ∃ writes, ConflictCost (tabRows tabs) word.val writes ∧ Addressable m.bits writes ∧
      ∃ next, lookup_candidates (table.IndexBuffer.Blanket host)
        (plan.premises.TableBuffer.Blanket U32 host) h keys places tables state ⦃ r =>
        r.2 = next ∧
        match r.1 with
        | .Ok dst => live next (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
            ∃ C, RepRep nodes h dst C ∧
              Exact (Clo (Union RV (LTabs aps (keys.val.map (·.val)) tabs))) C
        | .Err reason => reason = .Refused ∧ GrowthStop m (prior ++ writes) reason ∧
            ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
              m.grants (prior ++ before) bytes = false ⦄ := by
  obtain ⟨⟨out,⟨⟩⟩,call,err,ok⟩ := spec_imp_exists
    (lookup_tables_loop_spec h keys places hkr tables htabs hw room)
  cases out with
  | Err reason => exact False.elim (Nat.not_lt_of_ge cap (err _ rfl).2)
  | Ok dst =>
    obtain ⟨events,bill,next,run⟩ :=
      b.lookup_candidates_return limbs width here paid hkr htabs hw room call
    have fits := conflict_layout bill b.wordSize le_rfl cells items
    refine ⟨events,bill,fits,next,?_⟩
    rcases run with ⟨done,active,passed⟩ | ⟨reason,done,failure⟩
    · rw [done,spec_ok]
      exact ⟨rfl,active,passed,ok _ rfl⟩
    · obtain ⟨denied,witness⟩ := failure.denied paid fits
      rw [done,spec_ok]
      exact ⟨rfl,denied,failure,witness⟩

end Lemma.Ir.Execution
