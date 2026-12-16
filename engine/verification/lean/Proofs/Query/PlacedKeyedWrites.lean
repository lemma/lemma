module
public import Proofs.Query.SearchRangePlaced
public import Proofs.Query.SearchRangeJunction
public import Proofs.Machine.BytesKeyRequirements
public import Proofs.Steps.GrowKeyed

/-! The two scans of an index and the ranges retained by their result. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes Lemma.eval.steps_lists Lemma.eval.keyed

namespace Lemma.Link.QuerySearch

open HeapSpec Lists

namespace RangeWrites

variable {h hv : eval.heap.Heap}

theorem itemWrites {items out} (call : item_outcomes h items = ok (out,hv)) : RangeWrites h hv := by
  unfold item_outcomes item_outcomes_loop0 at call
  refine QueryCanon.loop_ok_inv (fun z => RangeWrites h z.1) (fun z => RangeWrites h z.2)
    ?_ (same h) call
  rintro ⟨heap,os,i⟩ earlier r body
  dsimp only [item_outcomes_loop0.body] at body
  split at body
  · obtain ⟨item,_,body⟩ := (bind_eq_ok ..).mp body
    cases item with
    | Row =>
      obtain ⟨⟨id,m⟩,write,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact earlier.trans (intern write trivial)
    | Listed =>
      obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact earlier
    | NoValue =>
      obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact earlier
  · cases Result.ok_injective body
    exact earlier

theorem internTable {rows vs id} (call : intern_table h rows vs = ok (id,hv))
    (rs : rows.val.length * rowBytes ≤ AddressWidth.w32.roomLimit)
    (ids : vs.val.length * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  unfold intern_table at call
  obtain ⟨⟨i,m⟩,put,call⟩ := (bind_eq_ok ..).mp call
  have written := intern put ⟨rs,ids⟩
  simp only [Std.uncurry_apply_pair] at call
  split at call
  · obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨_,_⟩,_,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨_,_,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨written.length,written.run⟩
  · cases Result.ok_injective call
    exact written

private def FitsKeys (reqs : alloc.vec.Vec eval.heap.Requirement) : Prop :=
  ∀ req ∈ reqs.val, ∀ rd, eval.heap.req_draft req = ok rd →
    ∀ n ∈ reqDraftIdLens rd, n * idBytes ≤ AddressWidth.w32.roomLimit

private theorem conflictKeysFit {nodes rows vs c rl v w}
    (rep : RowsRep nodes h (vs.val.map (·.val)) rows.val rl)
    (ids : vs.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (start : FitsKeys v) (run : keyed_rows_loop1 rows vs c v 0#usize = ok w) : FitsKeys w := by
  unfold keyed_rows_loop1 at run
  refine QueryCanon.loop_ok_inv (fun z => FitsKeys z.1) FitsKeys ?_ start run
  rintro ⟨reqs,i⟩ prev r body
  dsimp only [keyed_rows_loop1.body] at body
  split at body
  · obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨_,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨key,read,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨copied,copy,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨added,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    have part := keySliceBound rep (QueryCanon.vec_index_eq_ok get) read
    have eq := spec_at (Lists.copy_ids_spec key) copy
    change FitsKeys added
    intro req mem rd draft
    rw [Replay.vec_push_ok_val push,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact prev _ old _ draft
    cases Result.ok_injective draft
    simpa [reqDraftIdLens,eq] using (Nat.mul_le_mul_right idBytes part).trans ids
  · cases Result.ok_injective body
    exact prev

private theorem emptyKeysFit {empties v}
    (call : keyed_rows_loop0 empties (alloc.vec.Vec.new _) 0#usize = ok v) : FitsKeys v := by
  unfold keyed_rows_loop0 at call
  refine QueryCanon.loop_ok_inv (fun z => FitsKeys z.1) FitsKeys ?_
    (by simp [FitsKeys,alloc.vec.Vec.new]) call
  rintro ⟨reqs,i⟩ prev r body
  dsimp only [keyed_rows_loop0.body] at body
  split at body
  · obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨added,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨_,_,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    change FitsKeys added
    intro req mem rd draft
    rw [Replay.vec_push_ok_val push,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact prev _ old _ draft
    cases Result.ok_injective draft
    simp [reqDraftIdLens]
  · cases Result.ok_injective body
    exact prev

private theorem keysEnd {ctx f index vs out P xs}
    (program : ProgramRep ctx.program P)
    (values : ValuesRep ctx.program.exprs.nodes.val h vs xs)
    (rs : ∀ rl, P.parseRows xs.length xs = some rl →
      rl.length * rowBytes ≤ AddressWidth.w32.roomLimit)
    (ids : vs.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (small : CellsSmall hv) (limit : hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit)
    (call : keyed_out ctx h f index vs = ok (out,hv)) : RangeWrites h hv := by
  unfold keyed_out at call
  obtain ⟨opt,parse,call⟩ := (bind_eq_ok ..).mp call
  cases opt with
  | none => cases Result.ok_injective call; exact same _
  | some rows =>
  have parsed := spec_at (kd_parse_rows_spec ctx h P program vs xs values) parse
  cases pr : P.parseRows xs.length xs with
  | none => rw [pr] at parsed; exact False.elim parsed
  | some rl =>
  rw [pr] at parsed
  have fit : rows.deref.val.length * rowBytes ≤ AddressWidth.w32.roomLimit := by
    rw [s1_deref_val,kd_rowsRep_length parsed.1]
    exact rs _ pr
  change keyed_rows ctx h f index rows vs = ok (out,hv) at call
  unfold keyed_rows at call
  obtain ⟨e,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨c,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨distinct,_,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨clear,_,call⟩ := (bind_eq_ok ..).mp call
  rw [show keyed_rows_loop2 = keyed_rows_loop0 from rfl,show keyed_rows_loop3 = keyed_rows_loop1 from rfl]
    at call
  cases clear <;> cases index <;> cases distinct <;>
    simp only [Bool.false_eq_true,↓reduceIte] at call
  all_goals first
    | (obtain ⟨⟨id,m⟩,make,call⟩ := (bind_eq_ok ..).mp call
       cases Result.ok_injective call
       first | exact internTable make fit ids | exact intern make trivial)
    | (obtain ⟨v,build,call⟩ := (bind_eq_ok ..).mp call
       have empty := emptyKeysFit build
       first
       | exact raiseAll call (by simpa [FitsKeys] using empty) small limit
       | (obtain ⟨w,add,call⟩ := (bind_eq_ok ..).mp call
          have keys := conflictKeysFit parsed.1 ids empty add
          exact raiseAll call (by simpa [FitsKeys] using keys) small limit))
private theorem keyFailure {os o} (test : eval.outcomes.strict h os = ok (.Violation o,hv))
    (small : CellsSmall hv) (limit : hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  unfold eval.outcomes.strict at test
  obtain ⟨b,_,test⟩ := (bind_eq_ok ..).mp test
  cases b with
  | true =>
    obtain ⟨_,_,test⟩ := (bind_eq_ok ..).mp test
    cases Result.ok_injective test
  | false =>
    obtain ⟨⟨opt,h1⟩,comb,test⟩ := (bind_eq_ok ..).mp test
    cases opt with
    | none => exact (fail_not_ok test).elim
    | some =>
      cases Result.ok_injective test
      unfold eval.outcomes.combined at comb
      obtain ⟨_,_,finish⟩ := (bind_eq_ok ..).mp comb
      exact violationCall finish small limit

variable {ctx : eval.context.Ctx} {c : Ctx} {L : Limits} {m : eval.outcome.Memo} {es : List Entry}

private theorem keysTail {v n cursor f index p x ts ρ reads outputs z}
    (env : StepEnv ctx h c L m es)
    (value : ValueRep ctx.program.exprs.nodes.val h v.val x)
    (list : x.asList? = some ts) (length : n.val = ts.length)
    (listCap : n.val ≤ 2 ^ 30)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ρ)
    (endAt : ¬ cursor < n)
    (scanned : listScan c (Memo.ofEntries es) ts = .done reads outputs)
    (room : ts.length * (1 + κ c.prog) < Usize.max)
    (rowFit : ts.length * rowBytes ≤ AddressWidth.w32.roomLimit)
    (rawFit : ts.length * (1 + κ c.prog) * idBytes ≤ AddressWidth.w32.roomLimit)
    (call : step_keyed_loop0.body ctx.program ctx.annotations ctx.tables ctx.request m f index p v n h cursor = ok z) :
    match z with
    | .cont _ => False
    | .done y => CellsSmall y.2 → y.2.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit →
        RangeWrites h y.2 := by
  have keys := (listScan_done_iff c _ ts reads outputs).mp scanned
  have limits := keyed_scan_room room keys
  obtain ⟨initial,one,initEq⟩ := spec_imp_exists (one_read_spec p)
  have readRep : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) initial.val [ρ] := by
    rw [show initial.val = [p] from initEq]
    exact .cons place .nil
  have inner := keyed_read_loop env v n x ts value list length n.val 0#usize initial
    (alloc.vec.Vec.new eval.steps_lists.Item) [ρ] [] reads outputs (by simp) (by simp) readRep
    (by simp [alloc.vec.Vec.new]) (by simp) (by simpa [initEq] using limits.1)
    (by simp [alloc.vec.Vec.new]) (by simpa using scanned)
  obtain ⟨⟨h1,rs,items⟩,second,eq,iss,_,itemRep,itemLen,flat,_⟩ := spec_imp_exists inner
  dsimp only at eq itemRep itemLen flat
  subst h1
  simp only [List.flatten_nil, List.nil_append] at flat
  have rep : List.Forall₂ (Lists.ItemRep ctx.program.exprs.nodes.val h) items.deref.val iss := by
    simpa using itemRep
  have slack := (listRoom_of_env env).slack
  have count : (rowIds items.deref.val).toFinset.card ≤ 2 ^ 30 := by
    have := rowIds_card_le_length items.deref.val
    have := rep.length_eq
    omega
  obtain ⟨⟨os,h2⟩,make,grow,osRep⟩ := spec_imp_exists
    (item_outcomes_spec h items.deref iss env.2.1.2.2.1 (by omega) rep (by rw [flat]; exact limits.2))
  dsimp only at grow osRep
  have front := itemWrites make
  have repOs : List.Forall₂ (OutcomeRep ctx.program.exprs.nodes.val h2) os.deref.val outputs := by
    rw [s1_deref_val,← flat]
    exact osRep
  obtain ⟨sr,h3,test,_,spec⟩ := pure_strict_r ctx h2 c os.deref outputs
    ((PureEnv.noRoom (kk_pureEnv env)).grew grow) (by have := grow.2.2.1; omega) repOs
  simp only [step_keyed_loop0.body,endAt,↓reduceIte,one,second,make,test,
    Std.bind_ok,Std.uncurry_apply_pair] at call
  cases sr with
  | Violation =>
    cases Result.ok_injective call
    intro small cap
    exact front.trans (keyFailure test small cap)
  | Values vs =>
    cases s1_strict_values_heap test
    obtain ⟨xs,vals,vsRep⟩ := spec
    obtain ⟨⟨opt,u⟩,finish,call⟩ := (bind_eq_ok ..).mp call
    cases opt with
    | none => exact (fail_not_ok call).elim
    | some =>
      cases Result.ok_injective call
      intro small cap
      have values : ValuesRep ctx.program.exprs.nodes.val h2 vs.deref xs := by
        rw [ValuesRep,s1_deref_val]
        exact vsRep
      refine front.trans (keysEnd (kk_pureEnv env).1 values ?_ ?_ small cap finish)
      · intro rl parse
        rw [← (ListKeysProof.keys_rows keys xs xs.length rl vals le_rfl parse).1]
        exact rowFit
      · have len : vs.deref.val.length = xs.length := by simpa using values.length_eq
        have eq := ListKeysProof.mapM_length_some vals
        have lim := (keys_scan_lengths (fun hd => QueryLists.key_le_kappa hd) keys).2
        exact (Nat.mul_le_mul_right _ (by omega : vs.deref.val.length ≤ ts.length * (1 + κ c.prog))).trans rawFit

/-- The scan can stop with a new frame at the first key member that has no answer. -/
private theorem keyMiss {nodes q Φ}
    (grew : Grew nodes h hv 1) (frame : FrameRep nodes hv q Φ)
    (fresh : hv.cells.val.length = h.cells.val.length ∨ q = h.cells.val.length) :
    RangeWrites h hv := by
  refine ⟨List.IsPrefix.length_le grew.1.1,fun _ _ =>
    ⟨Replay.lightInv_of_wf grew.2.1,grew.1,?_⟩⟩
  intro i cell start get
  have stop := (List.getElem?_eq_some_iff.mp get).1
  have := grew.2.2.1
  have eq : i = q := by omega
  subst i
  cases frame with
  | root atFrame _ _ | cons atFrame _ _ _ =>
    cases Option.some.inj (get.symm.trans atFrame)
    simp [CellRanges,idLens,rowLens,dimLens]

private theorem keyLoop {v n f index p x ts ρ result}
    (env : StepEnv ctx h c L m es)
    (value : ValueRep ctx.program.exprs.nodes.val h v.val x)
    (list : x.asList? = some ts) (length : n.val = ts.length)
    (listCap : ts.length ≤ 2 ^ 30)
    (place : PlaceRep ctx.program.exprs.nodes.val h p ρ)
    (room : ts.length * (1 + κ c.prog) < Usize.max)
    (rowFit : ts.length * rowBytes ≤ AddressWidth.w32.roomLimit)
    (rawFit : ts.length * (1 + κ c.prog) * idBytes ≤ AddressWidth.w32.roomLimit)
    (call : step_keyed_loop0 ctx.program ctx.annotations ctx.tables ctx.request h m f index p v n 0#usize =
      ok (result,hv)) (small : CellsSmall hv) (limit : hv.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit) :
    RangeWrites h hv := by
  unfold step_keyed_loop0 at call
  refine QueryCanon.loop_ok_inv (fun z => z.1 = h ∧ z.2.val ≤ n.val ∧ ∃ ps os,
      listScan c (Memo.ofEntries es) (ts.take z.2.val) = .done ps os)
    (fun z => CellsSmall z.2 → z.2.cells.val.length * idBytes ≤ AddressWidth.w32.roomLimit →
      RangeWrites h z.2) ?_ ⟨rfl,by simp,[],[],by simp [listScan]⟩ call small limit
  rintro ⟨heap,i⟩ ⟨eq,le,ps,os,pre⟩ r body
  dsimp only at eq le pre body
  subst heap
  by_cases lt : i.val < n.val
  · have inList : i.val < ts.length := by omega
    rcases keyed_scan_body env f v n i index p x ts value list length lt _
      (List.getElem?_eq_getElem inList) with ⟨-,_,fail⟩ | scan
    · exact (fail_not_ok (fail.symm.trans body)).elim
    have post := spec_at scan body
    rcases r with ⟨u,j⟩ | ⟨s,u⟩
    · obtain ⟨same,inc,reads,outs,next⟩ := post
      refine ⟨same,by dsimp only; omega,ps ++ reads,os ++ outs,?_⟩
      dsimp only
      rw [inc]
      exact (listScan_done_iff c _ _ _ _).mpr
        (keys_take_succ inList ((listScan_done_iff c _ _ _ _).mp pre)
          ((elemScan_done_iff c _ _ _ _).mp next))
    · obtain ⟨q,ρ,_,_,grew,repr,fresh⟩ := post
      exact fun _ _ => keyMiss grew repr.1 fresh
  · rw [List.take_of_length_le (by omega : ts.length ≤ i.val)] at pre
    have tail := keysTail env value list length (by omega) place (by scalar_tac) pre room rowFit rawFit body
    cases r with
    | cont => exact False.elim tail
    | done => exact tail

end RangeWrites

open QueryAStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.QueryDepthW.TS Lemma.Ir.OutcomeReach Lemma.Ir.AbsStep

variable {c : Ctx} {L : Limits} {es E : List Entry} {π : Place}

/-- Keyed operations retain at most one row per item. Before trimming duplicates,
each item contributes its own outcome and at most one outcome per key field. -/
theorem step_ranges_keyed {ctx h m p s hv N}
    (raw : Lmax c.prog c.ann N * (1 + κ c.prog) * bOutcome ≤ AddressWidth.w32.roomLimit)
    (env : StepEnv ctx h c L m es) (ans : IsAnswer c es) (ref : IsAnswer c E)
    (all : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (sub : ∀ e ∈ es, HasEntry E e.place) (has : HasEntry E π)
    (rep : PlaceRep ctx.program.exprs.nodes.val h p π) (ranges : HeapRanges h)
    (side : StepSide c (Memo.ofEntries es) π)
    (keyed : (∃ l, π.expr = .unique l) ∨ ∃ l, π.expr = .index l)
    (step : eval.steps.step ctx h m p 0#usize = ok (s,hv))
    (ext : HeapExtends h hv) (wf : WfHeap ctx.program.exprs.nodes.val hv)
    (small : CellsSmall hv) (fit : hv.cells.val.length * (bCell / 2) ≤ AddressWidth.w32.roomLimit) :
    HeapRanges hv := by
  suffices writes : RangeWrites h hv from
    ranges.extend ext ((writes.run (Replay.lightInv_of_wf env.2.1.2.2.1) (Replay.wf_room wf)).2.2)
  have used := (Nat.mul_le_mul_left _ (show idBytes ≤ bCell / 2 by decide)).trans fit
  have setup := env.2.2.2.2.1
  have hyp : Hyp (c.widening c.ann L) c.ann L := ⟨setup,rfl⟩
  have good := placed_good setup ref all has
  obtain ⟨le,hx⟩ : ∃ l, π.expr = .unique l ∨ π.expr = .index l := by
    rcases keyed with ⟨l,eq⟩ | ⟨l,eq⟩
    · exact ⟨l,.inl eq⟩
    · exact ⟨l,.inr eq⟩
  obtain ⟨_,_,_,_,_,_,_, -, -, -, hk⟩ := QueryLists.keyed_listTy hyp hx good
  have positive : 1 ≤ κ c.prog := QueryLists.kappa_pos hk
  obtain ⟨a,index,leRep,dispatch⟩ : ∃ (a : Usize) (index : Bool),
      ExprRep ctx.program.exprs.nodes.val a.val le ∧ eval.steps.step ctx h m p 0#usize =
        step_keyed ctx h m p a index 0#usize := by
    have lhs := rep.2
    rcases hx with eq | eq
    · rw [eq] at lhs
      cases lhs with
      | unique hn arg => exact ⟨_,false,arg,kk_step_eq_unique hn⟩
    · rw [eq] at lhs
      cases lhs with
      | index hn arg => exact ⟨_,true,arg,kk_step_eq_index hn⟩
  rw [dispatch] at step
  unfold step_keyed at step
  obtain ⟨hmemo,hwf,hprog⟩ := stepEnv_parts env
  rcases list_operand_spec h m es p.frame a π.frame le hmemo hwf hprog rep.1 leRep (listRoom_of_env env) with
    ⟨_,_,_,_,fail⟩ | okList
  · simp [fail] at step
  obtain ⟨⟨read,h1⟩,get,eq,matchRep⟩ := spec_imp_exists okList
  dsimp only at eq
  subst h1
  rw [get] at step
  simp only [Std.bind_ok,Std.uncurry_apply_pair] at step
  cases read with
  | Need => cases Result.ok_injective step; exact .same _
  | Pass =>
    obtain ⟨_,_,step⟩ := (bind_eq_ok ..).mp step
    cases Result.ok_injective step
    exact .same _
  | Elements q v n =>
    cases atMemo : Memo.ofEntries es ⟨π.frame,le⟩ with
    | none => rw [atMemo] at matchRep; exact matchRep.elim
    | some out =>
      cases out with
      | violation => rw [atMemo] at matchRep; exact matchRep.elim
      | val x =>
        rw [atMemo] at matchRep
        obtain ⟨place,value,ts,list,length,listCap⟩ := matchRep
        have room := side.keyedRaw le hx x ts atMemo list
        obtain ⟨o,site,limit⟩ := placed_lists setup ans ref all sub N _ _ _ atMemo list
        have sized : ts.length ≤ Lmax c.prog c.ann N := by
          rw [Lmax, RoomQ.maxOcc_eq c.prog c.ann N false (c.prog.framesOf c.ann N)]
          exact limit.trans ((Nat.le_succ _).trans (le_foldr_max_of_mem
            (List.mem_map_of_mem (f := fun y : Room.Occ => len y.a) site)))
        have granted := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sized)).trans raw
        refine RangeWrites.keyLoop env value list length listCap place room ?_ ?_ step small used
        · rw [Nat.mul_assoc] at granted
          exact (Nat.mul_le_mul_left _ (show rowBytes ≤ (1 + κ c.prog) * bOutcome by
            unfold rowBytes bOutcome; omega)).trans granted
        · exact (Nat.mul_le_mul_left _ (show idBytes ≤ bOutcome by decide)).trans granted

end Lemma.Link.QuerySearch
