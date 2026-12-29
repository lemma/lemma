module
public import Proofs.Query.SizeRecords
public import Proofs.Query.RustLists2LookTop

@[expose] public section

open Aeneas Aeneas.Std WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Ir.RecordJoin Lemma.Link.QueryTable Lemma.Link.QueryLists
open Classical

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {aps : List ARep} {keys : List Nat} {tabs : List (List (Instance × List Value))}

/-- Distinct instances admitted at this scan, across its tables and repeated key positions. -/
noncomputable def lookupCount (aps : List ARep) (keys : List Nat)
    (tabs : List (List (Instance × List Value))) : Nat :=
  {i | LTabs aps keys tabs (.val (.inst i))}.ncard

theorem lookupCount_le :
    lookupCount aps keys tabs ≤
      (tabs.flatten.filter fun row => lookupRow aps keys row.2).length := by
  let rows := tabs.flatten.filter fun row => lookupRow aps keys row.2
  have sub : {i | LTabs aps keys tabs (.val (.inst i))} ⊆
      ((rows.map Prod.fst).toFinset : Set Instance) := by
    rintro i ⟨rl,member,j,k,hrow,found,eq⟩
    cases eq
    rw [Finset.mem_coe,List.mem_toFinset]
    exact List.mem_map.mpr ⟨(i,k),List.mem_filter.mpr
      ⟨List.mem_flatten.mpr ⟨rl,member,hrow⟩,found⟩,rfl⟩
  refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  simpa only [List.length_map] using (rows.map Prod.fst).toFinset_card_le

theorem lookupCount_rows : lookupCount aps keys tabs ≤ tabRows tabs := by
  refine lookupCount_le.trans ?_
  rw [tabRows,← List.length_flatten]
  exact List.length_filter_le _ _

/-- The dense and indexed storage of an exact instance set at a single place. -/
theorem exact_instance_storage (hw : WfHeap nodes heap)
    {ids : eval.query.table.IdSet} {a : ARep} {S : Outcome → Prop}
    (rep : CandidateIds nodes heap ids a.parts.insts) (meaning : Exact S a) :
    ids.items.val.length = {i | S (.val (.inst i))}.ncard ∧
      ids.index.entries.val.length ≤ {i | S (.val (.inst i))}.ncard := by
  obtain ⟨is,hi,hx⟩ := rep
  have nd := nodup_forall₂_inj (instRep_inj hw) hx hi.2.1
  have eq : {i | S (.val (.inst i))} = (a.parts.insts.toFinset : Set Instance) := by
    ext i
    simpa only [Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset] using meaning.insts i
  rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nd,
    idSetRep_length hi,← hx.length_eq]
  exact ⟨rfl,idSetRep_entries hi⟩

/-- At every completed prefix, closure adds no instances. The dense buffer has
one slot per distinct matching instance and the index has at most that many. -/
theorem lookup_prefix_storage (hw : WfHeap nodes heap)
    {ids : eval.query.table.IdSet} {a : ARep}
    (rep : CandidateIds nodes heap ids a.parts.insts)
    (meaning : Exact (Clo (Union RV (LTabs aps keys tabs))) a) :
    ids.items.val.length = lookupCount aps keys tabs ∧
      ids.index.entries.val.length ≤ lookupCount aps keys tabs := by
  have eq : {i | Clo (Union RV (LTabs aps keys tabs)) (.val (.inst i))} =
      {i | LTabs aps keys tabs (.val (.inst i))} := by
    ext i
    simp only [Set.mem_ofPred_eq,clo_val_iff (Decide.inst_not_rigid i), RecordJoin.Union,
      or_iff_right (fun h => Decide.inst_not_rigid i (val_rv h))]
  rw [lookupCount,← eq]
  exact exact_instance_storage hw rep meaning

/-- The extracted missing-key scan returns only its own candidates.
The row ceiling is a precondition for traversal, not the result size. -/
theorem lookup_candidates_storage (hw : WfHeap nodes heap)
    (positions : Slice Usize) (places : Slice eval.query.table.Rep)
    (hkr : List.Forall₂ (RepRep nodes heap) places.val aps)
    (tables : Slice Usize)
    (htabs : List.Forall₂ (fun (t : Usize) rl => ValueRep nodes heap t.val (.keyed rl))
      tables.val tabs)
    (room : tabRows tabs + 3 ≤ Usize.max) :
    eval.query.astep.lists.lookup_candidates directIds Merge.SortHost.direct.limbs
      heap positions places tables () ⦃ r =>
        (∀ e, r.1 = .Err e → e = .Index ∧ heapRoom < heap.cells.val.length) ∧
        ∀ res, r.1 = .Ok res → ∃ p, res = .Top p ∧
          p.insts.items.val.length = lookupCount aps (positions.val.map (·.val)) tabs ∧
          p.insts.index.entries.val.length ≤ lookupCount aps (positions.val.map (·.val)) tabs ⦄ := by
  apply spec_mono (lookup_tables_loop_spec heap positions places hkr tables htabs hw room)
  rintro r ⟨err,done⟩
  refine ⟨err,?_⟩
  intro res ok
  obtain ⟨a,rep,meaning⟩ := done res ok
  obtain ⟨q,rfl⟩ := meaning.top.mpr
    ⟨presentOut,.inl (.inl presentOut_rv),presentOut_has⟩
  cases res with
  | Top p => exact ⟨p,rfl,lookup_prefix_storage (a := .top q) hw rep.2.1 meaning⟩
  | Single | Plain => exact rep.elim

/-- A completed record lends only the instances of its own place. -/
theorem exact_record_instances (hw : WfHeap nodes heap)
    {ps : List Place} {ws : eval.query.ways.Ways} {w : Late.World} {π : Place}
    {r : eval.query.table.Record} (rec : ExactRec nodes heap ps ws w π r) :
    r.rep.instances ⦃ v => v.val.length = {i | Late.MayOut w π (.val (.inst i))}.ncard ⦄ := by
  obtain ⟨a,hr,ha,-⟩ := rec
  have meaning := RecordJoin.rep_exact ha
  have rel := hr.1
  generalize r.rep = x at rel ⊢
  cases x with
  | Top p =>
    obtain ⟨q,hq,hp⟩ := repRep_top rel
    rw [hq] at meaning
    rw [eval.query.table.Rep.instances,spec_ok,deref_val]
    exact (exact_instance_storage (a := .top q) hw hp.2.1 meaning).1
  | Plain f p =>
    obtain ⟨q,hq,hp⟩ := repRep_plain rel
    rw [hq] at meaning
    rw [eval.query.table.Rep.instances,spec_ok,deref_val]
    exact (exact_instance_storage (a := .plain f q) hw hp.2.1 meaning).1
  | Single id =>
    obtain ⟨v,hv,-⟩ := repRep_single rel
    rw [hv] at meaning
    have empty : {i | Late.MayOut w π (.val (.inst i))} = ∅ := by
      ext i
      simpa [ARep.parts,AParts.empty] using meaning.insts i
    rw [eval.query.table.Rep.instances,spec_ok,empty,Set.ncard_empty]
    rfl

/-- Count a record each time it is read, including repeat visits, without
multiplying the largest instance set by the number of places. -/
theorem finished_instance_reads (hw : WfHeap nodes heap)
    {ps visits : List Place} {w : Late.World} {c : Ctx} {W : eval.query.world.World}
    (world : WorldCore nodes c w W heap ps) {reads : List (Slice Usize)}
    (trace : List.Forall₂ (fun π v => ∃ (j : Nat) (r : eval.query.table.Record),
      ps[j]? = some π ∧ W.finished.val[j]? = some true ∧
      W.table.records.val[j]? = some r ∧ r.rep.instances = .ok v) visits reads) :
    (reads.map fun v => v.val.length).sum =
      (visits.map fun π => {i | Late.MayOut w π (.val (.inst i))}.ncard).sum := by
  induction trace with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨j,r,member,done,record,read⟩ := h
    obtain ⟨full,res,atPlace⟩ := world.records j _ r member done record
    have size := exact_record_instances hw atPlace
    rw [res.fields.1] at size
    rw [read,spec_ok] at size
    simp only [List.map_cons,List.sum_cons,size,ih]

open Lemma.Ir.AbsStep Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Decide

/-- At a pinned table, the scan charge is exactly the number of instance
outcomes of this lookup step, even with repeated key places. -/
theorem lookupCount_step {w : Late.World} {Φ : Ir.Frame} {tb : Expr} {ks : List Expr}
    (hcut : ¬ w.CutAt Φ tb) {rows : List (Instance × List Value)}
    (hpin : ∀ o, Late.MayOut w ⟨Φ, tb⟩ o ↔ o = .val (.keyed rows)) (hD : Distinct rows)
    {A : Place → ARec} (hA : ∀ e ∈ (lookupKeys ks).1, Late.ARec.Rep w ⟨Φ, e⟩ (A ⟨Φ, e⟩)) :
    lookupCount ((lookupKeys ks).1.map fun e => (A ⟨Φ, e⟩).rep) (lookupKeys ks).2 [rows] =
      {i | StepOut w ⟨Φ,.lookup tb ks⟩ (.val (.inst i))}.ncard := by
  unfold lookupCount
  congr 1
  ext i
  exact (lookup_tabs_one hcut hpin hD hA i).symm

end Lemma.Size
