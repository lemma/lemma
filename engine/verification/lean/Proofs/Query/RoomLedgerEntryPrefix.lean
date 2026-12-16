module
public import Proofs.Query.RoomLedgerEntryUniv
public import Proofs.Query.RoomLedgerOrdinary

/-! Origins of physical IDs in the exact place set of an extending representative table. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren
  Lemma.Link.RoomCount Lemma.Link.QueryWorld Lemma.Link.QueryClose Lemma.Link.RoomLedger
  Lemma.Ir.FramesSitedProof

variable {kind : RunKind} {w : World} {entry src π τ : Place} {T : List Key}
  {A : Annotations} {L : Limits} {G : List Key → Prop} {rec : Place → ARec → Prop}

theorem chargeable_slot {ctx wid ch p}
    (E : Env w A L) (slot : Ids kind w ch entry (EntryRunRec ctx w wid G) p) :
    Ids kind w ch entry (ChargeableRecord w A) p := by
  rcases slot with h | h | ⟨q,b,ens,rec,inside⟩
  · exact ids_of_ens h
  · exact .inr (.inl h)
  · exact ids_of_image ens (rec.chargeable E) inside

/-- The input table determines every destination of the inverse. The argument
uses the finished canonical slot and its swaps, before executing materialize. -/
theorem inverse_funds {ctx : eval.context.Ctx} {wid P N heap W ps}
    (E : Env w A L) (world : WorldRep ctx.program.exprs.nodes.val heap W w wid ps T)
    (fam : FamInv ctx.program.exprs.nodes.val w W heap ps)
    (run : G T) (slots : PrefixSlots G (fun t => Ids kind w (firstMet w t) entry
      (EntryRunRec ctx w wid G)) T ps)
    (counts : PlaceCounts kind w (firstMet w T) entry (ChargeableRecord w A) P A N)
    {id c : Usize} (decided : W.canon.val[id.val]? = some (some c))
    (finished : W.finished.val[c.val]? = some true)
    {v : alloc.vec.Vec eval.query.canon.Swap} (swaps : W.swaps.val[id.val]? = some v)
    (slot : ps[id.val]? = some src) (source : PrefixEns kind w entry G T src)
    {ks a r} (sw : SwapsRep heap v.val ks) (stored : W.table.records.val[c.val]? = some r)
    (rep : RecordRep ctx.program.exprs.nodes.val heap ps r a) :
    (ps.toFinset ∪ ((materialize ks a).families ++ (materialize ks a).reads).toFinset).card ≤
      Pid P A N := by
  obtain ⟨raw,endpoint,v',keys,atRaw,atEnd,atSwap,valid,can,ok,_⟩ := world.canon id.val c decided
  cases Option.some.inj (atRaw.symm.trans slot)
  cases Option.some.inj (atSwap.symm.trans swaps)
  cases swapsRep_fun valid sw
  have fin : FinRec ctx.program.exprs.nodes.val W heap ps endpoint a :=
    ⟨c.val,r,atEnd,finished,stored,rep⟩
  have charge : ChargeableRecord w A endpoint a :=
    ⟨finRec_exact world fin,fun good =>
      reachRec_finRec E.hyp world fam (matCanon_of fam world.table.2.1) _ good _ fin⟩
  have images := inverse_image_slots E source ok (a := a) (by rw [can]; exact charge)
  apply (Finset.card_le_card (t := countedIds counts) ?_).trans (placesE_card _)
  intro p mem
  apply (mem_placesE (places_fit _ _ _ _ _ counts)).mpr
  rcases Finset.mem_union.mp mem with old | new
  · exact chargeable_slot E (slots T (List.prefix_refl _) run p (List.mem_toFinset.mp old))
  · exact images T (List.prefix_refl _) run p (List.mem_toFinset.mp new)

/-- Inherited slots and the proposed inverse share a single ID budget.
The returned finished record pays the images on subsequent extensions. -/
theorem materialize_entry_origins {ctx : eval.context.Ctx} {wid : Bool} {P N U Dr base heap W ps rs ob eligible images}
    (E : Env w A L) (wordSize : Usize.max = 2 ^ 64 - 1) (fits : StaticFits P A N U Dr base)
    (wf : WfExprs ctx.program.exprs.nodes.val) (heapWf : WfHeap ctx.program.exprs.nodes.val heap)
    (small : CellsSmall heap)
    (state : WorldLedger ctx.program.exprs.nodes.val P A N U base heap W w wid ps T rs ob eligible images)
    (context : W.ctx = ctx) (run : G T)
    (slots : PrefixSlots G (fun t => Ids kind w (firstMet w t) entry (EntryRunRec ctx w wid G)) T ps)
    (counts : PlaceCounts kind w (firstMet w T) entry (ChargeableRecord w A) P A N)
    {id c : Usize} (decided : W.canon.val[id.val]? = some (some c))
    (pending : W.finished.val[id.val]? = some false) (finished : W.finished.val[c.val]? = some true)
    {v : alloc.vec.Vec eval.query.canon.Swap} (swaps : W.swaps.val[id.val]? = some v)
    (slot : ps[id.val]? = some src) (source : PrefixEns kind w entry G T src)
    (room : 4 * S P A N + 2 ≤ Usize.max) :
    W.materialize heap id c ⦃ q => MaterialRun P A N (Pid P A N) W heap id c q ∧ ∃ out a, ps <+: out ∧
      WorldLedger ctx.program.exprs.nodes.val P A N U base q.2 q.1 w wid out T rs ob out.toFinset images ∧
      EntryRunRec ctx w wid G src a ∧ FinRec ctx.program.exprs.nodes.val q.1 q.2 out src a ∧
      out.toFinset = ps.toFinset ∪ (a.families ++ a.reads).toFinset ∧
      PrefixSlots G (fun Tf p => Ids kind w (firstMet w Tf) entry (EntryRunRec ctx w wid G) p) T out ⦄ := by
  have initial : ps.length ≤ Pid P A N := by
    refine (RoomLedger.length_le_card state.rep.table.2.1 (s := countedIds counts) ?_).trans (placesE_card _)
    intro p mem
    apply (mem_placesE (places_fit _ _ _ _ _ counts)).mpr
    exact chargeable_slot E (slots T (List.prefix_refl _) run p mem)
  refine spec_mono (materialize_ledger_physical E wordSize fits wf heapWf small state
    decided pending finished swaps initial
    (limit := Pid P A N) (by unfold S at room; omega)
    (fun ks a r sw stored rep => inverse_funds E state.rep state.fams run slots counts
      decided finished swaps slot source sw stored rep) room) ?_
  · rintro q ⟨work,_,wfOut,_,⟨grown,table,growth,shape,_⟩,out,pre,ledger,_,ks,r,a,raw,_,_,_,stored,fin,places⟩
    cases Option.some.inj (stored.symm.trans slot)
    have ctxOut : q.1.ctx = ctx := by
      obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := growth
      rw [shape]
      exact context
    have selected := entryFinRec_of_ledger ledger ctxOut run wfOut fin
    refine ⟨work,out,_,pre,ledger,selected,fin,places,?_⟩
    intro Tf ext adm p inside
    have mem := List.mem_toFinset.mpr inside
    rw [places] at mem
    rcases Finset.mem_union.mp mem with prior | image
    · exact slots Tf ext adm p (List.mem_toFinset.mp prior)
    · exact ids_of_image (source Tf ext adm) selected
        (List.mem_append.mpr (List.mem_append.mp (List.mem_toFinset.mp image)).symm)

/-- A returned compressed ID has a counted origin even when reused from the global
memo, and keeps that origin in the representative tables of subsequent visits. -/
theorem global_prefix_source (E : Env w A L) {Φ : Frame} {l : Nat} {fb : Option Expr}
    {ρ : Place} {T' : List Key} (src : VisitOrigin w entry T ρ ⟨Φ,.given l fb⟩)
    (pre : T <+: T') (good : GoodP w A entry) (region : HoldF (Region w) entry.frame)
    (met : ∀ Tf, G Tf → GoodMet w Tf) (opened : OpenGiven w ⟨Φ,.given l fb⟩)
    {ps : List Place} {P : List Nat} {Es : List (Key × Key × Key)}
    (edges : EdgesWf w Es) (places : PlacesWf w ps T' P Es)
    (reads : ∀ τ, GlobalsHold ps P Es τ → GlobalRead w Φ.instance.definition l τ)
    {x : Nat} (mem : x ∈ P) :
    ∃ π, (∀ later, ps <+: later → later[x]? = some π) ∧ ∀ Tf, T' <+: Tf → G Tf →
      π ∈ KCanon .query w (firstMet w Tf) entry rec := by
  obtain ⟨π,n,C,slot,roots,inner,spells⟩ := places x mem
  refine ⟨π,fun _ ext => getElem?_of_prefix ext slot,fun Tf ext run => ?_⟩
  obtain ⟨ens,can⟩ := visitOrigin_ens_canon E (met Tf run) good region (src.prefix (pre.trans ext))
  exact globRead_mem_kCanon E ens can opened (met Tf run) (fun _ _ => rfl)
    (rootsFirst_prefix ext roots) (spells_class E edges.1 spells)
    (reads _ ⟨x,mem,π,n,C,slot,inner,spells,rfl⟩)

/-- The outstanding part of the preallocation count is exactly the inherited
slots outside this table's canonical set. Earlier direct allocations and
retry allocations fit together with the candidate under one canonical bound. -/
theorem global_prefix_debt {old ps : List Place} (physical : GlobalPhysical w entry old ps T)
    {Tf} (pre : T <+: Tf) (met : GoodMet w Tf) {n : Nat}
    (canonical : FinLe (KCanon .query w (firstMet w Tf) entry rec) n)
    (kept : old <+: ps) (distinct : ps.Nodup) (fresh : π ∉ ps)
    (candidate : Ens .query w (firstMet w Tf) entry π ∧ Canon w (firstMet w Tf) 0 π π) :
    (insert π ps.toFinset \ placesE canonical = old.toFinset \ placesE canonical) ∧
      ps.length + 1 ≤ n + (old.toFinset \ placesE canonical).card := by
  let c := placesE canonical
  have inside {p} (paid : Ens .query w (firstMet w Tf) entry p ∧ Canon w (firstMet w Tf) 0 p p) :
      p ∈ c := (mem_placesE canonical).mpr ⟨ids_of_ens paid.1,paid.2⟩
  have covered : insert π ps.toFinset ⊆ c ∪ (old.toFinset \ c) := by
    intro x hx
    by_cases hit : x ∈ c
    · exact Finset.mem_union_left _ hit
    rcases Finset.mem_insert.mp hx with rfl | was
    · exact (hit (inside candidate)).elim
    obtain ⟨i,slot⟩ := List.getElem?_of_mem (List.mem_toFinset.mp was)
    rcases physical i x slot with prior | made
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr (List.mem_of_getElem? prior),hit⟩)
    · exact (hit (inside (made Tf pre met))).elim
  have bound := (Finset.card_le_card covered).trans (Finset.card_union_le ..)
  rw [Finset.card_insert_of_notMem (by simpa using fresh),List.toFinset_card_of_nodup distinct] at bound
  refine ⟨Finset.ext fun x => ⟨?_,?_⟩,bound.trans (Nat.add_le_add_right (placesE_card canonical) _)⟩
  · intro hx
    obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (covered mem)).resolve_left miss
  · intro hx
    obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem
      (List.mem_toFinset.mpr (kept.subset (List.mem_toFinset.mp mem))),miss⟩

/-- Physical insertion with independent ordinary-read and inverse-image
histories. Only the inherited differences from the canonical set need such
histories. The cardinal inequality is proved before executing the lookup. -/
theorem global_insert_ordinary {ctx : eval.context.Ctx} {Λ : QueryMust.Ledg}
    {heap W wid old ps T0 account} (hn : WfExprs ctx.program.exprs.nodes.val)
    (state : QueryMust.MWorldL ctx.program.exprs.nodes.val Λ ctx w wid G W heap ps T account)
    (E : Env w Λ.A L) (good : GoodP w Λ.A entry) (region : HoldF (Region w) entry.frame)
    {Φ : Frame} {l : Nat} {fb : Option Expr} (visit : VisitOrigin w entry T0 src ⟨Φ,.given l fb⟩)
    (grown : T0 <+: T) (opened : OpenGiven w ⟨Φ,.given l fb⟩)
    {budget} (chosen : T <+: budget) (met : ∀ Tf, G Tf → GoodMet w Tf) (run : G budget)
    (history : GlobalRunSlots ctx.program.exprs.nodes.val w Φ.instance.definition l old ps T)
    (kept : old <+: ps) {raw} (place : PlaceRep ctx.program.exprs.nodes.val heap raw π)
    (candidate : MemberWalkSlot w Φ.instance.definition l T π)
    (counts : PlaceCounts .query w (firstMet w budget) entry (EntryRunRec ctx w wid G) Λ.P Λ.A Λ.N)
    {inputTable debt} (prior : OrdinaryBalance ctx w wid entry .query G inputTable old debt)
    (extended : inputTable <+: T) (settled : debt ⊆ placesE counts.canon ∪ placesE (counts.joint.union counts.sup))
    {mine : eval.query.table.IdSet} (reads : ReadsOk ps mine) :
    W.insert_id raw mine ⦃ r => ∃ j : Usize, ∃ out,
      (out = ps ∨ (π ∉ ps ∧ out = ps ++ [π])) ∧ out[j.val]? = some π ∧
      QueryMust.MStepL ctx.program.exprs.nodes.val Λ ctx w wid G W heap ps T r.1 heap out T .physical ∧
      OrdinaryBalance ctx w wid entry .query G T out debt ∧
      IdSetRep r.2 (if j.val ∈ idsOf mine then idsOf mine else idsOf mine ++ [j.val]) ⦄ := by
  have cap := prior.charge E met good region (extended.trans chosen) run counts ∅ (by simpa using settled)
  simp only [Finset.sdiff_empty] at cap
  have physical := globalRun_physical E good region visit grown opened history
  have freshRoom (fresh : π ∉ ps) : ps.length < Pid Λ.P Λ.A Λ.N := by
    have cand := memberWalk_ens_canon E good region visit grown opened candidate chosen (met budget run)
    have debt := (global_prefix_debt physical
      chosen (met budget run) counts.canon kept state.rep.table.2.1 fresh cand).2
    unfold Pid
    rw [← show factors = reqCap / 24 from rfl]
    omega
  obtain ⟨xs,repr,valid⟩ := reads
  have small := state.small_le
  refine spec_mono (insert_id_of_lookup repr (by have := readsOk_length repr valid; omega)
    (state.intern hn place freshRoom)) ?_
  rintro r ⟨j,⟨out,change,atId,padded,step⟩,inserted⟩
  refine ⟨j,out,change,atId,step,⟨fun p h => List.mem_toFinset.mpr
    ((kept.trans step.pre).subset (List.mem_toFinset.mp (prior.1 h))),?_⟩,idsOf_eq repr ▸ inserted⟩
  intro p mem outside
  by_cases was : p ∈ ps
  · obtain ⟨i,slot⟩ := List.getElem?_of_mem was
    rcases physical i p slot with oldSlot | newSlot
    · exact (prior.2 p (List.mem_of_getElem? oldSlot) outside).extend extended
    · exact Or.inr (fun Tf pre met => let ⟨asked,canon⟩ := newSlot Tf pre met; ⟨ids_of_ens asked,canon⟩)
  · rcases change with rfl | ⟨_,rfl⟩
    · exact (was mem).elim
    cases List.mem_singleton.mp ((List.mem_append.mp mem).resolve_left was)
    apply Or.inr
    intro Tf pre met
    have result := memberWalk_ens_canon E good region visit grown opened candidate pre met
    exact ⟨ids_of_ens result.1,result.2⟩

/-- Use the paid input of an executed visit at a member lookup in that visit.
The budget may use a different representative choice. The insertion theorem
checks capacity before interning and preserves the physical index on a hit. -/
theorem GlobalVisitReceipt.insert {ctx : eval.context.Ctx} {Λ : QueryMust.Ledg}
    {heap W wid ps account} {v : GlobalVisitInput}
    (receipt : GlobalVisitReceipt ctx w wid entry ∅ v) (hn : WfExprs ctx.program.exprs.nodes.val)
    (state : QueryMust.MWorldL ctx.program.exprs.nodes.val Λ ctx w wid (GR w entry) W heap ps T account)
    (E : Env w Λ.A L) (good : GoodP w Λ.A entry) (region : HoldF (Region w) entry.frame)
    (grown : v.table <+: T) {budget} (chosen : T <+: budget)
    (met : ∀ t, GR w entry t → GoodMet w t) (run : GR w entry budget)
    (history : GlobalRunSlots ctx.program.exprs.nodes.val w v.definition.val v.member.val v.slots ps T)
    (kept : v.slots <+: ps) {raw} (place : PlaceRep ctx.program.exprs.nodes.val heap raw π)
    (candidate : MemberWalkSlot w v.definition.val v.member.val T π)
    (counts : PlaceCounts .query w (firstMet w budget) entry (EntryRunRec ctx w wid (GR w entry)) Λ.P Λ.A Λ.N)
    {mine : eval.query.table.IdSet} (reads : ReadsOk ps mine) :
    W.insert_id raw mine ⦃ r => ∃ j : Usize, ∃ out,
      (out = ps ∨ (π ∉ ps ∧ out = ps ++ [π])) ∧ out[j.val]? = some π ∧
      QueryMust.MStepL ctx.program.exprs.nodes.val Λ ctx w wid (GR w entry) W heap ps T r.1 heap out T .physical ∧
      OrdinaryBalance ctx w wid entry .query (GR w entry) T out ∅ ∧
      IdSetRep r.2 (if j.val ∈ idsOf mine then idsOf mine else idsOf mine ++ [j.val]) ⦄ := by
  obtain ⟨⟨_,_,_,⟨Φ,fb,ρ,defn,opened,visit⟩,_⟩,paid⟩ := receipt
  rw [← defn] at history candidate
  exact global_insert_ordinary hn state E good region visit grown opened chosen met run
    history kept place candidate counts paid grown (by simp) reads

/-- The active table pays the canonical places. A previous table can pay all
remaining inherited slots from its noncanonical parts. Their IDs need only
exist at the previous choice, and the two counts together fit the same Pid. -/
theorem inherited_choice_charge {previous active : List Key} {P N old}
    (prior : PlaceCounts kind w (firstMet w previous) entry rec P A N)
    (now : PlaceCounts kind w (firstMet w active) entry rec P A N)
    (origin : ∀ p ∈ old \ placesE now.canon,
      Ids kind w (firstMet w previous) entry rec p ∧ ¬ Canon w (firstMet w previous) 0 p p) :
    (placesE now.canon ∪ old).card ≤ Pid P A N := by
  let others := prior.joint.union prior.sup
  have sub : placesE now.canon ∪ old ⊆ placesE now.canon ∪ placesE others := by
    intro p member
    by_cases canon : p ∈ placesE now.canon
    · exact Finset.mem_union_left _ canon
    have ⟨priorId,other⟩ := origin p
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp member).resolve_left canon,canon⟩)
    apply Finset.mem_union_right
    apply (mem_placesE others).mpr
    rcases ids_cover kind w (firstMet w previous) entry rec priorId with ((hc | hs) | hm) | hr
    · exact (other hc.2).elim
    · exact Or.inr hs
    · exact Or.inl (Or.inl hm)
    · exact Or.inl (Or.inr hr)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (by
    have canonical := placesE_card now.canon
    have noncanonical := placesE_card others
    unfold Pid
    omega))

/-- Use only the global invocation's inherited slots and its executed prefix
to pay for a fresh physical operand. The lookup extends the world ledger even
when this operand lies outside the original set of eligible places. Count the union
of the old slots with the active canonical set once, independently of membership
of inherited slots in the active set of counted IDs. -/
theorem global_id_physical_prefix {nodes heap W wid old ps T0 P N U base rs ob eligible}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (ledger : WorldLedger nodes P A N U base heap W w wid ps T rs ob eligible)
    (E : Env w A L) (good : GoodP w A entry) (region : HoldF (Region w) entry.frame)
    {Φ : Frame} {l : Nat} {fb : Option Expr} (visit : VisitOrigin w entry T0 src ⟨Φ,.given l fb⟩)
    (grown : T0 <+: T) (opened : OpenGiven w ⟨Φ,.given l fb⟩)
    {budget : List Key} (chosen : T <+: budget) (met : ∀ Tf, G Tf → GoodMet w Tf) (run : G budget)
    (history : GlobalRunSlots nodes w Φ.instance.definition l old ps T)
    {raw} (place : PlaceRep nodes heap raw π) (candidate : MemberWalkSlot w Φ.instance.definition l T π)
    (counts : PlaceCounts .query w (firstMet w budget) entry rec P A N)
    {previous : List Key} (prior : PlaceCounts .query w (firstMet w previous) entry rec P A N)
    (inherited : ∀ p ∈ old.toFinset \ placesE counts.canon,
      Ids .query w (firstMet w previous) entry rec p ∧ ¬ Canon w (firstMet w previous) 0 p p)
    (room : Pid P A N + 2 ≤ Usize.max) :
    W.id raw ⦃ r => ∃ out, (out = ps ∨ (π ∉ ps ∧ out = ps ++ [π])) ∧ out[r.1.val]? = some π ∧
      WorldLedger nodes P A N U base heap r.2 w wid out T rs ob out.toFinset ∧
      Padded W r.2 (out.length - ps.length) ∧ ps <+: out ∧
      PrefixSlots G (fun Tf p => p ∈ old ∨
        Ens .query w (firstMet w Tf) entry p ∧ Canon w (firstMet w Tf) 0 p p) budget out ∧
      (∀ p ∈ out, p ∈ placesE counts.canon ∪ old.toFinset) ∧ out.length ≤ Pid P A N ∧
      (∀ Dr, StaticFits P A N U Dr base → wlR r.2 heap out T ≤ S P A N) ⦄ := by
  have physical := globalRun_physical E good region visit grown opened history
  let origin := fun Tf p => p ∈ old ∨
    Ens .query w (firstMet w Tf) entry p ∧ Canon w (firstMet w Tf) 0 p p
  have occupied : PrefixSlots G origin budget ps := by
    intro Tf pre adm x mem
    obtain ⟨i,atSlot⟩ := List.getElem?_of_mem mem
    exact (physical i x atSlot).imp List.mem_of_getElem? (fun made => made Tf (chosen.trans pre) (met Tf adm))
  let c := placesE counts.canon
  have capacity : (c ∪ old.toFinset).card ≤ Pid P A N := inherited_choice_charge prior counts inherited
  have canonPaid {p : Place} (made : Ens .query w (firstMet w budget) entry p ∧
      Canon w (firstMet w budget) 0 p p) : p ∈ c :=
    (mem_placesE counts.canon).mpr ⟨ids_of_ens made.1,made.2⟩
  have inside (p : Place) : origin budget p → p ∈ c ∪ old.toFinset :=
    fun h => h.elim (fun oldSlot => Finset.mem_union_right _ (List.mem_toFinset.mpr oldSlot))
      (fun made => Finset.mem_union_left _ (canonPaid made))
  refine spec_mono (world_id_physical_at hn hw ledger place occupied run
    (fun _ Tf pre adm => Or.inr (memberWalk_ens_canon E good region visit grown opened candidate
      (chosen.trans pre) (met Tf adm))) inside (by omega)) ?_
  rintro r ⟨out,change,atId,state,pad,pre,origins⟩
  have allocated (p : Place) (mem : p ∈ out) := inside p (origins budget (List.prefix_refl _) run p mem)
  have size := (RoomLedger.length_le_card state.rep.table.2.1 allocated).trans capacity
  exact ⟨out,change,atId,state,pad,pre,origins,allocated,size,fun Dr static =>
    ledger_load_of_place_count state.ledger hw (Dr := Dr) {static with} size⟩

/-- A global visit preserves this charge at each extending choice. An earlier
noncanonical slot stays charged at its saved choice even when its ID does not replay. -/
def VisitSlotCharge (w : World) (entry : Place) (rec : Place → ARec → Prop)
    (previous active : List Key) (p : Place) : Prop :=
  p ∈ KCanon .query w (firstMet w active) entry rec ∨
    Ids .query w (firstMet w previous) entry rec p ∧ ¬ Canon w (firstMet w previous) 0 p p

/-- An insertion in the global read set, including a miss excluded by the initial
universe. It consumes and returns the same charge for all future compatible choices.
The empty input has this charge vacuously. -/
theorem global_insert_at_prefix {nodes heap W wid old ps T0} {Λ : QueryMust.Ledg} {ctx account}
    (hn : WfExprs nodes) (state : QueryMust.MWorldL nodes Λ ctx w wid G W heap ps T account)
    (E : Env w A L) (ann : Λ.A = A) (good : GoodP w A entry) (region : HoldF (Region w) entry.frame)
    {Φ : Frame} {l : Nat} {fb : Option Expr} (visit : VisitOrigin w entry T0 src ⟨Φ,.given l fb⟩)
    (grown : T0 <+: T) (opened : OpenGiven w ⟨Φ,.given l fb⟩)
    {budget previous : List Key} (chosen : T <+: budget) (met : ∀ Tf, G Tf → GoodMet w Tf) (run : G budget)
    (history : GlobalRunSlots nodes w Φ.instance.definition l old ps T)
    {raw} (place : PlaceRep nodes heap raw π) (candidate : MemberWalkSlot w Φ.instance.definition l T π)
    (counts : PlaceCounts .query w (firstMet w budget) entry rec Λ.P A Λ.N)
    (prior : PlaceCounts .query w (firstMet w previous) entry rec Λ.P A Λ.N)
    (inherited : PrefixSlots G (VisitSlotCharge w entry rec previous) budget old)
    {mine : eval.query.table.IdSet} (reads : ReadsOk ps mine) :
    W.insert_id raw mine ⦃ r => ∃ j : Usize, ∃ out, out[j.val]? = some π ∧
      QueryMust.MStepL nodes Λ ctx w wid G W heap ps T r.1 heap out T .physical ∧
      PrefixSlots G (VisitSlotCharge w entry rec previous) budget out ∧
      IdSetRep r.2 (if j.val ∈ idsOf mine then idsOf mine else idsOf mine ++ [j.val]) ⦄ := by
  subst A
  obtain ⟨⟨rs,ob,eg,ledger,ghost⟩,size⟩ := state.physical.led
  have room := state.ok.room
  unfold S at room
  have covered (p : Place) (outside : p ∈ old.toFinset \ placesE counts.canon) := by
    obtain ⟨slot,excluded⟩ := Finset.mem_sdiff.mp outside
    exact (inherited budget (List.prefix_refl _) run p (List.mem_toFinset.mp slot)).resolve_left
      (fun canon => excluded ((mem_placesE counts.canon).mpr canon))
  obtain ⟨ids,repr,bounds⟩ := reads
  refine spec_mono (insert_id_of_lookup repr (by have := readsOk_length repr bounds; omega)
    (global_id_physical_prefix hn state.wf ledger E good region visit grown opened chosen met run
      history place candidate counts prior covered (by omega))) ?_
  rintro r ⟨j,⟨out,_,atId,next,pad,pre,origins,_,cap,_⟩,inserted⟩
  refine ⟨j,out,atId,state.paddedStep ghost next pad pre cap,?_,idsOf_eq repr ▸ inserted⟩
  intro Tf ext adm p inside
  rcases origins Tf ext adm p inside with oldSlot | made
  · exact inherited Tf ext adm p oldSlot
  · exact Or.inl ⟨ids_of_ens made.1,made.2⟩

/-- Specialize the physical transition when each inherited noncanonical slot has
a counted ID at the chosen budget. Earlier materialization reservations are retained. -/
theorem global_id_at_prefix {nodes heap W wid old ps T0 P N U base rs ob}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap)
    (ledger : WorldLedger nodes P A N U base heap W w wid ps T rs ob)
    (E : Env w A L) (good : GoodP w A entry) (region : HoldF (Region w) entry.frame)
    {Φ : Frame} {l : Nat} {fb : Option Expr} (visit : VisitOrigin w entry T0 src ⟨Φ,.given l fb⟩)
    (grown : T0 <+: T) (opened : OpenGiven w ⟨Φ,.given l fb⟩)
    {budget : List Key} (chosen : T <+: budget) (met : ∀ Tf, G Tf → GoodMet w Tf) (run : G budget)
    (history : GlobalRunSlots nodes w Φ.instance.definition l old ps T)
    {raw} (place : PlaceRep nodes heap raw π) (candidate : MemberWalkSlot w Φ.instance.definition l T π)
    (counts : PlaceCounts .query w (firstMet w budget) entry rec P A N)
    (inherited : ∀ p ∈ old.toFinset \ placesE counts.canon, Ids .query w (firstMet w budget) entry rec p)
    (room : Pid P A N + 2 ≤ Usize.max) :
    W.id raw ⦃ r => ∃ out, (out = ps ∨ (π ∉ ps ∧ out = ps ++ [π])) ∧ out[r.1.val]? = some π ∧
      WorldLedger nodes P A N {U with places := insert π U.places} base heap r.2 w wid out T rs ob ∧
      Padded W r.2 (out.length - ps.length) ∧ ps <+: out ∧
      PrefixSlots G (fun Tf p => p ∈ old ∨
        Ens .query w (firstMet w Tf) entry p ∧ Canon w (firstMet w Tf) 0 p p) budget out ∧
      (∀ p ∈ out, Ids .query w (firstMet w budget) entry rec p) ∧ out.length ≤ Pid P A N ∧
      (∀ Dr, StaticFits P A N U Dr base → wlR r.2 heap out T ≤ S P A N) ⦄ := by
  let c := placesE counts.canon
  have paid {p : Place} (mem : p ∈ c ∪ old.toFinset) : Ids .query w (firstMet w budget) entry rec p := by
    by_cases canon : p ∈ c
    · exact ((mem_placesE counts.canon).mp canon).1
    · exact inherited p (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp mem).resolve_left canon,canon⟩)
  have enlarged := ledger.extendPlaces (Finset.subset_insert π U.places)
  refine spec_mono (global_id_physical_prefix hn hw enlarged E good region visit grown opened
    chosen met run history place candidate counts counts (fun p mem =>
      ⟨inherited p mem,fun hc => (Finset.mem_sdiff.mp mem).2
        ((mem_placesE counts.canon).mpr ⟨inherited p mem,hc⟩)⟩) room) ?_
  rintro r ⟨out,change,atId,state,pad,pre,origins,allocated,size,load⟩
  refine ⟨out,change,atId,state.withSlots ?_,pad,pre,origins,fun p mem => paid (allocated p mem),size,
    fun Dr static => load Dr {static with}⟩
  intro p mem
  rcases change with rfl | ⟨_,rfl⟩
  · exact enlarged.ledger.places p mem
  · rcases List.mem_append.mp mem with prior | added
    · exact enlarged.ledger.places p prior
    · exact List.mem_singleton.mp added ▸ Finset.mem_insert_self ..

/-- The slot and the complete table after an actual translated lookup. -/
def CountedInternPost (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (W : eval.query.world.World) (w : World) (wid : Bool) (entry π : Place) (kind : RunKind)
    (rec : Place → ARec → Prop) (G : List Key → Prop) (T : List Key) (ps : List Place)
    (r : Usize × eval.query.world.World) : Prop :=
  ∃ out, (out = ps ∨ (π ∉ ps ∧ out = ps ++ [π])) ∧ out[r.1.val]? = some π ∧
    WorldRep nodes heap r.2 w wid out T ∧ Padded W r.2 (out.length - ps.length) ∧ ps <+: out ∧
    PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec) T out

/-- Before interning either an own read or a canonical endpoint, the old slots and
the candidate fit one exact count at this prefix. The translated operation preserves
the origin of every slot for future choices. -/
theorem intern_counted {ps : List Place} {nodes : List ir.program.Node}
    {heap : eval.heap.Heap} {W : eval.query.world.World} {wid : Bool} (hn : WfExprs nodes)
    (hw : WfHeap nodes heap) (world : WorldRep nodes heap W w wid ps T)
    {p : eval.outcome.Place} (place : PlaceRep nodes heap p π)
    (slots : PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec) T ps)
    (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf)
    (run : G T) (origin : π ∉ ps → InternOrigin kind w entry G T rec π)
    {P : Program} {N : Nat} (counts : PlaceCounts kind w (firstMet w T) entry rec P A N)
    (room : Pid P A N + 2 ≤ Usize.max) :
    eval.query.world.World.id W p ⦃ CountedInternPost nodes heap W w wid entry π kind rec G T ps ⦄ :=
  world_id_prefix_spec hn hw world place slots run (fun fresh _ pre run =>
    (origin fresh).counted E met pre run) (s := countedIds counts)
    (fun _ h => (mem_placesE _).mpr h) (by
      have bound := placesE_card (places_fit _ _ _ _ _ counts)
      exact (Nat.add_le_add_right bound 2).trans room)

/-- The physical ledger retains swap costs. It places no membership
condition on hypothetical records of an unfinished canonical slot. -/
def PhysicalLedger (nodes : List ir.program.Node) (Λ : QueryMust.Ledg) (w : World) (wid : Bool)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (T : List Key) : Prop :=
  ∃ rs ob eg, WorldLedger nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB heap W w wid ps T rs ob ps.toFinset Set.univ ∧
    GhostInv nodes Λ.SD w heap W ps rs eg (fun _ => False)

theorem physicalLedger_of_step {nodes Λ ctx wid W heap ps}
    (state : QueryMust.MWorldL nodes Λ ctx w wid G W heap ps T .physical) :
    PhysicalLedger nodes Λ w wid W heap ps T := by
  obtain ⟨⟨rs,ob,eg,h,ghost⟩,-⟩ := state.led
  refine ⟨rs,ob,eg,⟨h.rep,{h.ledger with},?_,h.fams⟩,ghost⟩
  intro i c decided different
  obtain ⟨v,ks,p,swaps,rep,slot,cover⟩ := h.mat i c decided different
  exact ⟨v,ks,p,swaps,rep,slot,fun a exactRecord reach =>
    ⟨(cover a exactRecord reach).1,fun p _ => Set.mem_univ p⟩⟩

/-- Exact operations available on the returned physical vector. A miss needs
an origin for its candidate only. Neither operation asks for a future table. -/
structure AllocationReady (ctx : eval.context.Ctx) (Λ : QueryMust.Ledg) (w : World) (wid : Bool)
    (entry : Place) (kind : RunKind) (G : List Key → Prop) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (T : List Key) : Prop where
  held : PhysicalLedger ctx.program.exprs.nodes.val Λ w wid W heap ps T
  slots : PrefixSlots G (fun t => Ids kind w (firstMet w t) entry (EntryRunRec ctx w wid G)) T ps
  lookup : ∀ p π, PlaceRep ctx.program.exprs.nodes.val heap p π →
    (π ∉ ps → InternOrigin kind w entry G T (EntryRunRec ctx w wid G) π) →
    W.id p ⦃ CountedInternPost ctx.program.exprs.nodes.val heap W w wid entry π kind
      (EntryRunRec ctx w wid G) G T ps ⦄
  inverse : ∀ (id c : Usize) v src, W.canon.val[id.val]? = some (some c) →
    W.finished.val[id.val]? = some false → W.finished.val[c.val]? = some true →
    W.swaps.val[id.val]? = some v → ps[id.val]? = some src → PrefixEns kind w entry G T src →
    W.materialize heap id c ⦃ q => MaterialRun Λ.P Λ.A Λ.N (Pid Λ.P Λ.A Λ.N) W heap id c q ∧ ∃ out a rs ob, ps <+: out ∧
      WorldLedger ctx.program.exprs.nodes.val Λ.P Λ.A Λ.N Λ.U Λ.heapB q.2 q.1 w wid out T rs ob out.toFinset Set.univ ∧
      EntryRunRec ctx w wid G src a ∧ FinRec ctx.program.exprs.nodes.val q.1 q.2 out src a ∧
      out.toFinset = ps.toFinset ∪ (a.families ++ a.reads).toFinset ∧
      PrefixSlots G (fun t => Ids kind w (firstMet w t) entry (EntryRunRec ctx w wid G)) T out ⦄

theorem allocation_ready {ctx : eval.context.Ctx} {Λ : QueryMust.Ledg} {wid W heap ps}
    (state : QueryMust.MWorld ctx.program.exprs.nodes.val ctx w wid G W heap ps T)
    (ok : QueryMust.LedgOk Λ)
    (held : PhysicalLedger ctx.program.exprs.nodes.val Λ w wid W heap ps T)
    (balance : OrdinaryBalance ctx w wid entry kind G T ps ∅)
    (wf : WfExprs ctx.program.exprs.nodes.val) (E : Env w Λ.A L)
    (met : ∀ t, G t → GoodMet w t) (good : GoodP w Λ.A entry) (region : HoldF (Region w) entry.frame)
    (counts : PlaceCounts kind w (firstMet w T) entry (EntryRunRec ctx w wid G) Λ.P Λ.A Λ.N)
    (images : PlaceCounts kind w (firstMet w T) entry (ChargeableRecord w Λ.A) Λ.P Λ.A Λ.N) :
    AllocationReady ctx Λ w wid entry kind G W heap ps T := by
  have slots := balance.prefixSlots E met good region
  refine ⟨held,slots,?_,?_⟩
  · intro p π place origin
    have room := ok.walkRoom
    exact intern_counted wf state.wf state.rep place slots E met state.run origin counts
      (by unfold S at room; omega)
  · intro id c v src decided pending finished swaps slot source
    obtain ⟨rs,ob,eg,ledger,ghost⟩ := held
    refine spec_mono (materialize_entry_origins E ok.h64 ok.fits wf
      state.wf state.small ledger state.hctx state.run slots images decided pending finished swaps
      slot source ok.walkRoom) ?_
    rintro q ⟨work,out,a,pre,result⟩
    exact ⟨work,out,a,rs,ob,pre,result⟩

/-- Forget only the restriction to this invocation's table extensions.
Every allocating turn retains its own table and executed advance. -/
theorem ensureProduction_of_subrun {nodes ctx wid old out final id}
    {H : List Key → Prop}
    (prod : EnsureProduction nodes ctx w wid G old out T final id src)
    (sub : ∀ t, G t → H t) :
    EnsureProduction nodes ctx w wid H old out T final id src := by
  obtain ⟨start,added,slot,intern,turns⟩ := prod
  refine ⟨start,added,slot,intern,?_⟩
  induction turns with
  | startAt => exact .startAt
  | advance previous atId context input exec output kept ext run frame produced ih =>
    exact .advance ih atId context input exec output kept ext (sub _ run) frame produced

/-- A suspended walk returns its actual vector. Settle the attempt against
its inherited receipts and current choice before entering ensure. The next
attempt inherits the receipts of every allocating turn, including misses
omitted from the eventual compressed result. -/
theorem globLedgerRun_prefix {Λ : QueryMust.Ledg} {ctx : eval.context.Ctx}
    {wid : Bool} (E : Env w Λ.A L) (good : GoodP w Λ.A entry) (region : HoldF (Region w) entry.frame)
    (met : ∀ Tf, GR w entry Tf → GoodMet w Tf)
    (wf : WfExprs ctx.program.exprs.nodes.val)
    (counts : VisitCounts ctx w wid entry Λ.P Λ.A Λ.N)
    (images : ∀ t, GR w entry t → PlaceCounts .query w (firstMet w t) entry
      (ChargeableRecord w Λ.A) Λ.P Λ.A Λ.N)
    (schedule : SlotSchedule Λ.U .query w entry (GR w entry) (ChargeableRecord w Λ.A))
    (base : GlobLedgerRun ctx.program.exprs.nodes.val Λ ctx w wid entry) :
    GlobLedgerPrefix ctx.program.exprs.nodes.val Λ ctx w Λ.A wid entry := by
  intro G Ask W heap ps T d l Dd m gr origin gm state paid defn member gc ens ask
  let held := fun t out => OrdinaryBalance ctx w wid entry .query (GR w entry) t out ∅
  obtain ⟨Φ,fb,ρ,eq,opened,src⟩ := origin
  have ordinary : ∀ {t out}, G t → AttemptSlots held w d.val l.val t out → held t out := by
    intro t out valid attempt
    obtain ⟨prior,kept,⟨old,pre,inherited⟩,allocation⟩ := attempt
    apply OrdinaryBalance.globalSlots inherited pre kept
    intro i p atId
    rcases allocation i p atId with was | ⟨_,physical,_⟩
    · exact .inl was
    exact .inr (fun u ext ok =>
      memberWalk_ens_canon E good region src (gr t valid).2 opened (eq.symm ▸ physical) ext ok)
  let recs := EntryRunRec ctx w wid (GR w entry)
  have inside {t out} (run : GR w entry t)
      (slots : PrefixSlots (GR w entry) (fun u => Ids .query w (firstMet w u) entry recs) t out) :
      ∀ p ∈ out, p ∈ Λ.U.slots t := fun p mem =>
    (schedule.1 _ _).mpr ⟨t,List.prefix_refl _,run,fun u pre ok => chargeable_slot E (slots u pre ok p mem)⟩
  have resume : ResumeGlobal held ctx.program.exprs.nodes.val Λ ctx w wid G Ask d.val l.val := by
    intro V h out t q σ before attempt place need unfin asked
    have balance := ordinary before.run attempt
    obtain ⟨run,grown⟩ := gr _ before.run
    have current : QueryMust.MWorld ctx.program.exprs.nodes.val ctx w wid (GR w entry) V h out t :=
      {before.toMWorld with run := run}
    have ready := allocation_ready current before.ok (physicalLedger_of_step before)
      balance wf E met good region (counts _ run) (images _ run)
    have caller := suspensionCaller E good region src grown opened (π := σ) (eq.symm ▸ need)
    refine spec_mono (QueryMust.ensure_runL (ens σ need.demand)
      before (fun u pre _ p mem => Λ.U.slotsMono t u pre (inside run ready.slots p mem))
      place ⟨asked,fun _ => caller⟩) ?_
    rintro r ⟨after,final,step,trace,_,id,finished⟩
    refine ⟨after,final,step,trace,?_,id,finished⟩
    exact OrdinaryBalance.ensure balance
      (ensureProduction_of_subrun (before.hctx ▸ step.allocations) (fun _ valid => (gr _ valid).1))
      caller step.tpre run step.pre E met good region
  refine spec_mono (base held G Ask W heap ps T d l Dd m gr ⟨Φ,fb,ρ,eq,opened,src⟩ gm state.physical
    paid defn member gc ⟨paid,resume⟩ ask) ?_
  rintro r ⟨ps',T',step,last,produced,physical,P,Es,rep,edges,slots,first,reads,bases,roots,size,-⟩
  have returned := OrdinaryBalance.prefixSlots (ordinary step.state.run last) E met good region
  refine ⟨ps',T',step,inside (gr _ step.state.run).1 returned,produced,physical,P,Es,rep,edges,slots,first,reads,bases,roots,size,?_⟩
  intro Tf ext run
  have count := (counts Tf run).canon
  have cover : ∀ x ∈ P, ∃ π ∈ placesE count, ps'[x]? = some π := by
    intro x hx
    obtain ⟨π,_,_,atSlot,_⟩ := slots x hx
    refine ⟨π,(mem_placesE count).mpr ?_,atSlot⟩
    have fromRead : π ∈ KCanon .query w (firstMet w Tf) entry recs := by
      obtain ⟨q,atQ,paid⟩ := global_prefix_source (rec := recs) E src step.tpre good region met opened
        edges slots (fun τ h => eq.symm ▸ (reads τ).mpr h) hx
      cases Option.some.inj (atSlot.symm.trans (atQ _ (List.prefix_refl _)))
      exact paid Tf ext run
    rcases physical x π atSlot with inherited | direct
    · exact fromRead
    · obtain ⟨ens,can⟩ := direct Tf ext (met _ run)
      exact ⟨ids_of_ens ens,can⟩
  exact ⟨recs,placesE count,fun _ => mem_placesE count,ids_length_le step.state.rep.table.2.1 rep.1.2.1 cover,placesE_card count,cover⟩

/-- Preserve the exact slot origins through the walk's read-set insertion. Both
the place table and the read set have room before either operation is evaluated. -/
theorem insert_counted {ps : List Place} {nodes : List ir.program.Node}
    {heap : eval.heap.Heap} {W : eval.query.world.World} {wid : Bool} (hn : WfExprs nodes)
    (hw : WfHeap nodes heap) (world : WorldRep nodes heap W w wid ps T)
    {p : eval.outcome.Place} (place : PlaceRep nodes heap p π)
    (slots : PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec) T ps)
    (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf) (run : G T)
    (origin : π ∉ ps → InternOrigin kind w entry G T rec π) {P : Program} {N : Nat}
    (counts : PlaceCounts kind w (firstMet w T) entry rec P A N) (room : Pid P A N + 2 ≤ Usize.max)
    {mine : eval.query.table.IdSet} (reads : ReadsOk ps mine) :
    eval.query.world.World.insert_id W p mine ⦃ r => ∃ j : Usize,
      CountedInternPost nodes heap W w wid entry π kind rec G T ps (j,r.1) ∧
      IdSetRep r.2 (if j.val ∈ idsOf mine then idsOf mine else idsOf mine ++ [j.val]) ⦄ := by
  obtain ⟨xs,repr,valid⟩ := reads
  rw [idsOf_eq repr]
  have fit := places_fit _ _ _ _ _ counts
  have cap := (RoomLedger.length_le_card world.table.2.1 (s := placesE fit) (fun τ mem =>
    (mem_placesE fit).mpr (slots T (List.prefix_refl _) run τ mem))).trans (placesE_card fit)
  exact insert_id_of_lookup repr (by have bound := readsOk_length repr valid; omega)
    (intern_counted hn hw world place slots E met run origin counts room)

/-- The actual size producer builds its frame and inserts the unit's place in the
walk's set. The size's origin is obtained from the physically traversed instance.
The unrelated frame allocation needs only its ordinary heap bound. -/
theorem insert_walk_size {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {wid : Bool} {ps : List Place} (hn : WfExprs nodes)
    (ctx : WCtx nodes W.ctx w) (hw : WfHeap nodes heap) (world : WorldRep nodes heap W w wid ps T)
    {i m u : Usize} {I : Instance} (instanceRep : InstanceRep nodes heap i.val I)
    {ml ul : Nat} (hm : NatRep m ml) (hu : NatRep u ul)
    (expr : ∃ j, ExprRep nodes j (.sizeOf ml ul))
    (slots : PrefixSlots G (fun Tf => Ids .query w (firstMet w Tf) entry rec) T ps)
    (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf) (run : G T)
    (good : GoodP w A entry) (region : HoldF (Region w) entry.frame)
    {Φ : Frame} {l : Nat} {fb : Option Expr} {T0 : List Key}
    (visit : VisitOrigin w entry T0 src ⟨Φ,.given l fb⟩) (grown : T0 <+: T)
    (opened : OpenGiven w ⟨Φ,.given l fb⟩) {units : List (Usize × Usize × Usize)}
    (unitsOf : units.map RoomUnit.vals3 = if NUGate w.ctx.prog w.ctx.ann Φ.instance.definition l
      then Hnf.nameableUnits w.ctx.prog w.ctx.ann Φ.instance.definition l else [])
    (instanceAt : WalkInst w I) (roots : RootsFirst w T I.path) {sd : Usize}
    (site : w.ctx.evidence.site (zeroToOne I.path) = some sd.val)
    (size : SiteSize I sd units ⟨I.sizeFrame,.sizeOf ml ul⟩)
    {P : Program} {N : Nat} (counts : PlaceCounts .query w (firstMet w T) entry rec P A N)
    (h64 : Usize.max = 2 ^ 64 - 1) (planned : P.queryRoom A N ≤ roomCap)
    (heapRoom : heap.cells.val.length + 2 ≤ Usize.max)
    {mine : eval.query.table.IdSet} (reads : ReadsOk ps mine) :
    eval.query.world.World.insert_size W heap i m u mine ⦃ r => HeapStep nodes heap r.2.1 ∧
      ∃ j : Usize, CountedInternPost nodes r.2.1 W w wid entry ⟨I.sizeFrame,.sizeOf ml ul⟩
        .query rec G T ps (j,r.1) ∧
        IdSetRep r.2.2 (if j.val ∈ idsOf mine then idsOf mine else idsOf mine ++ [j.val]) ⦄ := by
  have room : Pid P A N + 2 ≤ Usize.max := by
    have bound := (S_rooms h64 planned).1
    unfold S at bound
    omega
  have raw := prefixEns_walk E met good region visit grown opened unitsOf instanceAt roots (.size site size)
  unfold eval.query.world.World.insert_size
  obtain ⟨frame,heap1,built,heapStep,frameRep⟩ := make_frame_step (o := none) (ol := none)
    hn hw heapRoom instanceRep trivial
  rw [built,bind_ok]
  have exprIn : ∃ j, ExprRep W.ctx.program.exprs.nodes.val j (.sizeOf ml ul) := by
    rw [← ctx.nodes]
    exact expr
  refine spec_bind (TableSpec.size_of_expr_rep ctx.agree.tables hm hu exprIn) ?_
  intro node nodeRep
  rw [← ctx.nodes] at nodeRep
  have place : PlaceRep nodes heap1 {frame := frame,expr := node} ⟨I.sizeFrame,.sizeOf ml ul⟩ :=
    ⟨frameRep,nodeRep⟩
  refine spec_bind (insert_counted hn heapStep.2.1 (worldRep_mono heapStep.1 world) place slots E met run
    (fun _ => .ensure raw) counts room reads) ?_
  rintro ⟨W',mine'⟩ result
  exact (spec_ok _).mpr ⟨heapStep,result⟩

/-- The outstanding parent pays every walk operand below its suspended cursor
at one budget. Ancestor slots and any number of new walk slots count jointly,
before a fresh lookup or a subsequent selection. -/
theorem suspended_walk_slots {input prior : List Place} {id : Usize} {initial budget : List Key}
    {cur : Place} {s n : Nat} (trace : CanonPrefix w initial input id src T prior s cur)
    (first : FirstRoot (Place.path cur) s n) (pre : T <+: budget)
    (source : PrefixEns kind w entry G budget src) (E : Env w A L)
    (met : ∀ Tf, G Tf → GoodMet w Tf) (region : HoldF (Region w) src.frame)
    {old current : List Place}
    (slots : PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec) budget old)
    (origins : ∀ p ∈ current, p ∈ old ∨ WalkDem w (ToRoot ((Place.path cur).take n)) p) :
    PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec) budget current := by
  intro Tf ext run p inside
  rcases origins p inside with before | walk
  · exact slots Tf ext run p before
  · exact ids_of_ens (ens_of_root (source Tf ext run)
      (state_good E (met Tf run) (firstMet_choice E (goodMet_roots (met Tf run)))
        (loop_prefix (pre.trans ext) trace.loop) region first).2.2.2 walk)

/-- The places above a waiting frame, after arbitrarily many concrete nested
turns, draw on that same walk allowance. No final representative is needed. -/
theorem nested_stack_counted {input prior : List Place} {id : Usize} {initial budget : List Key}
    {cur : Place} {s n : Nat} (trace : CanonPrefix w initial input id src T prior s cur)
    (first : FirstRoot (Place.path cur) s n) (pre : T <+: budget)
    (source : PrefixEns kind w entry G budget src) (E : Env w A L)
    (met : ∀ Tf, G Tf → GoodMet w Tf) (region : HoldF (Region w) src.frame)
    {a b : ClassStack} (guard : a.guarded w (some id) (some ((Place.path cur).take n)))
    (steps : ClassInterval w (some id) a b)
    (slots : PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec) budget a.places)
    {outstanding : List Place}
    (located : ∀ p ∈ outstanding, ∃ i : Usize, [id,i].Sublist b.stack ∧ b.places[i.val]? = some p) :
    PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec) budget (a.places ++ outstanding) := by
  apply suspended_walk_slots trace first pre source E met region slots
  intro p mem
  rcases List.mem_append.mp mem with old | child
  · exact .inl old
  obtain ⟨i,above,stored⟩ := located p child
  obtain ⟨π,slot,_,_,origin⟩ := (steps.stable E guard).2.1 i above
  cases Option.some.inj (stored.symm.trans slot)
  exact .inr (origin _ rfl).1

/-- Old slots and every outstanding operand of a live frame belong to the
same exact count at its saved budget. The ensure loop supplies the frame,
the walk origin, and the intervening control steps. -/
theorem pending_class_counted {start now : ClassStack} {frames : List WaitingClass}
    (history : ClassHistory w start now frames) {frame : WaitingClass} (inside : frame ∈ frames)
    (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf)
    (source : ∀ p, frame.saved.places[frame.parent.val]? = some p →
      PrefixEns kind w entry G (ins w frame.saved.table frame.root) p ∧ HoldF (Region w) p.frame)
    (slots : PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec)
      (ins w frame.saved.table frame.root) frame.saved.places)
    {outstanding : List Place}
    (located : ∀ p ∈ outstanding, ∃ i : Usize, [frame.parent,i].Sublist now.stack ∧ now.places[i.val]? = some p) :
    PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec)
      (ins w now.table frame.root) (frame.saved.places ++ outstanding) := by
  obtain ⟨_,guard,steps⟩ := history.pending inside
  obtain ⟨initial,input,raw,cur,s,n,before,nodes,wid,W,heap,q,need,trace,grown,first,root,wait⟩ :=
    history.origin inside
  obtain ⟨ens,region⟩ := source _ (getElem?_of_prefix grown trace.slots.2)
  have fixed := (steps.stable E guard).1
  rw [fixed]
  exact nested_stack_counted trace first (ins_prefix ..) ens E met region
    (root ▸ guard) steps slots located

/-- A fresh recall while processing a class walk, including a walk nested
under a different stack operand. Its candidate and all slots added by walk
operands use the same parent and count as the table present at suspension. -/
theorem suspended_walk_recall {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {wid : Bool} {ps : List Place} {id : Usize}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (world : WorldRep nodes heap W w wid ps T)
    {p : eval.outcome.Place} (place : PlaceRep nodes heap p τ) (fresh : τ ∉ ps)
    (pending : ps[id.val]? = some src) {initial input prior cur s n}
    (trace : CanonPrefix w initial input id src T prior s cur)
    (first : FirstRoot (Place.path cur) s n) (demand : WalkDem w (ToRoot ((Place.path cur).take n)) τ)
    (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf) (region : HoldF (Region w) src.frame)
    {budget : List Key} (pre : T <+: budget) (run : G budget) (source : PrefixEns kind w entry G budget src)
    {saved : List Place}
    (old : PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec) budget saved)
    (since : ∀ p ∈ ps, p ∈ saved ∨ WalkDem w (ToRoot ((Place.path cur).take n)) p)
    {P : Program} {N : Nat} (counts : PlaceCounts kind w (firstMet w budget) entry rec P A N)
    (room : Pid P A N + 2 ≤ Usize.max) :
    eval.query.world.World.recall W heap p ⦃ r => r.1 = .Err p ∧ r.2.2 = heap ∧
      WorldRep nodes heap r.2.1 w wid (ps ++ [τ]) T ∧ (ps ++ [τ])[id.val]? = some src ∧
      r.2.1.finished.val[ps.length]? = some false ∧ r.2.1.canon.val[ps.length]? = some none ∧
      PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec) budget (ps ++ [τ]) ⦄ := by
  have paid := suspended_walk_slots trace first pre source E met region old since
  have allSlots := suspended_walk_slots (current := ps ++ [τ]) trace first pre source E met region old (by
    intro x hit
    rcases List.mem_append.mp hit with prev | added
    · exact since x prev
    · exact List.mem_singleton.mp added ▸ Or.inr demand)
  have fit := places_fit _ _ _ _ _ counts
  have count := placesE_card fit
  unfold eval.query.world.World.recall
  step with world_id_slots_at hn hw world place paid run (fun _ Tf ext g => allSlots Tf ext g τ (by simp)) (s := placesE fit) (fun _ h => (mem_placesE fit).mpr h) (by omega) as
    ⟨j,W1,out,change,atId,rep,pad,pre,slots⟩
  rcases change with rfl | ⟨_,rfl⟩
  · exact (fresh (List.mem_of_getElem? atId)).elim
  have flags := fresh_id_flags world fresh atId (by simpa using pad)
  rw [(HeapSpec.vec_index_usize_eq_ok_iff _ _ _).mpr flags.2.1,bind_ok]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [(HeapSpec.vec_index_usize_eq_ok_iff _ _ _).mpr flags.2.2,bind_ok,spec_ok]
  exact ⟨rfl,rfl,rep,getElem?_of_prefix pre pending,flags.1 ▸ flags.2.1,flags.1 ▸ flags.2.2,slots⟩

/-- The first class walk can need a new record before selecting the pending operand's
representative. Charge the actual recall at the reserved table, while the machine
still has its initial table. The translated operation returns the missing operand,
keeps the original id, and leaves both slots paid at every extension of the reservation. -/
theorem recall_first_root {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {wid : Bool} {ps : List Place} {id : Usize}
    (hn : WfExprs nodes) (hw : WfHeap nodes heap) (world : WorldRep nodes heap W w wid ps T)
    {p : eval.outcome.Place} (place : PlaceRep nodes heap p τ) (fresh : τ ∉ ps)
    (pending : ps[id.val]? = some src) {n : Nat} (first : FirstRoot (Place.path src) 0 n)
    (demand : WalkDem w (ToRoot ((Place.path src).take n)) τ)
    (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf) (region : HoldF (Region w) src.frame)
    (budget : List Key) (chosen : budget = ins w T ((Place.path src).take n))
    (run : G budget) (source : PrefixEns kind w entry G budget src)
    (old : PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec) budget ps)
    {P : Program} {N : Nat} (counts : PlaceCounts kind w (firstMet w budget) entry rec P A N)
    (room : Pid P A N + 2 ≤ Usize.max) :
    eval.query.world.World.recall W heap p ⦃ r => r.1 = .Err p ∧ r.2.2 = heap ∧
      WorldRep nodes heap r.2.1 w wid (ps ++ [τ]) T ∧ (ps ++ [τ])[id.val]? = some src ∧
      r.2.1.finished.val[ps.length]? = some false ∧ r.2.1.canon.val[ps.length]? = some none ∧
      PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec) budget (ps ++ [τ]) ⦄ := by
  subst budget
  exact suspended_walk_recall hn hw world place fresh pending (.start pending) first demand E met region
    (ins_prefix ..) run source old (fun _ mem => .inl mem) counts room

/-- Compose ensure's initial lookup with the first fresh recall on its pending root.
The second lookup sees the unchanged class table and the actual slots of the first.
Neither capacity proof uses a completed canonicalization. -/
theorem pending_first_recall {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {wid : Bool} {ps : List Place} (hn : WfExprs nodes)
    (hw : WfHeap nodes heap) (world : WorldRep nodes heap W w wid ps T)
    {p : eval.outcome.Place} (place : PlaceRep nodes heap p src) {n : Nat}
    (first : FirstRoot (Place.path src) 0 n) (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf)
    (region : HoldF (Region w) src.frame)
    (budget : List Key) (chosen : budget = ins w T ((Place.path src).take n)) (run : G budget)
    (source : PrefixEns kind w entry G budget src)
    (old : PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec) budget ps)
    {P : Program} {N : Nat} (counts : PlaceCounts kind w (firstMet w budget) entry rec P A N)
    (room : Pid P A N + 2 ≤ Usize.max) :
    eval.query.world.World.id W p ⦃ r => ∃ out, (out = ps ∨ (src ∉ ps ∧ out = ps ++ [src])) ∧
      WorldRep nodes heap r.2 w wid out T ∧ CanonPrefix w T out r.1 src T out 0 src ∧
      ∀ {W1 heap1 q need}, WfHeap nodes heap1 → WorldRep nodes heap1 W1 w wid out T →
        PlaceRep nodes heap1 q need → need ∉ out → WalkDem w (ToRoot ((Place.path src).take n)) need →
        eval.query.world.World.recall W1 heap1 q ⦃ v => v.1 = .Err q ∧ v.2.2 = heap1 ∧
          WorldRep nodes heap1 v.2.1 w wid (out ++ [need]) T ∧ (out ++ [need])[r.1.val]? = some src ∧
          v.2.1.finished.val[out.length]? = some false ∧ v.2.1.canon.val[out.length]? = some none ∧
          PrefixSlots G (fun Tf => Ids kind w (firstMet w Tf) entry rec) budget (out ++ [need]) ⦄ ⦄ := by
  subst budget
  have fit := places_fit _ _ _ _ _ counts
  have count := placesE_card fit
  refine spec_mono (world_id_pending_spec hn hw world place (.root first) old run
    (fun _ Tf ext g => ids_of_ens (source Tf ext g)) (paid := placesE fit)
    (fun _ h => (mem_placesE fit).mpr h) (by omega)) ?_
  rintro r ⟨out,change,start,rep,_,_,_,selection,_⟩
  refine ⟨out,change,rep,start,?_⟩
  intro W1 heap1 q need wf state operand fresh walk
  exact recall_first_root hn wf state operand fresh start.slots.2 first walk E met region _ rfl run
    source (selection start first) counts room

/-- Count each matching unit at the actual site loop index and carry earlier slots and reads forward. -/
theorem site_sizes_counted {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {wid : Bool} {ps : List Place} (hn : WfExprs nodes)
    (ctx : WCtx nodes W.ctx w) (hw : WfHeap nodes heap) (world : WorldRep nodes heap W w wid ps T)
    {i : Usize} {I : Instance} (instanceRep : InstanceRep nodes heap i.val I)
    (slots : PrefixSlots G (fun Tf => Ids .query w (firstMet w Tf) entry rec) T ps)
    (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf) (run : G T)
    (good : GoodP w A entry) (region : HoldF (Region w) entry.frame)
    {Φ : Frame} {l : Nat} {fb : Option Expr} {T0 : List Key}
    (visit : VisitOrigin w entry T0 src ⟨Φ,.given l fb⟩) (grown : T0 <+: T)
    (opened : OpenGiven w ⟨Φ,.given l fb⟩) (units : Slice (Usize × Usize × Usize))
    (unitsOf : units.val.map RoomUnit.vals3 = if NUGate w.ctx.prog w.ctx.ann Φ.instance.definition l
      then Hnf.nameableUnits w.ctx.prog w.ctx.ann Φ.instance.definition l else [])
    (instanceAt : WalkInst w I) (roots : RootsFirst w T I.path) {sd : Usize}
    (site : w.ctx.evidence.site (zeroToOne I.path) = some sd.val)
    (typed : UnitsOk nodes sd units.val)
    {P : Program} {N : Nat} (counts : PlaceCounts .query w (firstMet w T) entry rec P A N)
    (h64 : Usize.max = 2 ^ 64 - 1) (planned : P.queryRoom A N ≤ roomCap)
    (heapRoom : heap.cells.val.length + QueryCanon.kidsSum heap heap.cells.val.length + 2 * units.val.length + 2 ≤ Usize.max)
    {mine : eval.query.table.IdSet} (reads : ReadsOk ps mine) :
    eval.query.world.World.site_sizes W heap i sd units mine ⦃ r => ∃ out,
      Stp nodes w wid T W heap ps r.1 r.2.1 out ∧
      HeapGrow nodes (2 * units.val.length) heap r.2.1 ∧
      PrefixSlots G (fun Tf => Ids .query w (firstMet w Tf) entry rec) T out ∧ ReadsOk out r.2.2 ∧
      ∀ τ, Holds out r.2.2 τ ↔ Holds ps mine τ ∨ SiteSize I sd units.val τ ⦄ := by
  let Q := fun k (W' : eval.query.world.World) (heap' : eval.heap.Heap) mine' =>
    ∃ out, Stp nodes w wid T W heap ps W' heap' out ∧ HeapGrow nodes (2*k) heap heap' ∧
      PrefixSlots G (fun Tf => Ids .query w (firstMet w Tf) entry rec) T out ∧ ReadsOk out mine' ∧
      ∀ τ, Holds out mine' τ ↔ Holds ps mine τ ∨ SiteSize I sd (units.val.take k) τ
  suffices runSite : eval.query.world.World.site_sizes W heap i sd units mine ⦃ r =>
      Q units.val.length r.1 r.2.1 r.2.2 ⦄ by simpa [Q] using runSite
  apply site_sizes_fold i sd units Q
  · exact ⟨ps,Stp.refl hw world,HeapGrow.refl hw _,slots,reads,by simp [SiteSize]⟩
  · rintro k m u W' heap' mine' hx ⟨out,step,grow,old,valid,held⟩
    obtain ⟨hm,hu,expr⟩ := typed _ (List.mem_of_getElem? hx) rfl
    have budget := grow.2.2
    have within := (List.getElem?_eq_some_iff.mp hx).1
    refine spec_mono (insert_walk_size hn (step.ctx ▸ ctx) step.wf step.rep
      (gv_instanceRep_ext step.ext instanceRep) (m := m) (u := u) ⟨rfl,hm⟩ ⟨rfl,hu⟩ expr
      old E met run good region visit grown opened unitsOf instanceAt roots site
      ⟨(sd,m,u),List.mem_of_getElem? hx,rfl,rfl⟩ counts h64 planned (by omega) valid) ?_
    rintro ⟨W2,heap2,mine2⟩ ⟨hg,j,⟨out2,_,atId,rep,pad,pre,newSlots⟩,inserted⟩
    dsimp only at hg pad atId rep inserted newSlots
    have move : Stp nodes w wid T W' heap' out W2 heap2 out2 := by
      obtain ⟨_,_,_,_,_,_,eq,_⟩ := id pad
      subst W2
      exact ⟨hg.1,hg.2.1,rfl,keepsR_padded pad,rfl,rfl,pre,rep⟩
    have mem (x : Nat) : x ∈ idsOf mine2 ↔ x ∈ idsOf mine' ∨ x = j.val := by
      rw [idsOf_eq inserted]
      split
      · rename_i h
        exact (or_iff_left_of_imp (fun e => e ▸ h)).symm
      · simp
    have reads2 : ReadsOk out2 mine2 := by
      obtain ⟨xs,hr,bounds⟩ := valid
      refine ⟨_,inserted,fun x member => ?_⟩
      rcases (mem x).mp (idsOf_eq inserted ▸ member) with h | rfl
      · exact lt_of_lt_of_le (bounds x (idsOf_eq hr ▸ h)) pre.length_le
      · exact (List.getElem?_eq_some_iff.mp atId).1
    refine ⟨out2,step.trans move,(grow.trans hg).mono (by omega),newSlots,reads2,fun τ => ?_⟩
    dsimp only
    rw [holds_insert mem atId,holds_iff pre valid,held,List.take_add_one,hx]
    simp [SiteSize,or_assoc]
  · rintro k a m u W' heap' mine' hx diff ⟨out,step,grow,old,valid,held⟩
    refine ⟨out,step,grow.mono (by omega),old,valid,fun τ => ?_⟩
    rw [held,List.take_add_one,hx]
    simp [SiteSize,diff]

end Lemma.Link.QueryTop
