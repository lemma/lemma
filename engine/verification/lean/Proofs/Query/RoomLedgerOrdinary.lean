module
public import Proofs.Query.CloseTrace
public import Proofs.Query.RoomLedgerEntryRecords
public import Proofs.Query.RoomCountUnivEns
public import Proofs.Query.RoomCountCntCanon
public import Proofs.Query.RoomLedgerGlobalAlloc

/-! Accounting for physical IDs returned by ordinary ensures and records. -/

@[expose] public section

open Classical Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Ir.Ren
  Lemma.Link.RoomCount Lemma.Link.QueryWorld Lemma.Link.QueryClose Lemma.Link.RoomLedger
  Lemma.Ir.FramesSitedProof

variable {kind : RunKind} {w : World} {entry src π τ : Place} {T : List Key}
  {A : Annotations} {L : Limits} {G : List Key → Prop} {rec : Place → ARec → Prop}

theorem PrefixEns.atEntry : PrefixEns kind w entry G T entry := fun _ _ _ => ens_entry

theorem PrefixEns.extend (source : PrefixEns kind w entry G T src) {T' : List Key}
    (pre : T <+: T') : PrefixEns kind w entry G T' src :=
  fun Tf ext => source Tf (pre.trans ext)

/-- A completed canonicalization selects the same endpoint at every extending table,
even if that table now chooses representatives for other classes. -/
theorem prefix_canon (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf)
    (region : HoldF (Region w) src.frame) (done : Done w T src π) :
    ∀ Tf, T <+: Tf → G Tf → Canon w (firstMet w Tf) 0 src π :=
  fun Tf pre run => done_canon E (met Tf run) (firstMet_choice E (goodMet_roots (met Tf run)))
    region (done_prefix pre done)

/-- This condition on a computed source proves coverage of its ordinary step reads.
It uses only the chosen representatives and the actual counted ensure relation. -/
def CountedSource (kind : RunKind) (w : World) (entry : Place) (ch : Key → Key) (π : Place) : Prop :=
  ∃ src, Ens kind w ch entry src ∧ Canon w ch 0 src π

theorem PrefixEns.computed (source : PrefixEns kind w entry G T src) (E : Env w A L)
    (met : ∀ Tf, G Tf → GoodMet w Tf) (region : HoldF (Region w) src.frame)
    (done : Done w T src π) {Tf} (pre : T <+: Tf) (run : G Tf) :
    CountedSource kind w entry (firstMet w Tf) π :=
  ⟨src, source Tf pre run, prefix_canon E met region done Tf pre run⟩

theorem CountedSource.read {ch} (source : CountedSource kind w entry ch π)
    (read : MayReadOwn w π τ) : Ens kind w ch entry τ :=
  let ⟨_, ens, canon⟩ := source
  ens_of_read ens canon read

theorem PrefixEns.read (source : PrefixEns kind w entry G T src) (E : Env w A L)
    (met : ∀ Tf, G Tf → GoodMet w Tf) (region : HoldF (Region w) src.frame)
    (done : Done w T src π) (read : MayReadOwn w π τ) : PrefixEns kind w entry G T τ :=
  fun _ pre run => (source.computed E met region done pre run).read read

/-- The visit chain carries its raw source through both closure passes. -/
theorem prefixEns_visit (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf)
    (good : GoodP w A entry) (region : HoldF (Region w) entry.frame)
    (visit : VisitOrigin w entry T src π) : PrefixEns .query w entry G T src :=
  fun Tf pre run => (visitOrigin_ens_canon E (met Tf run) good region (visit.prefix pre)).1

/-- An accepting need inherits the must chain of its caller on the same prefix. -/
theorem prefixEns_must (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf)
    (good : GoodP w A entry) (region : HoldF (Region w) entry.frame)
    (ask : AskedMust w T entry src) : PrefixEns .must w entry G T src :=
  fun Tf pre run => ⟨src,askedMust_chain E (met Tf run) good region (askedMust_prefix pre ask),.refl⟩

/-- The three physical ID origins paid by the exact place set. A canonical endpoint
uses its completed decision. An image uses the record at its raw source. -/
inductive InternOrigin (kind : RunKind) (w : World) (entry : Place) (G : List Key → Prop)
    (T : List Key) (rec : Place → ARec → Prop) : Place → Prop where
  | ensure {π : Place} (src : PrefixEns kind w entry G T π) : InternOrigin kind w entry G T rec π
  | canonical {src π : Place} (raw : PrefixEns kind w entry G T src) (region : HoldF (Region w) src.frame)
      (done : Done w T src π) : InternOrigin kind w entry G T rec π
  | image {src π : Place} {a : ARec} (raw : PrefixEns kind w entry G T src) (record : rec src a)
      (mem : π ∈ a.reads ++ a.families) : InternOrigin kind w entry G T rec π

theorem InternOrigin.counted (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf)
    (origin : InternOrigin kind w entry G T rec π) {Tf} (pre : T <+: Tf) (run : G Tf) :
    Ids kind w (firstMet w Tf) entry rec π := by
  cases origin with
  | ensure src => exact ids_of_ens (src Tf pre run)
  | canonical src region done => exact ids_of_canon (src Tf pre run) (prefix_canon E met region done Tf pre run)
  | image src record mem => exact ids_of_image (src Tf pre run) record mem

/-- Replay the physical stack ancestry at the counting choice. Each
decision starts in the frame that originally requested its operand. -/
theorem route_counted {root p} (route : OperandRoute w root T p)
    (E : Env w A L) (met : GoodMet w T) (source : Ens kind w (firstMet w T) entry root)
    (hg : GoodP w A root) (fr : HoldF (Region w) root.frame) :
    Ens kind w (firstMet w T) entry p ∧ GoodP w A p ∧ HoldF (Region w) p.frame := by
  have choice := firstMet_choice E (goodMet_roots met)
  induction route with
  | start => exact ⟨source,hg,fr⟩
  | walk parent loop first site operand ih =>
    exact ⟨ens_of_root ih.1 (state_good E met choice loop ih.2.2 first).2.2.2 operand,
      (walk_props E (toRoot_keys site) operand).1,walk_region E (toRoot_keys site) operand⟩
  | @compute raw c p parent done demand operand ih =>
    have canon := done_canon E met choice ih.2.2 done
    have gc := (canon_props E choice canon).1.mpr ih.2.1
    have fc := (loop_inv E met choice done.choose_spec.1 ih.2.2 (fixedIn_zero _ _)).1
    constructor
    · rcases operand with own | elem
      · exact ens_of_step ih.1 (.inl ⟨_,canon,own⟩)
      · exact ens_of_elemSrc ih.1 canon elem
    · rcases demand with dem | elem
      · exact ⟨(demands_props E gc dem).1,demands_region E gc fc dem⟩
      obtain ⟨k,l,Ψ,op,expr,slot,rfl⟩ := RecordJoin.elemList?_spec elem
      obtain ⟨Φ,x⟩ := c
      cases expr
      exact ⟨(E.ranked.element gc slot).1,Ren.pending_frame (Ren.bound_frame fc slot)⟩

/-- The caller of an ordinary read. Every link carries the decision at its
own turn. Later reads may extend the table several times. -/
inductive OrdinaryCaller (w : World) (entry : Place) : RunKind → List Key → Place → Prop where
  | entryAt {kind : RunKind} {T : List Key} : OrdinaryCaller w entry kind T entry
  | visit {T : List Key} {src π : Place} (visited : VisitOrigin w entry T src π) : OrdinaryCaller w entry .query T src
  | walk {T : List Key} {p : Place} (asked : Asked w T entry p)
      (source : PrefixEns .query w entry (GoodMet w) T p) : OrdinaryCaller w entry .query T p
  | must {T : List Key} {src : Place} (asked : AskedMust w T entry src) : OrdinaryCaller w entry .must T src
  | read {kind : RunKind} {T T' : List Key} {src π τ : Place} (prior : OrdinaryCaller w entry kind T src) (pre : T <+: T')
      (region : HoldF (Region w) src.frame) (done : Done w T' src π) (own : MayReadOwn w π τ) :
      OrdinaryCaller w entry kind T' τ

  | nested {kind T root p} (caller : OrdinaryCaller w entry kind T root)
      (route : OperandRoute w root T p) : OrdinaryCaller w entry kind T p

theorem OrdinaryCaller.facts (caller : OrdinaryCaller w entry kind T src) (E : Env w A L)
    (good : GoodP w A entry) (region : HoldF (Region w) entry.frame) {Tf}
    (ext : T <+: Tf) (met : GoodMet w Tf) :
    Ens kind w (firstMet w Tf) entry src ∧ GoodP w A src ∧ HoldF (Region w) src.frame := by
  have choice := firstMet_choice E (goodMet_roots met)
  induction caller with
  | entryAt => exact ⟨ens_entry,good,region⟩
  | visit h =>
    have visit := h.prefix ext
    exact ⟨(visitOrigin_ens_canon E met good region visit).1,(asked_good E met good region visit.asked_done.1).2⟩
  | walk asked source =>
    exact ⟨source Tf ext met,(asked_good E met good region (asked_prefix ext asked)).2⟩
  | must h =>
    have chain := askedMust_chain E met good region (askedMust_prefix ext h)
    exact ⟨⟨_,chain,.refl⟩,mustChain_region E met choice good region chain⟩
  | read parent pre reg done own ih =>
    obtain ⟨ens,g,fr⟩ := ih (pre.trans ext)
    have decision := done_prefix ext done
    have canon := done_canon E met choice fr decision
    have gc := (canon_props E choice canon).1.mpr g
    have fc := (loop_inv E met choice decision.choose_spec.1 fr (fixedIn_zero _ _)).1
    have read := Record.mayReadOwn_mayRead own
    exact ⟨ens_of_read ens canon own,(E.ranked.read gc read).1,demands_region E gc fc (.read read)⟩
  | nested parent route ih =>
    obtain ⟨ens,g,fr⟩ := ih ext
    exact route_counted (route.extend ext) E met ens g fr

theorem OrdinaryCaller.stable (caller : OrdinaryCaller w entry kind T src) (E : Env w A L)
    (met : ∀ Tf, G Tf → GoodMet w Tf) (good : GoodP w A entry)
    (region : HoldF (Region w) entry.frame) : PrefixEns kind w entry G T src := by
  induction caller with
  | entryAt => exact PrefixEns.atEntry
  | visit visited => exact prefixEns_visit E met good region visited
  | walk asked source => exact fun t ext run => source t ext (met _ run)
  | must asked => exact prefixEns_must E met good region asked
  | read prior pre reg done own ih => exact (ih.extend pre).read E met reg done own
  | nested parent route ih => exact fun _ ext h => ((parent.nested route).facts E good region ext (met _ h)).1

theorem OrdinaryCaller.extend {Tf} (caller : OrdinaryCaller w entry kind T src) (pre : T <+: Tf) :
    OrdinaryCaller w entry kind Tf src := by
  induction caller with
  | entryAt => exact .entryAt
  | visit h => exact .visit (h.prefix pre)
  | walk asked source => exact .walk (asked_prefix pre asked) (source.extend pre)
  | must h => exact .must (askedMust_prefix pre h)
  | read prior previous reg done own ih => exact .read prior (previous.trans pre) reg (done_prefix pre done) own
  | nested parent route ih => exact .nested (ih pre) (route.extend pre)

/-- The initial visit, ordinary reads and global suspensions supply a
caller at the actual invocation of ensure. -/
def CallerAsk (w : World) (entry : Place) (t : List Key) (p : Place) : Prop :=
  Asked w t entry p ∧ (GR w entry t → OrdinaryCaller w entry .query t p)

theorem suspensionCaller {Φ : Frame} {l : Nat} {fb : Option Expr} {T0 : List Key}
    (E : Env w A L) (good : GoodP w A entry) (region : HoldF (Region w) entry.frame)
    (visit : VisitOrigin w entry T0 src ⟨Φ,.given l fb⟩) (grown : T0 <+: T)
    (opened : OpenGiven w ⟨Φ,.given l fb⟩)
    (need : GlobalWalkNeed w Φ.instance.definition l T π) : OrdinaryCaller w entry .query T π := by
  obtain ⟨ask,decision⟩ := (visit.prefix grown).asked_done
  apply OrdinaryCaller.walk (.demand ask decision (demands_of_globalDem rfl opened need.demand))
  intro tf pre met
  suffices fixed : FixedWalkSlot w T π from
    (fixedWalk_ens_canon E met good region visit (grown.trans pre) opened fixed pre).1
  have roots := (need.fixedOperand E).2
  obtain ⟨f,⟨D,m,rv,_,_,shape,named⟩,walk⟩ := need.demand
  obtain ⟨dd,e,site,_⟩ := QueryWorld.shape_names_site shape named
  cases walk with
  | app atI next found =>
    exact ⟨_,toUnit_keys site _ next (boundary_app _ _),.app atI (List.prefix_refl _) found,roots⟩
  | list atI next hd hm hr =>
    exact ⟨_,toUnit_keys site _ next (boundary_row _ _ _),.list atI (List.prefix_refl _) hd hm hr,roots⟩
  | elem atI _ hd hm hr pending => exact (walk_elem_ready E atI hd hm hr pending).elim

/-- Physical IDs and memo keys can be reserved before a run finishes. Only
the longest admissible prefix is needed to bound their accumulated charge. -/
theorem prefix_charge {α : Type} {cost : List Key → α → Prop} {budget : Nat}
    (counts : ∀ t, G t → ∃ s : Finset α, (∀ x, cost t x → x ∈ s) ∧ s.card ≤ budget)
    (t : List Key) :
    ∃ s : Finset α, (∀ x, (∃ a, a <+: t ∧ G a ∧ ∀ u, a <+: u → G u → cost u x) → x ∈ s) ∧
      s.card ≤ budget := by
  let valid := t.inits.toFinset.filter G
  by_cases h : valid.Nonempty
  · obtain ⟨last,mem,longest⟩ := Finset.exists_max_image valid List.length h
    obtain ⟨pre,run⟩ := Finset.mem_filter.mp mem
    have sub := (List.mem_inits _ _).mp (List.mem_toFinset.mp pre)
    obtain ⟨s,covered,cap⟩ := counts last run
    refine ⟨s,?_,cap⟩
    rintro p ⟨before,base,ok,pay⟩
    apply covered p
    exact pay last (List.prefix_of_prefix_length_le base sub
      (longest before (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((List.mem_inits _ _).mpr base),ok⟩))) run
  · refine ⟨∅,?_,by simp⟩
    rintro p ⟨before,base,ok,_⟩
    exact (h ⟨before,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((List.mem_inits _ _).mpr base),ok⟩⟩).elim

/-- A reservation made on a prefix must be payable at *every* compatible
representative choice. An incompatible sibling contributes no slots. -/
def Reserved (kind : RunKind) (w : World) (entry : Place) (G : List Key → Prop)
    (rec : Place → ARec → Prop) (T : List Key) : Set Place :=
  {p | ∃ t, t <+: T ∧ G t ∧ ∀ u, t <+: u → G u → Ids kind w (firstMet w u) entry rec p}

theorem reserved_fit {P N}
    (counts : ∀ t, G t → PlaceCounts kind w (firstMet w t) entry rec P A N) (t : List Key) :
    FinLe (Reserved kind w entry G rec t) (Pid P A N) :=
  prefix_charge (cost := fun t => Ids kind w (firstMet w t) entry rec)
    (fun t run => places_fit _ _ _ _ _ (counts t run)) t

/-- A run needs a canonical ID throughout the rest of the history.
Raw reads and inverse images alone do not qualify. -/
def RunReserved (kind : RunKind) (w : World) (entry : Place) (G : List Key → Prop)
    (rec : Place → ARec → Prop) (T : List Key) (p : Place) : Prop :=
  ∃ t, t <+: T ∧ G t ∧ ∀ u, t <+: u → G u → p ∈ KCanon kind w (firstMet w u) entry rec

noncomputable def reserveSlots {P N} (U : Univ)
    (counts : ∀ t, G t → PlaceCounts kind w (firstMet w t) entry rec P A N) : Univ :=
  {U with
    runAt := RunReserved kind w entry G rec
    runMono := by
      rintro t u pre p ⟨a,base,run,pay⟩
      exact ⟨a,base.trans pre,run,pay⟩
    slots := fun t => placesE (reserved_fit counts t)
    slotsMono := by
      intro t u pre p mem
      obtain ⟨a,base,run,pay⟩ := (mem_placesE (reserved_fit counts t)).mp mem
      exact (mem_placesE _).mpr ⟨a,base.trans pre,run,pay⟩}

def SlotSchedule (U : Univ) (kind : RunKind) (w : World) (entry : Place)
    (G : List Key → Prop) (rec : Place → ARec → Prop) : Prop :=
  (∀ t p, p ∈ U.slots t ↔ p ∈ Reserved kind w entry G rec t) ∧
  ∀ t p, U.runAt t p ↔ RunReserved kind w entry G rec t p

theorem reserveSlots_schedule {P N} (U : Univ)
    (counts : ∀ t, G t → PlaceCounts kind w (firstMet w t) entry rec P A N) :
    SlotSchedule (reserveSlots U counts) kind w entry G rec :=
  ⟨fun t p => mem_placesE (π := p) (reserved_fit counts t),fun _ _ => Iff.rfl⟩

theorem reserveSlots_bound {P N} (U : Univ)
    (counts : ∀ t, G t → PlaceCounts kind w (firstMet w t) entry rec P A N) :
    SlotBound P A N (reserveSlots U counts) :=
  fun t => placesE_card (reserved_fit counts t)

/-- The same preallocation proof covers a fresh decision and a saved one.
Only the source, swaps and reachable canonical record are needed. -/
theorem inverse_image_slots {ks a}
    (E : Env w A L) (source : PrefixEns kind w entry G T src) (swaps : SwapsOk w ks src)
    (charge : ChargeableRecord w A (canonOf ks src) a) :
    PrefixSlots G (fun u => Ids kind w (firstMet w u) entry (ChargeableRecord w A)) T
      ((materialize ks a).families ++ (materialize ks a).reads) := by
  have image := ChargeableRecord.inverse E swaps charge
  intro u pre run p inside
  exact ids_of_image (source u pre run) image (List.mem_append.mpr (List.mem_append.mp inside).symm)

theorem OrdinaryCaller.funds {U} (caller : OrdinaryCaller w entry kind T src)
    (E : Env w A L) (met : ∀ t, G t → GoodMet w t) (good : GoodP w A entry)
    (region : HoldF (Region w) entry.frame) (run : G T)
    (schedule : SlotSchedule U kind w entry G (ChargeableRecord w A)) :
    EnsureFunds U w G T src := by
  refine ⟨(schedule.1 _ _).mpr ⟨T,List.prefix_refl _,run,fun t pre ok =>
    ids_of_ens (caller.stable E met good region t pre ok)⟩,?_,?_⟩
  · intro t pre ok raw path
    have parent := (caller.extend pre).nested path
    constructor
    · intro π s n loop first p walk
      refine (schedule.1 _ _).mpr ⟨t,List.prefix_refl _,ok,fun u ext valid => ?_⟩
      have gm := met u valid
      obtain ⟨ens,_,fr⟩ := parent.facts E good region ext gm
      have meet := (state_good E gm (firstMet_choice E (goodMet_roots gm))
        (loop_prefix ext loop) fr first).2.2.2
      exact ids_of_ens (ens_of_root ens meet walk)
    · intro π done
      refine (schedule.1 _ _).mpr ⟨t,List.prefix_refl _,ok,fun u ext valid => ?_⟩
      obtain ⟨ens,_,fr⟩ := parent.facts E good region ext (met u valid)
      exact ids_of_canon ens (prefix_canon E met fr done u ext valid)
    · intro π ks done eq swap a rep reach p inside
      subst π
      have images := inverse_image_slots E (parent.stable E met good region) swap
        (a := a) ⟨rep,reach E.hyp⟩
      exact (schedule.1 _ _).mpr ⟨t,List.prefix_refl _,ok,fun u ext valid => images u ext valid p inside⟩
  · intro t pre ok raw π route decision
    constructor
    · refine (schedule.2 _ _).mpr ⟨t,List.prefix_refl _,ok,fun u ext valid => ?_⟩
      obtain ⟨ens,_,fr⟩ := ((caller.extend pre).nested route).facts E good region ext (met u valid)
      have can := prefix_canon E met fr decision u ext valid
      exact ⟨ids_of_canon ens can,canonical_of_canon E (met u valid) fr can⟩
    intro p need
    refine (schedule.1 _ _).mpr ⟨t,List.prefix_refl _,ok,fun u ext valid => ?_⟩
    obtain ⟨ens,_,fr⟩ := ((caller.extend pre).nested route).facts E good region ext (met u valid)
    have can := prefix_canon E met fr decision u ext valid
    apply ids_of_ens
    rcases need with own | elem
    · exact ens_of_step ens (.inl ⟨π,can,own⟩)
    · exact ens_of_elemSrc ens can elem

/-- A direct operand or inverse image is counted at every subsequent table.
The finished record is taken from the allocating table. -/
theorem readDestination_origin {ctx : eval.context.Ctx} {wid p}
    (source : PrefixEns kind w entry G T src) (run : G T)
    (dest : ReadDestination ctx.program.exprs.nodes.val ctx w wid T src p) :
    InternOrigin kind w entry G T (EntryRunRec ctx w wid G) p := by
  rcases dest with ⟨rfl,_⟩ | ⟨W,heap,ps,a,context,wf,world,fam,_,fin,mem⟩
  · exact .ensure source
  · exact .image source ⟨W,heap,ps,T,context,run,wf,world,fam,fin⟩ mem

/-- Classify a fresh slot in the ordinary read loop at the source's actual frame. -/
theorem readSlots_origin {ctx : eval.context.Ctx} {wid old out p}
    (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf)
    (caller : PrefixEns kind w entry G T src) (region : HoldF (Region w) src.frame)
    (done : Done w T src π) (run : G T)
    (reads : ReadSlots ctx.program.exprs.nodes.val ctx w wid T (MayReadOwn w π) old out)
    (inside : p ∈ out) (fresh : p ∉ old) :
    InternOrigin kind w entry G T (EntryRunRec ctx w wid G) p := by
  obtain ⟨operand,own,dest⟩ := (reads p inside).resolve_left fresh
  exact readDestination_origin (caller.read E met region done own) run dest

/-- Distinct occupied destinations of rooted ordinary reads and inverse
materializations share one pair of reserves. Each witness chooses its own
allocation table, caller chain, original frame and finished record. -/
theorem ordinary_union_charge {ctx : eval.context.Ctx} {wid active P N} {occupied : Finset Place}
    (E : Env w A L) (met : ∀ Tf, G Tf → GoodMet w Tf)
    (good : GoodP w A entry) (region : HoldF (Region w) entry.frame) (run : G active)
    (counts : PlaceCounts kind w (firstMet w active) entry (EntryRunRec ctx w wid G) P A N)
    (allocations : ∀ p ∈ occupied, (∃ T src, T <+: active ∧ G T ∧ OrdinaryCaller w entry kind T src ∧
      ReadDestination ctx.program.exprs.nodes.val ctx w wid T src p) ∨
      p ∈ placesE counts.canon ∪ placesE (counts.joint.union counts.sup)) :
    (occupied \ placesE counts.canon).card ≤ Cm * (rrSum P A N + matSum P A N) + 3 * Rreq P A N := by
  let reserve := counts.joint.union counts.sup
  apply (Finset.card_le_card (t := placesE reserve) ?_).trans (placesE_card reserve)
  intro p h
  obtain ⟨inside,noncanon⟩ := Finset.mem_sdiff.mp h
  rcases allocations p inside with ⟨T,src,pre,admissible,caller,dest⟩ | paid
  case inr => exact (Finset.mem_union.mp paid).resolve_left noncanon
  have id := (readDestination_origin (caller.stable E met good region) admissible dest).counted E met pre run
  apply (mem_placesE reserve).mpr
  rcases ids_cover kind w (firstMet w active) entry (EntryRunRec ctx w wid G) id with ((c | s) | m) | r
  · exact (noncanon ((mem_placesE counts.canon).mpr c)).elim
  · exact Or.inr s
  · exact Or.inl (Or.inl m)
  · exact Or.inl (Or.inr r)

/-- A classified slot keeps its original ordinary allocation, or a
canonical charge which every extending representative table preserves. -/
def SlotReceipt (ctx : eval.context.Ctx) (w : World) (wid : Bool) (entry : Place)
    (kind : RunKind) (G : List Key → Prop) (T : List Key) (p : Place) : Prop :=
  (∃ t operand, t <+: T ∧ G t ∧ OrdinaryCaller w entry kind t operand ∧
    ReadDestination ctx.program.exprs.nodes.val ctx w wid t operand p) ∨
    ∀ Tf, T <+: Tf → GoodMet w Tf → p ∈ KCanon kind w (firstMet w Tf) entry (EntryRunRec ctx w wid G)

theorem SlotReceipt.extend {ctx wid p Tf} (h : SlotReceipt ctx w wid entry kind G T p)
    (pre : T <+: Tf) : SlotReceipt ctx w wid entry kind G Tf p := by
  rcases h with ⟨t,operand,ancestor,run,origin,dest⟩ | canon
  · exact Or.inl ⟨t,operand,ancestor.trans pre,run,origin,dest⟩
  · exact Or.inr (fun _ ext => canon _ (pre.trans ext))

theorem canonDestination_receipt {ctx wid raw p} (caller : OrdinaryCaller w entry kind T raw)
    (origin : CanonDestination w T raw p) (E : Env w A L) (good : GoodP w A entry)
    (region : HoldF (Region w) entry.frame) :
    SlotReceipt ctx w wid entry kind G T p := by
  right
  intro Tf ext met
  obtain ⟨ens,_,fr⟩ := caller.facts E good region ext met
  have choice := firstMet_choice E (goodMet_roots met)
  rcases origin with ⟨a,input,i,t,ps,s,cur,n,out,tr,pre,first,walk,_⟩ | done
  · have meet := (state_good E met choice (loop_prefix (pre.trans ext) tr.loop) fr first).2.2.2
    exact ⟨ids_of_ens (ens_of_root ens meet walk),walk_root_canonical E met fr meet walk⟩
  · have c := done_canon E met choice fr (done_prefix ext done)
    exact ⟨ids_of_canon ens c,canonical_of_canon E met fr c⟩

theorem ruleDestination_receipt {ctx : eval.context.Ctx} {wid original raw p final}
    (caller : OrdinaryCaller w entry kind T original) (decision : Done w T original raw)
    (pre : T <+: final) (run : G T)
    (dest : RuleDestination ctx.program.exprs.nodes.val ctx w wid T raw p) :
    SlotReceipt ctx w wid entry kind G final p := by
  obtain ⟨operand,demand,need,allocated⟩ := dest
  exact .inl ⟨T,operand,pre,run,.nested caller (.compute .start decision demand need),allocated⟩

/-- The factor named by this given identifies the application or row operand
at the allocating walk step, including a step retained on suspension. -/
theorem named_walk_destination {nodes ctx wid raw f out p}
    (named : UnitKeyReq w raw f) (walk : UnitWalkSlot nodes ctx w wid T f.1 out p) :
    RuleDestination nodes ctx w wid T raw p := by
  obtain ⟨dd,_,_,site,_,_⟩ := named.good
  have atSite := (Ctx.sitesRight w.ctx _ _).mp site
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,source⟩ := walk
  obtain ⟨operand,demand,allocated⟩ := source ⟨_,dd,Key.matches_self (site_no_zero atSite),site⟩
  refine ⟨operand,?_,.inl (.unit named demand),allocated⟩
  obtain ⟨Φ,l,fb,D,m,rv,rfl,hb,hd,hm,_,shape,names,found⟩ := named
  exact .inl (reqErr_demands hb hd hm found ⟨shape,f,names,demand⟩)

theorem ordinary_ensure_partition {ctx : eval.context.Ctx} {wid old out final id}
    (prod : EnsureProduction ctx.program.exprs.nodes.val ctx w wid G old out T final id src)
    (caller : OrdinaryCaller w entry kind T src) (pre : T <+: final) (initial : G T)
    (E : Env w A L) (met : ∀ t, G t → GoodMet w t) (good : GoodP w A entry)
    (region : HoldF (Region w) entry.frame) {p} (inside : p ∈ out) :
    p ∈ old ∨ SlotReceipt ctx w wid entry kind G final p := by
  obtain ⟨start,_,_,casesAt⟩ := prod.slots
  rcases casesAt p inside with was | ⟨rfl,lookup⟩ | turn
  · exact .inl was
  · exact .inr (.inl ⟨T,_,pre,initial,caller,.inl ⟨rfl,lookup⟩⟩)
  obtain ⟨before,after,t,tf,W,heap,W',heap',i,raw,result,j,_,atId,ctx0,input,exec,output,run,
    grow,missing,lower,atJ,endJ,base,frame,destination⟩ := turn
  have root := caller.extend base
  have rawCaller (uncached : W.canon.val[i.val]? ≠ some (some i)) : OrdinaryCaller w entry kind tf raw :=
    .nested root (frame.resolve_right (fun ⟨_,_,_,self⟩ => uncached self))
  have computed (self : Done w tf raw raw) : ∃ q, OrdinaryCaller w entry kind tf q ∧ Done w tf q raw := by
    rcases frame with route | ⟨q,route,done,_⟩
    · exact ⟨_,.nested root route,self⟩
    · exact ⟨_,.nested root route,done⟩
  right
  rcases destination with ⟨notSelf,dest⟩ | ⟨τ,done,own,dest⟩ | canon | post
  · exact .inl ⟨tf,_,grow,run,rawCaller notSelf,dest⟩
  · obtain ⟨q,origin,decision⟩ := computed done
    have fr := (origin.facts E good region (List.prefix_refl _) (met _ run)).2.2
    exact .inl ⟨tf,τ,grow,run,.read origin (List.prefix_refl _) fr decision own,dest⟩
  · obtain ⟨_,_,_,_,_,_,_,flag,origin⟩ := canon
    have h := canonDestination_receipt (ctx := ctx) (wid := wid) (G := G)
      (rawCaller (by simp [flag])) origin E good region
    exact h.extend grow
  · obtain ⟨done,post⟩ := post
    obtain ⟨q,origin,decision⟩ := computed done
    obtain ⟨V,h,r,res,V1,h1,initial,V2,reads,slots,context,place,step,empty,loop,world,absent,
      afterGiven,ctx2,pass,kept,sides⟩ := post
    have receipt (dest : RuleDestination ctx.program.exprs.nodes.val ctx w wid tf raw p) :
        SlotReceipt ctx w wid entry kind G final p :=
      ruleDestination_receipt origin decision grow run dest
    rcases sides with ⟨present,_⟩ | ⟨missingGiven,loc⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,growth,_⟩ := pass
      rcases (growth p present).resolve_left absent with dest | ⟨f,named,walk⟩
      · exact receipt ((ctx2.trans ctx0) ▸ dest)
      · have destination := named_walk_destination named walk
        exact receipt ((ctx2.trans ctx0) ▸ destination)
    · exact receipt (ctx0 ▸ loc)

/-- The outstanding slots are a subset of the actual physical vector. -/
def OrdinaryBalance (ctx : eval.context.Ctx) (w : World) (wid : Bool) (entry : Place)
    (kind : RunKind) (G : List Key → Prop) (T : List Key) (slots : List Place) (debt : Finset Place) : Prop :=
  debt ⊆ slots.toFinset ∧ ∀ p ∈ slots, p ∉ debt → SlotReceipt ctx w wid entry kind G T p

theorem OrdinaryBalance.empty {ctx wid} : OrdinaryBalance ctx w wid entry kind G T [] ∅ :=
  ⟨by simp,by simp⟩

theorem OrdinaryBalance.ensure {ctx : eval.context.Ctx} {wid old out final id debt}
    (prior : OrdinaryBalance ctx w wid entry kind G T old debt)
    (prod : EnsureProduction ctx.program.exprs.nodes.val ctx w wid G old out T final id src)
    (caller : OrdinaryCaller w entry kind T src) (pre : T <+: final) (initial : G T)
    (kept : old <+: out) (E : Env w A L) (met : ∀ t, G t → GoodMet w t)
    (good : GoodP w A entry) (region : HoldF (Region w) entry.frame) :
    OrdinaryBalance ctx w wid entry kind G final out debt := by
  refine ⟨fun _ h => List.mem_toFinset.mpr (kept.subset (List.mem_toFinset.mp (prior.1 h))),?_⟩
  intro p inside outside
  rcases ordinary_ensure_partition prod caller pre initial E met good region inside with was | fresh
  · exact (prior.2 p was outside).extend pre
  · exact fresh

/-- Each occupied slot, including an inverse image, has an ID at every
compatible extension. A receipt uses the record at the allocating turn. -/
theorem OrdinaryBalance.prefixSlots {ctx wid ps}
    (balance : OrdinaryBalance ctx w wid entry kind G T ps ∅)
    (E : Env w A L) (met : ∀ t, G t → GoodMet w t)
    (good : GoodP w A entry) (region : HoldF (Region w) entry.frame) :
    PrefixSlots G (fun t => Ids kind w (firstMet w t) entry (EntryRunRec ctx w wid G)) T ps := by
  intro t ext run p mem
  rcases balance.2 p mem (by simp) with ⟨prior,raw,pre,valid,caller,dest⟩ | canon
  · exact (readDestination_origin (caller.stable E met good region) valid dest).counted
      E met (pre.trans ext) run
  · exact (canon t ext (met _ run)).1

/-- Only sites actually present in this table can have a nonzero run count.
Restrict multiplicities to compatible IDs, keeping the shared path
catalogue intact. No run outside the intersection can contribute. -/
theorem activeLedger {nodes ctx wid ps heap W rs ob eligible images SD eg P N U base Dr}
    (ledger : WorldLedger nodes P A N U base heap W w wid ps T rs ob eligible images)
    (ghost : GhostInv nodes SD w heap W ps rs eg (fun _ => False))
    (fits : StaticFits P A N U Dr base)
    (slots : PrefixSlots G (fun t => Ids kind w (firstMet w t) entry (EntryRunRec ctx w wid G)) T ps)
    {t} (ext : T <+: t) (run : G t)
    (counts : PlaceCounts kind w (firstMet w t) entry (EntryRunRec ctx w wid G) P A N) :
    let ids := placesE (places_fit _ _ _ _ _ counts)
    let active := {U with places := ids, mult := fun p => if p ∈ ids then U.mult p else 0}
    LedgerInv nodes P A N active base W heap ps T rs ob ∧ UnivFits P A N active Dr base ∧
      ∀ x ∈ rs, x.1 ∈ U.runs ∩ ids := by
  let paid := places_fit _ _ _ _ _ counts
  have inside : ∀ p ∈ ps, p ∈ placesE paid := fun p mem =>
    (mem_placesE paid).mpr (slots t ext run p mem)
  have none (p : Place) (out : p ∉ placesE paid) : (rs.map Prod.fst).count p = 0 :=
    (ghost.out p (fun h => out (inside p h))).1
  refine ⟨{ledger.ledger with places := inside, runCount := ?_},
    ⟨{fits with runs := ?_},placesE_card paid⟩,?_⟩
  · intro p
    change _ ≤ if p ∈ placesE paid then U.mult p else 0
    split
    · exact ledger.ledger.runCount p
    · exact (none p (by assumption)).le
  · intro u
    apply LE.le.trans _ (fits.runs u)
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    intro p mem
    apply Nat.mul_le_mul_right
    change (if p ∈ placesE paid then U.mult p else 0) ≤ _
    split <;> omega
  · intro x hx
    refine Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (ledger.ledger.runs x hx).1).1,?_⟩
    by_contra absent
    have pos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := Prod.fst) hx)
    exact (Nat.not_lt_of_ge (none _ absent).le) pos

/-- The entire classified physical union from successive calls shares one
allowance at a later table, even when the calls selected different roots. -/
theorem OrdinaryBalance.charge {ctx : eval.context.Ctx} {wid slots debt P N}
    (h : OrdinaryBalance ctx w wid entry kind G T slots debt)
    (E : Env w A L) (met : ∀ t, G t → GoodMet w t) (good : GoodP w A entry)
    (region : HoldF (Region w) entry.frame) {budget} (grow : T <+: budget) (run : G budget)
    (counts : PlaceCounts kind w (firstMet w budget) entry (EntryRunRec ctx w wid G) P A N)
    (remaining : Finset Place)
    (settled : debt \ remaining ⊆ placesE counts.canon ∪ placesE (counts.joint.union counts.sup)) :
    ((slots.toFinset \ remaining) \ placesE counts.canon).card ≤ Cm * (rrSum P A N + matSum P A N) + 3 * Rreq P A N := by
  apply ordinary_union_charge E met good region run counts
  intro p mem
  obtain ⟨inside,absent⟩ := Finset.mem_sdiff.mp mem
  by_cases owes : p ∈ debt
  · exact Or.inr (settled (Finset.mem_sdiff.mpr ⟨owes,absent⟩))
  rcases (h.2 p (List.mem_toFinset.mp inside) owes).extend grow with ordinary | canon
  · exact Or.inl ordinary
  · exact Or.inr (Finset.mem_union_left _ ((mem_placesE counts.canon).mpr
      (canon budget (List.prefix_refl _) (met budget run))))

/-- Even a suspended attempt keeps all earlier ordinary receipts. New slots
are canonical at every extension, including those omitted from the read set. -/
theorem OrdinaryBalance.globalSlots {ctx wid old out final debt}
    (prior : OrdinaryBalance ctx w wid entry .query G T old debt)
    (grow : T <+: final) (kept : old <+: out) (slots : GlobalPhysical w entry old out final) :
    OrdinaryBalance ctx w wid entry .query G final out debt := by
  refine ⟨fun _ h => List.mem_toFinset.mpr (kept.subset (List.mem_toFinset.mp (prior.1 h))),?_⟩
  intro p mem outside
  obtain ⟨i,slot⟩ := List.getElem?_of_mem mem
  rcases slots i p slot with old | canonical
  · exact (prior.2 p (List.mem_of_getElem? old) outside).extend grow
  · exact .inr (fun Tf pre good => let ⟨ens,can⟩ := canonical Tf pre good; ⟨ids_of_ens ens,can⟩)

/-- Pay an attempt before entering it. The history ends at its input, so it
cannot use a completed walk, an eventual table or a successful retry. -/
theorem OrdinaryBalance.walkFunds {ctx wid old ps nodes attempt budget P N}
    (prior : OrdinaryBalance ctx w wid entry .query G T old ∅)
    (E : Env w A L) (met : ∀ t, G t → GoodMet w t) (good : GoodP w A entry)
    (region : HoldF (Region w) entry.frame) {Φ : Frame} {l : Nat} {fb : Option Expr}
    (visit : VisitOrigin w entry T src ⟨Φ,.given l fb⟩)
    (opened : OpenGiven w ⟨Φ,.given l fb⟩) (grown : T <+: attempt) (kept : old <+: ps)
    (history : GlobalRunSlots nodes w Φ.instance.definition l old ps attempt)
    (ext : attempt <+: budget) (run : G budget)
    (counts : PlaceCounts .query w (firstMet w budget) entry (EntryRunRec ctx w wid G) P A N)
    {units : List (Usize × Usize × Usize)}
    (unitsOf : units.map RoomUnit.vals3 = if NUGate w.ctx.prog w.ctx.ann Φ.instance.definition l
      then Hnf.nameableUnits w.ctx.prog w.ctx.ann Φ.instance.definition l else []) :
    GlobalFunds P A N w units budget ps := by
  have paid := prior.globalSlots grown kept (globalRun_physical E good region visit grown opened history)
  have bound := paid.charge E met good region ext run counts ∅ (by simp)
  simp only [Finset.sdiff_empty] at bound
  let canon := placesE counts.canon
  refine ⟨canon ∪ (ps.toFinset \ canon),?_,?_,?_⟩
  · apply (Finset.card_union_le ..).trans
    have cap := placesE_card counts.canon
    unfold Pid
    rw [← show factors = reqCap / 24 from rfl]
    dsimp only [canon]
    omega
  · intro p mem
    by_cases inside : p ∈ canon
    · exact Finset.mem_union_left _ inside
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr mem,inside⟩)
  · intro p slot
    obtain ⟨ens,self⟩ := memberWalk_ens_canon E good region visit (grown.trans ext) opened
      ⟨units,unitsOf,slot⟩ (List.prefix_refl _) (met _ run)
    exact Finset.mem_union_left _ ((mem_placesE counts.canon).mpr ⟨ids_of_ens ens,self⟩)

/-- The count for each table is computed at the entry, independently of
the order in which the subsequent visits encounter representatives. -/
def VisitCounts (ctx : eval.context.Ctx) (w : World) (wid : Bool) (entry : Place)
    (P : Program) (A : Annotations) (N : Nat) : Prop :=
  ∀ t, GR w entry t → PlaceCounts .query w (firstMet w t) entry
    (EntryRunRec ctx w wid (GR w entry)) P A N

/-- Use the classified union at the real return. This constructs the
physical ledger from the returned vector and the single planner allowance. -/
theorem ordinary_physical_return {ctx : eval.context.Ctx} {Λ : QueryMust.Ledg}
    {nodes wid W heap old T W' heap' out final debt}
    (step : QueryMust.MStepL nodes Λ ctx w wid G W heap old T W' heap' out final)
    (balance : OrdinaryBalance ctx w wid entry kind G final out debt)
    (E : Env w Λ.A L) (met : ∀ t, G t → GoodMet w t) (good : GoodP w Λ.A entry)
    (region : HoldF (Region w) entry.frame) {budget} (grow : final <+: budget) (run : G budget)
    (counts : PlaceCounts kind w (firstMet w budget) entry (EntryRunRec ctx w wid G) Λ.P Λ.A Λ.N)
    (settled : debt ⊆ placesE counts.canon ∪ placesE (counts.joint.union counts.sup)) :
    QueryMust.MStepL nodes Λ ctx w wid G W heap old T W' heap' out final .physical := by
  obtain ⟨rs,ob,eg,ledger,ghost⟩ := step.led
  have within := balance.charge E met good region grow run counts ∅ (by simpa using settled)
  simp only [Finset.sdiff_empty] at within
  have size := RoomLedger.length_le_card ledger.rep.table.2.1
    (s := placesE counts.canon ∪ (out.toFinset \ placesE counts.canon)) (by
      intro p mem
      by_cases canon : p ∈ placesE counts.canon
      · exact Finset.mem_union_left _ canon
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr mem,canon⟩))
  have cap := size.trans (Finset.card_union_le ..)
  have canonical := placesE_card counts.canon
  refine ⟨step.toMStep,⟨⟨rs,ob,eg,ledger.withSlots (fun _ h => List.mem_toFinset.mpr h),ghost⟩,?_⟩,step.ok⟩
  unfold Pid
  rw [← show factors = reqCap / 24 from rfl]
  omega

/-- The caller and physical balance at the input of an executed global read. -/
def GlobalVisitReceipt (ctx : eval.context.Ctx) (w : World) (wid : Bool) (entry : Place)
    (debt : Finset Place) (v : GlobalVisitInput) : Prop :=
  v.Occurred ctx.program.exprs.nodes.val ctx w wid entry ∧
  OrdinaryBalance ctx w wid entry .query (GR w entry) v.table v.slots debt

theorem OrdinaryBalance.visitLaws {ctx : eval.context.Ctx} {wid debt}
    (E : Env w A L) (met : ∀ t, GR w entry t → GoodMet w t)
    (good : GoodP w A entry) (region : HoldF (Region w) entry.frame) :
    VisitLaws ctx.program.exprs.nodes.val ctx w wid entry
      (fun seen t slots => OrdinaryBalance ctx w wid entry .query (GR w entry) t slots debt ∧
        ∀ v ∈ seen, GlobalVisitReceipt ctx w wid entry debt v) := by
  constructor
  · rintro seen before after t tf p id run grow kept ⟨raw,π,visit,src⟩ made ⟨prior,earlier⟩
    refine ⟨?_,earlier⟩
    apply prior.ensure made _ grow run kept E met good region
    rcases src with rfl | own
    · exact .visit visit
    · have caller := OrdinaryCaller.visit visit
      exact .read caller (List.prefix_refl _) (caller.facts E good region (List.prefix_refl _) (met _ run)).2.2
        visit.asked_done.2 own
  · rintro seen after tf v occurred grow kept slots ⟨prior,earlier⟩
    have allCalls : ∀ seenAt ∈ seen ++ [v], GlobalVisitReceipt ctx w wid entry debt seenAt := by
      intro seenAt mem
      rcases List.mem_append.mp mem with old | here
      · exact earlier seenAt old
      · cases List.mem_singleton.mp here
        exact ⟨occurred,prior⟩
    exact ⟨prior.globalSlots grow kept slots,allCalls⟩

/-- A prefix ending immediately before the next visit already pays the complete
table. No equation for that visit or for the remainder of the loop is needed. -/
theorem visit_balance {ctx : eval.context.Ctx} {wid old out final}
    (prior : OrdinaryBalance ctx w wid entry .query (GR w entry) T old ∅)
    (transfer : VisitTransfer ctx.program.exprs.nodes.val ctx w wid entry old T out final)
    (E : Env w A L) (met : ∀ t, GR w entry t → GoodMet w t)
    (good : GoodP w A entry) (region : HoldF (Region w) entry.frame) :
    OrdinaryBalance ctx w wid entry .query (GR w entry) final out ∅ := by
  obtain ⟨visits,steps⟩ := transfer
  exact (steps _ (OrdinaryBalance.visitLaws E met good region) [] ⟨prior,by simp⟩).1

theorem ensured_balance {ctx : eval.context.Ctx} {Λ : QueryMust.Ledg}
    {wid W heap old T W' heap' out final id debt}
    (state : QueryMust.MWorldL ctx.program.exprs.nodes.val Λ ctx w wid G W heap old T)
    (step : QueryMust.EnsuredStepL ctx.program.exprs.nodes.val Λ ctx w wid G W heap old T W' heap' out final id src)
    (caller : OrdinaryCaller w entry kind T src) (prior : OrdinaryBalance ctx w wid entry kind G T old debt)
    (E : Env w A L) (met : ∀ t, G t → GoodMet w t) (good : GoodP w A entry) (region : HoldF (Region w) entry.frame) :
    OrdinaryBalance ctx w wid entry kind G final out debt :=
  prior.ensure (state.hctx ▸ step.allocations) caller step.tpre state.run step.pre E met good region

theorem ordinary_ensure_return {ctx : eval.context.Ctx} {Λ : QueryMust.Ledg}
    {wid old debt W heap raw Ask}
    (ensure : EnsureAtL ctx.program.exprs.nodes.val Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask src)
    (state : QueryMust.MWorldL ctx.program.exprs.nodes.val Λ ctx w wid G W heap old T)
    (place : PlaceRep ctx.program.exprs.nodes.val heap raw src) (ask : Ask T src)
    (E : Env w Λ.A L) (met : ∀ t, G t → GoodMet w t) (good : GoodP w Λ.A entry)
    (region : HoldF (Region w) entry.frame) (caller : OrdinaryCaller w entry kind T src) (prior : OrdinaryBalance ctx w wid entry kind G T old debt) :
    W.ensure heap raw ⦃ r => ∃ (out : List Place), ∃ final,
      QueryMust.EnsuredStepL ctx.program.exprs.nodes.val Λ ctx w wid G W heap old T r.2.1 r.2.2 out final r.1 src ∧
      out[r.1.val]? = some src ∧ r.2.1.finished.val[r.1.val]? = some true ∧
      OrdinaryBalance ctx w wid entry kind G final out debt ∧
      ∀ budget, final <+: budget → G budget →
        ∀ counts : PlaceCounts kind w (firstMet w budget) entry (EntryRunRec ctx w wid G) Λ.P Λ.A Λ.N,
        debt ⊆ placesE counts.canon ∪ placesE (counts.joint.union counts.sup) →
          QueryMust.MStepL ctx.program.exprs.nodes.val Λ ctx w wid G W heap old T r.2.1 r.2.2 out final .physical ⦄ := by
  refine spec_mono (QueryMust.ensure_runL ensure state.physical state.prefixSlots place ask) ?_
  rintro r ⟨out,final,physical,-,paid,slot,finished⟩
  have step := physical.indexed paid
  have balance := ensured_balance state step caller prior E met good region
  exact ⟨out,final,step,slot,finished,balance,
    fun _ pre run counts => ordinary_physical_return step.toMStepL balance E met good region pre run counts⟩

/-- At the actual translated record return the caller receives its prior
charges and the receipts for every new slot, with the original physical ID. -/
theorem ordinary_record_return {ctx : eval.context.Ctx} {Λ : QueryMust.Ledg}
    {wid old debt W heap raw Ask} (hn : WfExprs ctx.program.exprs.nodes.val)
    (ensure : EnsureAtL ctx.program.exprs.nodes.val Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask src)
    (state : QueryMust.MWorldL ctx.program.exprs.nodes.val Λ ctx w wid G W heap old T)
    (place : PlaceRep ctx.program.exprs.nodes.val heap raw src) (ask : Ask T src)
    (E : Env w Λ.A L) (met : ∀ t, G t → GoodMet w t) (good : GoodP w Λ.A entry)
    (region : HoldF (Region w) entry.frame) (caller : OrdinaryCaller w entry kind T src) (prior : OrdinaryBalance ctx w wid entry kind G T old debt) :
    W.record heap raw ⦃ r => ∃ (out : List Place), ∃ final a id,
      QueryMust.EnsuredStepL ctx.program.exprs.nodes.val Λ ctx w wid G W heap old T r.2.1 r.2.2 out final id src ∧
      out[id.val]? = some src ∧ RecordRep ctx.program.exprs.nodes.val r.2.2 out r.1 a ∧
      FinRec ctx.program.exprs.nodes.val r.2.1 r.2.2 out src a ∧
      OrdinaryBalance ctx w wid entry kind G final out debt ∧
      ∀ budget, final <+: budget → G budget →
        ∀ counts : PlaceCounts kind w (firstMet w budget) entry (EntryRunRec ctx w wid G) Λ.P Λ.A Λ.N,
        debt ⊆ placesE counts.canon ∪ placesE (counts.joint.union counts.sup) →
          QueryMust.MStepL ctx.program.exprs.nodes.val Λ ctx w wid G W heap old T r.2.1 r.2.2 out final .physical ⦄ := by
  refine spec_mono (QueryMust.record_allocationsL hn ensure state place ask) ?_
  rintro r ⟨out,final,a,id,step,slot,rep,_,fin⟩
  have balance := ensured_balance state step caller prior E met good region
  exact ⟨out,final,a,id,step,slot,rep,fin,balance,
    fun _ pre run counts => ordinary_physical_return step.toMStepL balance E met good region pre run counts⟩

/-- The actual return from the entry test, retained through the rest of close.
Only its physical prefix has been classified. -/
def StartsPrefix (ctx : eval.context.Ctx) (w : World) (wid : Bool) (entry : Place)
    (G : List Key → Prop) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (raw : eval.outcome.Place) (k : eval.query.machine.Closure)
    (old : List Place) (T : List Key) (out : List Place) (final : List Key) : Prop :=
  ∃ b V h slots t, eval.query.machine.starts W heap raw k = ok (b,V,h) ∧
    WorldRep ctx.program.exprs.nodes.val h V w wid slots t ∧ slots <+: out ∧ t <+: final ∧
    ∀ debt, OrdinaryBalance ctx w wid entry .query G T old debt →
      OrdinaryBalance ctx w wid entry .query G t slots debt

theorem StartsPrefix.extend {ctx wid W heap raw k old slots out t final}
    (h : StartsPrefix ctx w wid entry G W heap raw k old T slots t)
    (places : slots <+: out) (tables : t <+: final) :
    StartsPrefix ctx w wid entry G W heap raw k old T out final := by
  obtain ⟨b,V,h,ps,t,exec,world,pre,ext,balance⟩ := h
  exact ⟨b,V,h,ps,t,exec,world,pre.trans places,ext.trans tables,balance⟩

/-- The noncanonical part of the actual initial ensure shares one planner
allowance at every compatible budget, including budgets reached after close. -/
def EntryStartCharge (ctx : eval.context.Ctx) (w : World) (wid : Bool) (entry : Place)
    (G : List Key → Prop) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (raw : eval.outcome.Place) (out : List Place) (final : List Key) (P : Program) (A : Annotations) (N : Nat) : Prop :=
  ∃ b V h slots t, eval.query.machine.starts W heap raw .Pending = ok (b,V,h) ∧
    WorldRep ctx.program.exprs.nodes.val h V w wid slots t ∧ slots <+: out ∧ t <+: final ∧
    OrdinaryBalance ctx w wid entry .query G t slots ∅ ∧
    ∀ budget, t <+: budget → G budget →
      ∀ counts : PlaceCounts .query w (firstMet w budget) entry (EntryRunRec ctx w wid G) P A N,
        (slots.toFinset \ placesE counts.canon).card ≤ Cm * (rrSum P A N + matSum P A N) + 3 * Rreq P A N

theorem StartsPrefix.emptyCharge {ctx wid W heap raw out final P N}
    (start : StartsPrefix ctx w wid entry G W heap raw .Pending [] [] out final)
    (E : Env w A L) (met : ∀ t, G t → GoodMet w t) (good : GoodP w A entry)
    (region : HoldF (Region w) entry.frame) : EntryStartCharge ctx w wid entry G W heap raw out final P A N := by
  obtain ⟨b,V,h,slots,t,exec,world,pre,ext,charge⟩ := start
  have paid := charge ∅ OrdinaryBalance.empty
  exact ⟨b,V,h,slots,t,exec,world,pre,ext,paid,
    fun _ grown run counts => by simpa using paid.charge E met good region grown run counts ∅ (by simp)⟩

/-- The suffix actually executed by close, with the input world for its visits. -/
abbrev closeLoopAt (W : eval.query.world.World) (heap : eval.heap.Heap) (M : eval.query.machine.Machine) :=
  eval.query.machine.close_loop W.ctx.program W.ctx.annotations W.ctx.tables
    W.ctx.request W.kind W.rows_limit W.depth_limit W.table W.canon W.swaps W.finished
    W.waiting W.asked W.wanted W.runs W.gives W.classes W.reached W.renamer W.depths
    W.globals W.global_sets heap M

theorem closeLoopAt_empty {W heap} {M : eval.query.machine.Machine} (empty : M.work.val = []) :
    closeLoopAt W heap M = ok (tup W (heap,M.out)) := by
  unfold closeLoopAt eval.query.machine.close_loop
  rw [loop.eq_1]
  simp [eval.query.machine.close_loop.body,alloc.vec.Vec.is_empty,empty,tup]

/-- The allocations, entry test and optional route that supplied the arguments
of this close loop. The raw entry and incoming world identify the invocation. -/
def CloseLoopEntry (W : eval.query.world.World) (heap : eval.heap.Heap) (raw : eval.outcome.Place)
    (k : eval.query.machine.Closure) (V : eval.query.world.World) (h : eval.heap.Heap)
    (M : eval.query.machine.Machine) (keep : SpanCheck := PrivateKeep) : Prop :=
  ∃ cs ids pl kt b W1 h1,
    alloc.vec.Vec.push (alloc.vec.Vec.new eval.query.machine.Context)
      ⟨none,0#usize,0#usize,W.ctx.program.root,0#usize⟩ = ok cs ∧
    eval.query.table.IdSet.new = ok ids ∧ alloc.vec.Vec.push (alloc.vec.Vec.new _) ids = ok pl ∧
    eval.table.KeyTable.new = ok kt ∧ eval.query.machine.starts W heap raw k = ok (b,W1,h1) ∧
    keep W heap W1 h1 ∧ keep W1 h1 V h ∧
    let initial : eval.query.machine.Machine :=
      { out := { closure := k, contexts := cs, edges := alloc.vec.Vec.new _, givens := alloc.vec.Vec.new _, places := pl },
        nodes := kt, edge_index := kt, classes := kt, work := alloc.vec.Vec.new _ }
    if b then initial.route W1 h1 0#usize raw = ok (M,V,h) ∧ RouteWork initial W1 h1 0#usize raw M
    else M = initial ∧ V = W1 ∧ h = h1

/-- At the first visit both the entry test and the initial route have been
charged. An empty initial work list returns that entire physical vector. -/
def VisitInputBalance (ctx : eval.context.Ctx) (w : World) (wid : Bool) (entry : Place)
    (kind : ClosureKind) (G : List Key → Prop) (old : List Place) (T : List Key)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (raw : eval.outcome.Place) (k : eval.query.machine.Closure)
    (Wf : eval.query.world.World) (hf : eval.heap.Heap) (closed : eval.query.machine.Closed)
    (out : List Place) (final : List Key) : Prop :=
  ∃ V h M slots t, CloseLoopEntry W0 heap0 raw k V h M ∧ closeLoopAt V h M = ok (tup Wf (hf,closed)) ∧
    WorldRep ctx.program.exprs.nodes.val h V w wid slots t ∧ slots <+: out ∧ t <+: final ∧
    (¬ Closure.Follows w kind entry → M.work.val = []) ∧ (M.work.val = [] → slots = out) ∧
    (∃ calls, VisitSequence ctx.program.exprs.nodes.val ctx w wid entry slots t out final calls ∧
      CloseTrace V h M Wf hf closed calls) ∧
    ∀ debt, OrdinaryBalance ctx w wid entry .query G T old debt →
      OrdinaryBalance ctx w wid entry .query G t slots debt

theorem VisitInputBalance.ofLoop {ctx : eval.context.Ctx} {wid old T W0 heap0 raw k Wf hf closed out final V h M slots t}
    (launch : CloseLoopEntry W0 heap0 raw k V h M) (call : closeLoopAt V h M = ok (tup Wf (hf,closed)))
    (input : WorldRep ctx.program.exprs.nodes.val h V w wid slots t)
    (output : WorldRep ctx.program.exprs.nodes.val hf Wf w wid out final)
    (pre : slots <+: out) (ext : t <+: final) {ck : ClosureKind}
    (skip : ¬ Closure.Follows w ck entry → M.work.val = [])
    (visits : ∃ calls, VisitSequence ctx.program.exprs.nodes.val ctx w wid entry slots t out final calls ∧
      CloseTrace V h M Wf hf closed calls)
    (balance : ∀ debt, OrdinaryBalance ctx w wid entry .query G T old debt →
      OrdinaryBalance ctx w wid entry .query G t slots debt) :
    VisitInputBalance ctx w wid entry ck G old T W0 heap0 raw k Wf hf closed out final := by
  refine ⟨V,h,M,slots,t,launch,call,input,pre,ext,skip,?_,visits,balance⟩
  intro empty
  have eq := (closeLoopAt_empty empty).symm.trans call
  simp only [Result.ok.injEq,tup,Prod.mk.injEq] at eq
  obtain ⟨_,_,_,_,_,_,_,table,_⟩ := eq
  exact pre.eq_of_length (by rw [← input.table.1.length_eq,← output.table.1.length_eq,table])

/-- The ordered global calls of this loop, with the input balance for every
call. The sequence includes hits and calls whose choice differs from the entry. -/
def PaidGlobalVisits (ctx : eval.context.Ctx) (w : World) (wid : Bool) (entry : Place)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (raw : eval.outcome.Place) (k : eval.query.machine.Closure)
    (Wf : eval.query.world.World) (hf : eval.heap.Heap) (closed : eval.query.machine.Closed)
    (out : List Place) (final : List Key) (debt : Finset Place) : Prop :=
  ∃ V h M slots t visits, CloseLoopEntry W0 heap0 raw k V h M ∧ closeLoopAt V h M = ok (tup Wf (hf,closed)) ∧
    WorldRep ctx.program.exprs.nodes.val h V w wid slots t ∧
    VisitSequence ctx.program.exprs.nodes.val ctx w wid entry slots t out final visits ∧ CloseTrace V h M Wf hf closed visits ∧
    OrdinaryBalance ctx w wid entry .query (GR w entry) t slots debt ∧
    ∀ v ∈ visits, GlobalVisitReceipt ctx w wid entry debt v

/-- The accounting step of every translated visit, applied in order to the
balance after the initial route. This includes visits that read global IDs. -/
theorem VisitInputBalance.complete {ctx wid ck old T W0 heap0 raw k Wf hf closed out final debt}
    (visits : VisitInputBalance ctx w wid entry ck G old T W0 heap0 raw k Wf hf closed out final)
    (run : G = GR w entry) (E : Env w A L) (met : ∀ t, G t → GoodMet w t)
    (good : GoodP w A entry) (region : HoldF (Region w) entry.frame)
    (prior : OrdinaryBalance ctx w wid entry .query G T old debt) :
    OrdinaryBalance ctx w wid entry .query G final out debt ∧
    PaidGlobalVisits ctx w wid entry W0 heap0 raw k Wf hf closed out final debt := by
  subst G
  obtain ⟨V,h,M,slots,t,launch,call,rep,_,_,_,_,⟨calls,steps,trace⟩,initial⟩ := visits
  have accounted := steps _ (OrdinaryBalance.visitLaws E met good region) [] ⟨initial debt prior,by simp⟩
  exact ⟨accounted.1,V,h,M,slots,t,calls,launch,call,rep,steps,trace,initial debt prior,by simpa using accounted.2⟩

theorem starts_prefix {ctx : eval.context.Ctx} {Λ : QueryMust.Ledg} {wid W heap raw k old kind}
    (E : Env w A L) (met : ∀ t, G t → GoodMet w t) (good : GoodP w A entry)
    (region : HoldF (Region w) entry.frame) (hk : KindRep k kind)
    (hn : WfExprs ctx.program.exprs.nodes.val) {Ask}
    (ensure : EnsureAtL ctx.program.exprs.nodes.val Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask entry)
    (state : QueryMust.MWorldL ctx.program.exprs.nodes.val Λ ctx w wid G W heap old T)
    (place : PlaceRep ctx.program.exprs.nodes.val heap raw entry) (ask : Ask T entry) :
    eval.query.machine.starts W heap raw k ⦃ r => ∃ out final,
      QueryMust.MStepL ctx.program.exprs.nodes.val Λ ctx w wid G W heap old T r.2.1 r.2.2 out final ∧
      PrivateKeep W heap r.2.1 r.2.2 ∧ (r.1 = true ↔ Closure.Follows w kind entry) ∧
      (∀ debt, OrdinaryBalance ctx w wid entry .query G T old debt →
        OrdinaryBalance ctx w wid entry .query G final out debt) ∧
      StartsPrefix ctx w wid entry G W heap raw k old T out final ⦄ := by
  obtain ⟨⟨b,V,h⟩,exec,out,t,step,memo,test,origin⟩ := spec_imp_exists (starts_specL hk hn ensure state place ask)
  rw [exec,spec_ok]
  have transfer : ∀ debt, OrdinaryBalance ctx w wid entry .query G T old debt →
      OrdinaryBalance ctx w wid entry .query G t out debt := by
    intro debt prior
    cases k with
    | Pending =>
      obtain ⟨id,produced⟩ := origin
      exact ensured_balance state produced .entryAt prior E met good region
    | Reaches =>
      obtain ⟨rfl,rfl⟩ := origin
      exact prior
  exact ⟨out,t,step,memo,test,transfer,b,V,h,out,t,exec,step.state.rep,List.prefix_refl _,List.prefix_refl _,transfer⟩

end Lemma.Link.QueryTop
