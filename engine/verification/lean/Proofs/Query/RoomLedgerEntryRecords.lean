module
public import Proofs.Query.RoomLedgerGivenOg
public import Proofs.Query.RoomCountCntReadBounds
public import Proofs.Query.RoomCountSupRecs
public import Proofs.Query.RustCloseRecordL

/-! The supplied place count at a public entry. Each widening record has its own
finished table witness. The entry can form this relation before it has a room ledger. -/

@[expose] public section

namespace Lemma.Link.QueryTop

open Lemma.Ir Lemma.Ir.Demand Lemma.Ir.Room Lemma.Link.RoomCount Lemma.Link.QueryClose
  Lemma.Link.QueryWorld Lemma.Link.QueryMust Lemma.Link.RoomLedger

/-- Finished slots of all admissible tables for one entry, at the concrete context
used to execute the operation. -/
def EntryRunRec (ctx : eval.context.Ctx) (w : World) (wid : Bool) (run : List Key → Prop)
    (τ : Place) (a : ARec) : Prop :=
  ∃ W heap ps T, W.ctx = ctx ∧ run T ∧ WfHeap ctx.program.exprs.nodes.val heap ∧
    WorldRep ctx.program.exprs.nodes.val heap W w wid ps T ∧
    FamInv ctx.program.exprs.nodes.val w W heap ps ∧
    FinRec ctx.program.exprs.nodes.val W heap ps τ a

abbrev EntryFinRec (ctx : eval.context.Ctx) (c : Ctx) (A : Annotations) (L : Limits) (e : Entry) :=
  EntryRunRec ctx (c.widening A L) true (QRun c A L e)

variable {ctx : eval.context.Ctx} {c : Ctx} {A : Annotations} {L : Limits} {e : Entry}
  {w : World} {wid : Bool} {run : List Key → Prop}

/-- Includes records finished inside ensure while other places are still waiting. -/
theorem entryFinRec_of_ledger {P B N U base W heap ps T rs ob τ a eligible images}
    (ledger : WorldLedger ctx.program.exprs.nodes.val P B N U base heap W w wid ps T rs ob eligible images)
    (context : W.ctx = ctx) (running : run T)
    (wf : WfHeap ctx.program.exprs.nodes.val heap) (fin : FinRec ctx.program.exprs.nodes.val W heap ps τ a) :
    EntryRunRec ctx w wid run τ a :=
  ⟨W, heap, ps, T, context, running, wf, ledger.rep, ledger.fams, fin⟩

theorem entryFinRec_of_state {Λ : Ledg} {W heap ps T τ a}
    (world : MWorldL ctx.program.exprs.nodes.val Λ ctx w wid run W heap ps T)
    (fin : FinRec ctx.program.exprs.nodes.val W heap ps τ a) : EntryRunRec ctx w wid run τ a := by
  obtain ⟨rs, ob, eg, ledger, ghost⟩ := world.led
  exact entryFinRec_of_ledger ledger world.hctx world.run world.wf fin

open Aeneas Aeneas.Std WP Lemma.Proofs in
/-- Both entry operations select the actual returned record at its output table,
on a fresh request and on a finished hit. -/
theorem entryRunRec_record {Λ : Ledg} {W heap ps T p τ}
    {ask : List Key → Place → Prop} (wf : WfExprs ctx.program.exprs.nodes.val)
    (world : MWorldL ctx.program.exprs.nodes.val Λ ctx w wid run W heap ps T)
    (place : PlaceRep ctx.program.exprs.nodes.val heap p τ)
    (call : (ask T τ ∧ EnsureAtL ctx.program.exprs.nodes.val Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx
        w A wid Λ.SD run ask τ) ∨ ∃ i : Nat, ps[i]? = some τ ∧ W.finished.val[i]? = some true) :
    eval.query.world.World.record W heap p ⦃ r => ∃ ps' T' a,
      MStepL ctx.program.exprs.nodes.val Λ ctx w wid run W heap ps T r.2.1 r.2.2 ps' T' ∧
      RecordRep ctx.program.exprs.nodes.val r.2.2 ps' r.1 a ∧ EntryRunRec ctx w wid run τ a ⦄ := by
  rcases call with ⟨asked, ensure⟩ | ⟨i, index, finished⟩
  · apply spec_mono (record_specL wf ensure world place asked)
    rintro r ⟨ps', T', a, step, -, rep, -, fin⟩
    exact ⟨ps', T', a, step, rep, entryFinRec_of_state step.stateL fin⟩
  · apply spec_mono (record_finL wf world place index finished)
    rintro r ⟨ps', a, step, -, -, -, rep, -, fin⟩
    exact ⟨ps', T, a, step, rep, entryFinRec_of_state step.stateL fin⟩

open Aeneas Aeneas.Std WP in
theorem entryFinRec_record {Λ : Ledg} {W heap ps T p τ}
    (wf : WfExprs ctx.program.exprs.nodes.val)
    (world : MWorldL ctx.program.exprs.nodes.val Λ ctx (c.widening A L) true (QRun c A L e) W heap ps T)
    (place : PlaceRep ctx.program.exprs.nodes.val heap p τ)
    (call : (QAsk c A L e T τ ∧ EnsureAtL ctx.program.exprs.nodes.val Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx
        (c.widening A L) A true Λ.SD (QRun c A L e) (QAsk c A L e) τ) ∨
      ∃ i : Nat, ps[i]? = some τ ∧ W.finished.val[i]? = some true) :
    eval.query.world.World.record W heap p ⦃ r => ∃ ps' T' a,
      MStepL ctx.program.exprs.nodes.val Λ ctx (c.widening A L) true (QRun c A L e)
        W heap ps T r.2.1 r.2.2 ps' T' ∧
      RecordRep ctx.program.exprs.nodes.val r.2.2 ps' r.1 a ∧ EntryFinRec ctx c A L e τ a ⦄ :=
  entryRunRec_record wf world place call

theorem EntryRunRec.exact {τ a} (h : EntryRunRec ctx w wid run τ a) : ARec.Rep w τ a := by
  obtain ⟨W, heap, ps, T, -, -, -, rep, -, fin⟩ := h
  exact finRec_exact rep fin

theorem EntryFinRec.exact {τ a} (h : EntryFinRec ctx c A L e τ a) : ARec.Rep (c.widening A L) τ a :=
  EntryRunRec.exact h

theorem EntryRunRec.reach {τ a} (h : EntryRunRec ctx w wid run τ a)
    (H : QueryDepthW.TS.Hyp w A L) (good : GoodP w A τ) : CntS.ReachRec w τ a := by
  obtain ⟨W, heap, ps, T, -, -, -, rep, fam, fin⟩ := h
  exact reachRec_finRec H rep fam (matCanon_of fam rep.table.2.1) τ good a fin

/-- The semantic properties used to count a record. In particular these hold
for a proposed inverse before allocating any of its destination IDs. -/
def ChargeableRecord (w : World) (A : Annotations) (τ : Place) (a : ARec) : Prop :=
  ARec.Rep w τ a ∧ (GoodP w A τ → CntS.ReachRec w τ a)

theorem EntryRunRec.chargeable {τ a} (h : EntryRunRec ctx w wid run τ a)
    (E : Env w A L) : ChargeableRecord w A τ a :=
  ⟨h.exact,h.reach E.hyp⟩

theorem ChargeableRecord.inverse {τ a ks} (E : Env w A L) (swaps : Ren.SwapsOk w ks τ)
    (h : ChargeableRecord w A (Ren.canonOf ks τ) a) :
    ChargeableRecord w A τ (Ren.materialize ks a) :=
  ⟨Ren.materialize_rep E.hyp E.openKey ks τ swaps h.1,
    fun good => Ren.materialize_reach ks τ swaps (h.2 (canonOf_good ks τ swaps good).1)⟩

/-- At the accepting entry even the zero bound holds for every choice and record relation. -/
theorem accepting_sup_zero (c : Ctx) (A : Annotations) (L : Limits) (e : Entry)
    (ch : Key → Key) (rec : Place → ARec → Prop) :
    FinLe (KSup .must (c.accepting A L) ch e.place rec) 0 := by
  have empty {τ : Place} (walk : SupWalk (c.accepting A L) τ) : False := by
    obtain ⟨p, f, unit, -⟩ := walk
    obtain ⟨k, rv, lookup, -⟩ := unit.reqFactor
    cases lookup
  refine ⟨∅, fun σ mem => ?_, by simp⟩
  rcases mem.2.2 with walk | ⟨τ, a, ens, walk, ha, image⟩ <;> exact (empty walk).elim

/-- A sufficient local origin at the widening entry. It concerns only records selected at
ensured supplied sizes. Each selected family may come from its own table and record. -/
theorem widening_sup_cost {c : Ctx} {A : Annotations} {L : Limits}
    {es : List Entry} {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}
    (setup : Setup c A L) {cells : Nat} (request : c.RequestCostWithin cells)
    (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (choice : ClassChoice (c.widening A L) ch)
    (exactRec : ∀ τ a, rec τ a → ARec.Rep (c.widening A L) τ a)
    (origin : ∀ τ a, rec τ a → GoodP (c.widening A L) A τ →
      CntS.ReachRec (c.widening A L) τ a) :
    FinLe (KSup .query (c.widening A L) ch e.place rec) (3 * Rreq c.prog A L.rows (cells / 24)) := by
  let w := c.widening A L
  let used := fun τ a => Ens .query w ch e.place τ ∧ rec τ a
  have size : SizeFams w used := by
    intro τ a Φ m u walk ha eq σ mem
    subst τ
    have good := (ids_good_ms setup total entry choice exactRec (ids_of_ens ha.1)).1
    exact Or.inl (size_family_eq (origin _ _ ha.2 good σ mem))
  have count := sup_count (k := .query) (ch := ch) (π₀ := e.place)
    (env_widening setup) request setup.intake.2.1 (N := L.rows) (le_refl _)
    (supRecs_of_rep (env_widening setup) (fun τ a (h : used τ a) => exactRec τ a h.2) size)
  apply count.mono
  intro σ mem
  refine ⟨?_, mem.2.1, ?_⟩
  · rcases mem.1 with h | h | ⟨τ, a, ens, ha, image⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact ids_of_image ens ⟨ens, ha⟩ image
  · rcases mem.2.2 with walk | ⟨τ, a, ens, walk, ha, image⟩
    · exact Or.inl walk
    · exact Or.inr ⟨τ, a, ens, walk, ⟨ens, ha⟩, image⟩

theorem widening_sup_of_size_origin {c : Ctx} {A : Annotations} {L : Limits}
    {es : List Entry} {e : Entry} {ch : Key → Key} {rec : Place → ARec → Prop}
    (setup : Setup c A L) (request : c.RequestRepresentable)
    (total : TotalLaw c (c.prog.bound A L.rows) es) (entry : e ∈ es)
    (choice : ClassChoice (c.widening A L) ch)
    (exactRec : ∀ τ a, rec τ a → ARec.Rep (c.widening A L) τ a)
    (origin : ∀ τ a, rec τ a → GoodP (c.widening A L) A τ →
      CntS.ReachRec (c.widening A L) τ a) :
    FinLe (KSup .query (c.widening A L) ch e.place rec) (3 * Rreq c.prog A L.rows) :=
  widening_sup_cost setup request.2.2.2.2.2.1 total entry choice exactRec origin

/-- The selected record supplies the finished witness for each of its family endpoints. -/
theorem widening_sup_entry {es : List Entry} {ch : Key → Key} (setup : Setup c A L)
    (request : c.RequestRepresentable) (total : TotalLaw c (c.prog.bound A L.rows) es)
    (entry : e ∈ es) (choice : ClassChoice (c.widening A L) ch) :
    FinLe (KSup .query (c.widening A L) ch e.place (EntryFinRec ctx c A L e))
      (3 * Rreq c.prog A L.rows) := by
  apply widening_sup_of_size_origin setup request total entry choice (fun _ _ h => h.exact)
  exact fun _ _ h => EntryRunRec.reach h (env_widening setup).hyp

end Lemma.Link.QueryTop
