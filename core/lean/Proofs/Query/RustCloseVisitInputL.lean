module
public import Proofs.Query.RoomLedgerWalkGlobReads
public import Proofs.Query.RoomCountPlaces
public import Proofs.Query.RustCloseVisitGlobal
public import Proofs.Query.RustCloseGlobalsL

/-! Visit origins and the ordered ledger operations before a global call. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Ir.FramesSitedProof Lemma.Link.RoomLedger

variable {nodes : List ir.program.Node} {Λ : Ledg} {ctx : eval.context.Ctx} {w : World}
  {A : Annotations} {L : Limits} {wid : Bool}

/-- A world of the run over the tables `G` is one over the tables `G'` that hold where `G` does. -/
theorem MStepL.mono_G {G G' : List Key → Prop} (hGG : ∀ T, G T → G' T)
    {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    {T T' : List Key} (h : MStepL nodes Λ ctx w wid G W heap ps T W' heap' ps' T') :
    MStepL nodes Λ ctx w wid G' W heap ps T W' heap' ps' T' :=
  ⟨{ h.toMStep with state := { h.state with run := hGG _ h.state.run } }, h.led, h.ok⟩

/-- `ensure` right in the ledger over the tables `G` is right over those of them that extend
`T0`. -/
theorem ensureAtL_restrict {G : List Key → Prop} {Ask : List Key → Place → Prop} {π : Place}
    (h : EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD G Ask π) (T0 : List Key) :
    EnsureAtL nodes Λ.P Λ.A Λ.N Λ.U Λ.heapB ctx w A wid Λ.SD (fun T => G T ∧ T0 <+: T) Ask π := by
  intro W0 heap0 ps0 T1 rs0 ob0 eg0 p hctx hreq hw hcs hl paid hgh hG hp hAsk hwait hwant hroom
  refine spec_mono (h W0 heap0 ps0 T1 rs0 ob0 eg0 p hctx hreq hw hcs hl
    (fun t pre run => paid t pre ⟨run,hG.2.trans pre⟩) hgh hG.1 hp hAsk hwait hwant
    hroom) ?_
  rintro r ⟨e1, e2, e3, e4, memo, e5, e6, e7, ps, T, rs, ob, eg, hps, hT, hGT, control, ⟨start,change,slot,lookup,history⟩, physical, slots, rest⟩
  exact ⟨e1, e2, e3, e4, memo, e5, e6, e7, ps, T, rs, ob, eg, hps, hT, ⟨hGT, hG.2.trans hT⟩,
    control, ⟨start,change,slot,lookup,(history.restrict hG.2).2⟩, physical,
    fun t pre run => slots t pre run.1, rest⟩

/-- **What the ledger needs of `World::global_reads`** (the call in `Machine::visit`, a named
premise like `WalkLedger`): from a world of the run over the tables `G` (closed under the roots met
by the global reads, `GoodMet`), the global demands of the member `l` of the definition `d` asked
for and right in the ledger, `global_reads` is a step of the world of the run, and its `Globals`
are those of `global_reads_spec` (`GlobalsRep`, `EdgesWf`, `PlacesWf`, `EdgesFirstMet`, the global
reads exactly those that the `Globals` hold), and every edge starts at the empty key or at a root of
the table. The keys that `globals` interns from them are objects of the universe when the tables of
the run are covered (`rootsCover_of`, `edgesCover_of`, rd-run-21). The `Globals` has at most `Sw`
edges and `Dc` places (rd-run-25, lc-run-21 finding 1: the rooms of `Machine::globals` hold only for
the `Globals` that `global_reads` returns, not for every one that stands for keys). -/
def GlobLedger (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) : Prop :=
  ∀ (G : List Key → Prop) (Ask : List Key → Place → Prop) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (T : List Key) (d l : Usize) (Dd : Definition)
    (m : MemberDecl), (∀ T', G T' → GoodMet w T') →
    MWorldL nodes Λ ctx w wid G W heap ps T .physical →
    w.ctx.prog.definitions[d.val]? = some Dd → Dd.member l.val = some m →
    (∀ T' R, G T' → GlobalRootAt w d.val l.val T' R → G (ins w T' R)) →
    ∀ inv : List Key → List Place → Prop, inv T ps → ResumeGlobal inv nodes Λ ctx w wid G Ask d.val l.val →
    (∀ T' σ, G T' → GlobalDem w d.val l.val σ → Ask T' σ) →
    eval.query.world.World.global_reads W heap d l ⦃ r => ∃ ps' T',
      MStepL nodes Λ ctx w wid G W heap ps T r.2.1 r.2.2 ps' T' .physical ∧
      ∃ P Es, GlobalsRep r.2.2 r.1 P Es ∧ EdgesWf w Es ∧ PlacesWf w ps' T' P Es ∧
        EdgesFirstMet w T' Es ∧ (∀ ρ, GlobalRead w d.val l.val ρ ↔ GlobalsHold ps' P Es ρ) ∧
        (∀ e ∈ Es, e.1 = [] ∨ e.1 ∈ T') ∧ Es.length ≤ Room.Sw Λ.P Λ.A Λ.N ∧
        P.length ≤ Room.Dc Λ.P Λ.A Λ.N ⦄

/-- **The open `given` at which `Machine::visit` calls `global_reads`** under the table `T` of the
run of the entry `π₀` (`visit_global_specL`: `hog`, `hπ`, `hu`, `hρ`, `hd`): an open `given` of the
member `l` of `d`, the canonical place of a place asked for under `T` (rw-run-7). -/
def OpenGivenAt (w : World) (π₀ : Place) (T : List Key) (d l : Nat) : Prop :=
  ∃ π ρ, OpenGiven w π ∧ π.frame.instance.definition = d ∧ (∃ fb, π.expr = .given l fb) ∧
    Asked w T π₀ ρ ∧ Done w T ρ π

/-- The source of a place actually met by close. A route uses the raw id of an own
read. The global branch meets the canonical id returned by the walk or its memo. -/
inductive VisitOrigin (w : World) (π₀ : Place) (T : List Key) : Place → Place → Prop where
  | entry {π} (hd : Done w T π₀ π) : VisitOrigin w π₀ T π₀ π
  | own {ρ π q σ} (src : VisitOrigin w π₀ T ρ π) (hr : MayReadOwn w π q)
      (hd : Done w T q σ) : VisitOrigin w π₀ T q σ
  | global {ρ π σ} (src : VisitOrigin w π₀ T ρ π) (hr : OpenRead w π σ)
      (hd : Done w T σ σ) : VisitOrigin w π₀ T σ σ

theorem VisitOrigin.prefix {π₀ ρ π : Place} {T Tf : List Key} (src : VisitOrigin w π₀ T ρ π)
    (hp : T <+: Tf) : VisitOrigin w π₀ Tf ρ π := by
  induction src with
  | entry hd => exact .entry (done_prefix hp hd)
  | own _ hr hd ih => exact .own ih hr (done_prefix hp hd)
  | global _ hr hd ih => exact .global ih hr (done_prefix hp hd)

theorem VisitOrigin.asked_done {π₀ ρ π : Place} {T : List Key} (src : VisitOrigin w π₀ T ρ π) :
    Asked w T π₀ ρ ∧ Done w T ρ π := by
  induction src with
  | entry hd => exact ⟨.entry, hd⟩
  | own _ hr hd ih => exact ⟨read_asked ih.1 ih.2 (Record.mayReadOwn_mayRead hr), hd⟩
  | global _ hr hd ih => exact ⟨.global ih.1 ih.2 hr hd, hd⟩

/-- Physical origins include slots omitted from the compressed result and slots
inherited from earlier calls. Direct walk allocations remain ensured under every
extending representative table. A retry turn identifies its first fresh index. -/
def GlobalPhysical (w : World) (entry : Place) (old out : List Place) (T : List Key) : Prop :=
  ∀ (i : Nat) π, out[i]? = some π → old[i]? = some π ∨
    ∀ Tf, T <+: Tf → GoodMet w Tf → RoomCount.Ens .query w (firstMet w Tf) entry π ∧
      Canon w (firstMet w Tf) 0 π π

/-- The state before one translated global lookup, in visit order. -/
structure GlobalVisitInput where
  world : eval.query.world.World
  heap : eval.heap.Heap
  slots : List Place
  table : List Key
  definition : Usize
  member : Usize

def GlobalVisitInput.Occurred (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (entry : Place) (v : GlobalVisitInput) : Prop :=
  v.world.ctx = ctx ∧ WorldRep nodes v.heap v.world w wid v.slots v.table ∧ GR w entry v.table ∧
  (∃ (Φ : Frame), ∃ fb raw, Φ.instance.definition = v.definition.val ∧
    OpenGiven w ⟨Φ,.given v.member.val fb⟩ ∧ VisitOrigin w entry v.table raw ⟨Φ,.given v.member.val fb⟩) ∧
  ∃ result, v.world.global_reads v.heap v.definition v.member = ok result ∧
    GlobalProduction w v.world v.heap v.definition v.member result

/-- The accounting operations a closure visit performs. The raw operand has
its actual visit origin, or is an own read of that origin's canonical place. -/
structure VisitLaws (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (entry : Place) (H : List GlobalVisitInput → List Key → List Place → Prop) : Prop where
  ordinary : ∀ {seen before after t tf p id}, GR w entry t → t <+: tf → before <+: after →
    (∃ raw π, VisitOrigin w entry t raw π ∧ (p = raw ∨ MayReadOwn w π p)) →
    EnsureProduction nodes ctx w wid (GR w entry) before after t tf id p →
    H seen t before → H seen tf after
  global : ∀ {seen after tf} (v : GlobalVisitInput), v.Occurred nodes ctx w wid entry →
    v.table <+: tf → v.slots <+: after → GlobalPhysical w entry v.slots after tf →
    H seen v.table v.slots → H (seen ++ [v]) tf after

def VisitSequence (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (entry : Place) (old : List Place) (T : List Key) (out : List Place) (final : List Key)
    (visits : List GlobalVisitInput) : Prop :=
  ∀ H, VisitLaws nodes ctx w wid entry H → ∀ seen, H seen T old → H (seen ++ visits) final out

def VisitTransfer (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (wid : Bool) (entry : Place) (old : List Place) (T : List Key) (out : List Place) (final : List Key) : Prop :=
  ∃ visits, VisitSequence nodes ctx w wid entry old T out final visits

theorem VisitTransfer.trans {old t mid u out f}
    (a : VisitTransfer nodes ctx w wid entry old t mid u)
    (b : VisitTransfer nodes ctx w wid entry mid u out f) :
    VisitTransfer nodes ctx w wid entry old t out f := by
  obtain ⟨xs,first⟩ := a
  obtain ⟨ys,second⟩ := b
  exact ⟨xs ++ ys,fun H law seen prior => by
    simpa only [List.append_assoc] using second H law _ (first H law seen prior)⟩

end Lemma.Link.QueryClose
