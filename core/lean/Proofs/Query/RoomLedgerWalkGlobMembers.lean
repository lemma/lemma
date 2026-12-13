module
public import Proofs.Query.RoomLedgerReadSlots
public import Proofs.Query.RoomLedgerWalkGlobApps

/-! The room of the walks, route B, layer 5 (rw-run-4, job 2): **the rows of the members of a
canonical instance of the global walk in the ledger** (`first_rows_L`, `global_rows_L`,
`global_member_rows_L`: the ports of `first_rows_spec`, `global_rows_spec` and
`global_member_rows_spec`).

The world keeps its ledger (`WS`) in place of the bound of the load; the rows of one member are
distinct instances (`row_children_W`), so at most `N + 1` (`rowInsts_le`), and the rows of the
members of a definition at most `rowLists` times that. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld


open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room Lemma.Link.RoomCount

variable {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : WalkBudget}
  {heapB : eval.heap.Heap} {w : World} {wid : Bool} {T : List Key} {rs : Runs}

/-- What the rows of the member of the label `l` of the instance `I` give in the ledger
(`GMemPost` with `WS` for the load): when `Go`, the rows of its list, distinct instances, each
reading finished places, and its list in `mine`; else nothing. -/
def GMemPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : WalkBudget)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (I : Instance) (l : Nat)
    (Go : Prop) (mine : eval.query.table.IdSet)
    (q : core.result.Result (alloc.vec.Vec eval.query.world.Reached) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet) : Prop :=
  ∃ ps', WS nodes P A N U heapB w wid T rs W heap ps q.2.1 q.2.2.1 ps' ∧
    (∀ r, q.1 = .Ok r →
      Covers nodes q.2.2.1 ps' (fun J => Go ∧ RowOf w I l none J) r.val ∧
      r.val.length ≤ q.2.2.1.cells.val.length ∧
      (∀ y ∈ r.val, ∀ J, InstanceRep nodes q.2.2.1 y.«instance».val J → ∀ ρ,
        Holds ps' y.reads ρ → RowRd w I l none (fun _ => False) J ρ) ∧
      (∀ J ρ, Go → RowRd w I l none (fun _ => False) J ρ →
        ∃ y ∈ r.val, InstanceRep nodes q.2.2.1 y.«instance».val J ∧ Holds ps' y.reads ρ) ∧
      (∀ y ∈ r.val, ReadsFin q.2.1 y.reads) ∧
      ReadsOk ps' q.2.2.2 ∧ (∀ ρ, Holds ps' q.2.2.2 ρ ↔ Holds ps mine ρ ∨
        (Go ∧ ∃ D m, w.ctx.prog.definitions[I.definition]? = some D ∧ D.member l = some m ∧
          w.RowsRead I l m ∧ ρ = ⟨I.frame l, m.expr⟩)) ∧
      ∃ Js : List Instance, Js.Nodup ∧ r.val.length ≤ Js.length ∧
        ∀ J ∈ Js, Go ∧ RowOf w I l none J) ∧
    (∀ e, q.1 = .Err e → ReadsOk ps' q.2.2.2 ∧ ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Go ∧ RowDem w I l σ ∧
      Unfin q.2.1 ps' σ)

theorem memPostL_congr {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {I : Instance} {l : Nat} {Go Go' : Prop} (hG : Go ↔ Go') {mine : eval.query.table.IdSet}
    {q : core.result.Result (alloc.vec.Vec eval.query.world.Reached) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet}
    (h : GMemPostL nodes P A N U heapB w wid T rs W heap ps I l Go mine q) :
    GMemPostL nodes P A N U heapB w wid T rs W heap ps I l Go' mine q := by
  rw [← propext hG]; exact h

/-- Nothing, when the member is not walked. -/
theorem memPostL_none {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {I : Instance} {l : Nat} {Go : Prop} (hG : ¬ Go) {mine : eval.query.table.IdSet}
    (hw : WfHeap nodes heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    (hcs : CellsSmall heap) (hmine : ReadsOk ps mine) :
    GMemPostL nodes P A N U heapB w wid T rs W heap ps I l Go mine
      (.Ok (alloc.vec.Vec.new _), W, heap, mine) := by
  refine ⟨ps, WS.refl hw h hcs, fun r hr => ?_, fun e he => (by cases he)⟩
  injection hr with hr
  subst hr
  refine ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx, fun J hJ => absurd hJ.1 hG⟩,
    by simp, fun y hy => by simp at hy, fun J ρ hg => absurd hg hG, fun y hy => by simp at hy,
    hmine, fun ρ => ?_, [], List.nodup_nil, by simp, fun J hJ => by simp at hJ⟩
  exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h' => absurd h'.1 hG)⟩

/-- **`World::first_rows` in the ledger** of the label `l` of a canonical instance `i` (`I`): when
`lead`, its rows (`lead_rows`, `row_children_W` from a state that reads nothing) and its list in
`mine`. -/
theorem first_rows_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) (plan : P.queryRoom A N ≤ roomCap) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    {i : Usize} {I : Instance} (hI : InstanceRep nodes heap i.val I) {l : Usize}
    (hl : l.val < nameLimit) (lead : Bool) {mine : eval.query.table.IdSet}
    (hmine : ReadsOk ps mine) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (hU : lead = true → RowsCover U w T I l.val) (hAI : ∃ κ rs, AInstanceAt w κ I rs) :
    eval.query.world.World.first_rows W heap i l lead mine ⦃ fun q =>
      FirstWork RowRun W heap i l lead mine q ∧ GMemPostL nodes P A N U heapB w wid T rs W heap ps I l.val (lead = true) mine q ⦄ := by
  unfold eval.query.world.World.first_rows
  cases lead with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact ⟨.inl ⟨rfl,rfl⟩,memPostL_none (by simp) hw h hcs hmine⟩
  | true =>
    simp only [↓reduceIte]
    have hU' := hU rfl
    step with with_call (rows_place_W hf hwe hc.nodes hc.agree hw hcs h hreq hI hl hroom hU') as
      ⟨o, heap1, placeCall,hS1, hRP⟩
    cases o with
    | none =>
      dsimp only
      rw [spec_ok]
      refine ⟨.inr (.inl ⟨_,rfl,rowsAbsent placeCall (walkCounts plan hf hS1.wl hS1.stp.wf).1,rfl⟩),ps, hS1, fun r hr => ?_, fun e he => (by cases he)⟩
      injection hr with hr
      subst hr
      refine ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx, fun J hJ => ?_⟩, by simp,
        fun y hy => by simp at hy, fun J ρ _ hJ => ?_, fun y hy => by simp at hy,
        readsOk_mono hS1.stp.pre hmine, fun ρ => ?_, [], List.nodup_nil, by simp,
        fun J hJ => by simp at hJ⟩
      · obtain ⟨-, D, m, t, hD, hm, hRR, -⟩ := hJ
        exact absurd hRR (hRP D m hD hm)
      · obtain ⟨D, m, t, hD, hm, hRR, -⟩ := hJ
        exact absurd hRR (hRP D m hD hm)
      · rw [holds_iff hS1.stp.pre hmine]
        refine ⟨fun h => Or.inl h, fun h => h.elim id ?_⟩
        rintro ⟨-, D, m, hD, hm, hRR, -⟩
        exact absurd hRR (hRP D m hD hm)
    | some lp =>
      dsimp only
      obtain ⟨D, m, hD, hm, hRR, hpp⟩ := hRP
      have hπU : WalkSlot U ⟨I.frame l.val, m.expr⟩ := (hU'.2 D m hD hm hRR).2
      unfold eval.query.world.World.lead_rows
      have hmine1 := readsOk_mono hS1.stp.pre hmine
      refine spec_bind (with_call (insert_id_W hf hwe hS1.stp.wf hS1.small hS1.wl hpp hπU hmine1 hroom)) ?_
      rintro ⟨W2, mine2⟩ ⟨ins,ps2, hS2, hro, j, xs, xs', hxs, hxs', hj, hmem⟩
      dsimp only at hS2 hro hxs' hj
      have hmine2 : ∀ ρ, Holds ps2 mine2 ρ ↔ Holds ps mine ρ ∨ ρ = ⟨I.frame l.val, m.expr⟩ :=
        fun ρ => by
          rw [holds_insert (s := mine2) (a := mine)
            (fun x => by rw [idsOf_eq hxs', idsOf_eq hxs]; exact hmem x) hj,
            holds_iff (hS1.trans hS2).stp.pre hmine]
      refine spec_bind (with_call idSet_new_spec) ?_
      rintro is ⟨fresh,his⟩
      have hI2 := gv_instanceRep_ext (hS1.trans hS2).stp.ext hI
      have hc2 : WCtx nodes W2.ctx w := by rw [hS2.stp.ctx, hS1.stp.ctx]; exact hc
      have hreq2 : RequestRep heap1 W2.ctx.request w.ctx.req := by
        rw [hS2.stp.ctx, hS1.stp.ctx]
        exact gv_requestRep_ext (heapExtends_trans hS1.stp.ext hS2.stp.ext) hreq
      refine spec_bind (with_call (row_children_W E h64 hf hwe hc2
        (s := { «instance» := i, reads := is }) hreq2 hS2.stp.wf hS2.small hS2.wl hI2
        ⟨[], his, by simp⟩ hl none hroom hU' hAI)) ?_
      rintro ⟨r, W3, heap3⟩ ⟨rowCall,run,⟨ps3, hS3, hok, herr⟩, hrf⟩
      dsimp only at hS3 hok herr hrf
      show (ok (r, W3, heap3, mine2) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      have hS := (hS1.trans hS2).trans hS3
      refine ⟨.inr (.inr ⟨lp,heap1,W2,is,rfl,
        rowsMade placeCall (walkCounts plan hf hS1.wl hS1.stp.wf).1,ins,fresh,rowCall,run plan⟩),
        ps3, hS, fun r' hr' => ?_, fun e he => ?_⟩
      · subst hr'
        obtain ⟨⟨hrs, hsnd, hcmp⟩, hlen, hrd, hcm, Js, hJnd, hJl, hJs⟩ := hok _ rfl
        refine ⟨⟨hrs, fun y hy => ?_, fun J hJ => hcmp J hJ.2⟩, hlen,
          fun y hy J hJ ρ hρ => rowRd_none (holds_empty his) (hrd y hy J hJ ρ hρ),
          fun J ρ _ hJ => ?_, fun y hy => readsFin_of his (hrf _ rfl y hy),
          readsOk_mono hS3.stp.pre hro, fun ρ => ?_, Js, hJnd, hJl,
          fun J hJ => ⟨trivial, hJs J hJ⟩⟩
        · obtain ⟨J, hJ, hJr⟩ := hsnd y hy
          exact ⟨J, hJ, trivial, hJr⟩
        · obtain ⟨D', m', t, h1, h2, h3, h4, h5, h6, h7⟩ := hJ
          refine hcm J ρ ⟨D', m', t, h1, h2, h3, h4, h5, h6, ?_⟩
          rcases h7 with h | h | h
          · exact h.elim
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rw [holds_iff hS3.stp.pre hro, hmine2 ρ]
          constructor
          · rintro (h | rfl)
            · exact Or.inl h
            · exact Or.inr ⟨trivial, D, m, hD, hm, hRR, rfl⟩
          · rintro (h | ⟨-, D', m', hD', hm', -, rfl⟩)
            · exact Or.inl h
            · rw [hD] at hD'; cases hD'; rw [hm] at hm'; cases hm'; exact Or.inr rfl
      · obtain ⟨σ, hσ, hdem, hu⟩ := herr e he
        exact ⟨readsOk_mono hS3.stp.pre hro,σ, hσ, trivial, hdem, hu⟩

/-- **`World::global_rows` in the ledger** of the member at `mi` (`mm`) of the definition `D` of a
canonical instance `i` (`I`). -/
theorem global_rows_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) (plan : P.queryRoom A N ≤ roomCap) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB) (hwe : WfExprs nodes)
    {W : eval.query.world.World} (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place}
    (hw : WfHeap nodes heap) (hcs : CellsSmall heap) (h : WalkState nodes P A N U heapB w wid T rs W heap ps)
    {i : Usize} {I : Instance} (hI : InstanceRep nodes heap i.val I) {D : Definition}
    (hD : w.ctx.prog.definitions[I.definition]? = some D) {mi : Usize} {mm : MemberDecl}
    (hmm : D.members[mi.val]? = some mm) (hl : mm.label < nameLimit) (atSite : Bool)
    (leads : Slice Bool) {mine : eval.query.table.IdSet} (hmine : ReadsOk ps mine)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (hU : MemGo leads.val atSite D mi.val mm → RowsCover U w T I mm.label)
    (hAI : ∃ κ rs, AInstanceAt w κ I rs) :
    eval.query.world.World.global_rows W heap i mi atSite leads mine ⦃ fun q =>
      MemberWork RowRun W heap i mi atSite leads mine q ∧
      GMemPostL nodes P A N U heapB w wid T rs W heap ps I mm.label
        (MemGo leads.val atSite D mi.val mm) mine q ⦄ := by
  unfold eval.query.world.World.global_rows
  step with with_call (gv_instance_definition hI) as ⟨d, defCall,hd⟩
  have hD' : w.ctx.prog.definitions[d.val]? = some D := by rw [hd.1]; exact hD
  have hmi : mi.val < D.members.length := (List.getElem?_eq_some_iff.mp hmm).1
  refine spec_bind (with_call (member_at_spec hc.agree.prog hc.agree.tables d mi hD' hmi leads)) ?_
  rintro ⟨label, lead, first⟩ ⟨memberCall,mm', hmm', hlab, hlead, hfirst⟩
  rw [hmm] at hmm'
  cases hmm'
  dsimp only at hlab hlead hfirst ⊢
  have hlv : label.val < nameLimit := by rw [hlab]; exact hl
  have hcast : ∀ Go : Prop, GMemPostL nodes P A N U heapB w wid T rs W heap ps I label.val
      Go mine = GMemPostL nodes P A N U heapB w wid T rs W heap ps I mm.label Go mine :=
    fun Go => by rw [hlab]
  cases first with
  | false =>
    show (if false = true then (if atSite = true then W.first_rows heap i label lead mine
      else W.first_rows heap i label false mine)
      else ok (core.result.Result.Ok (alloc.vec.Vec.new _), W, heap, mine)) ⦃ _ ⦄
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨⟨_,_,_,_,defCall,memberCall,.inl ⟨rfl,rfl⟩⟩,memPostL_none (fun hG => ?_) hw h hcs hmine⟩
    exact absurd (hfirst.mpr hG.2.2) (by simp)
  | true =>
    show (if true = true then (if atSite = true then W.first_rows heap i label lead mine
      else W.first_rows heap i label false mine)
      else ok (core.result.Result.Ok (alloc.vec.Vec.new _), W, heap, mine)) ⦃ _ ⦄
    simp only [↓reduceIte]
    cases atSite with
    | true =>
      have hU' : lead = true → RowsCover U w T I label.val := fun hle => by
        rw [hlab]; exact hU ⟨rfl, hlead.mp hle, hfirst.mp rfl⟩
      refine spec_mono (first_rows_L E plan h64 hf hwe hc hreq hw hcs h hI hlv lead hmine hroom hU'
        hAI) ?_
      rintro q ⟨work,hq⟩
      refine ⟨⟨_,_,_,_,defCall,memberCall,.inr ⟨rfl,work⟩⟩,?_⟩
      rw [hcast] at hq
      refine memPostL_congr ?_ hq
      exact ⟨fun h => ⟨rfl, hlead.mp h, hfirst.mp rfl⟩, fun h => hlead.mpr h.2.1⟩
    | false =>
      refine spec_mono (first_rows_L E plan h64 hf hwe hc hreq hw hcs h hI hlv false hmine hroom
        (fun hle => by cases hle) hAI) ?_
      rintro q ⟨work,hq⟩
      refine ⟨⟨_,_,_,_,defCall,memberCall,.inr ⟨rfl,work⟩⟩,?_⟩
      rw [hcast] at hq
      refine memPostL_congr ?_ hq
      exact ⟨fun h => absurd h (by simp), fun h => absurd h.1 (by simp)⟩

/-! ## `global_member_rows` -/

/-- A member whose rows a path may pass: a `given` list of rows or of instances of one definition
(the members `rowLists` counts). -/
def RowList (m : MemberDecl) : Prop :=
  ∃ dd, m.expr.IsGiven ∧ (m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))

theorem rowLists_eq {P : Program} {q : Nat} {D : Definition} (hD : P.definitions[q]? = some D) :
    rowLists P q = (D.members.filter fun m => decide (RowList m)).length := by
  unfold rowLists RowList
  rw [hD]

/-- The rows of one member walked are at most `N + 1`, and none when it is not a list of rows. -/
theorem memRows_le (E : Demand.Env w A L) {I : Instance} (hWI : WalkInst w I) {D : Definition}
    (hD : w.ctx.prog.definitions[I.definition]? = some D) {leads : List Bool} {atSite : Bool}
    {mi : Nat} {mm : MemberDecl} (hmm : D.members[mi]? = some mm) {Js : List Instance}
    (hnd : Js.Nodup) (hJs : ∀ J ∈ Js, MemGo leads atSite D mi mm ∧ RowOf w I mm.label none J) :
    Js.length ≤ (if RowList mm then 1 else 0) * (L.rows + 1) := by
  cases Js with
  | nil => simp
  | cons J Js' =>
    have hgo := (hJs J (by simp)).1
    obtain ⟨f, hty, -, hg⟩ := hgo.2.1
    have hrl : RowList mm := ⟨f, hg, hty⟩
    obtain ⟨⟨rs, hai⟩, hs⟩ := hWI
    have := rowInsts_le E hai hs hD (member_of_memGo hmm hgo) hty hg hnd
      (fun J' hJ' => (hJs J' hJ').2)
    simpa [hrl] using this

/-- The invariant of the loop of `global_member_rows` in the ledger. -/
def MRInvL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : WalkBudget)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs) (Nr : Nat)
    (i count : Usize) (leads : Slice Bool) (atSite : Bool) (D : Definition) (I : Instance)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (mine0 : eval.query.table.IdSet)
    (q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet ×
      alloc.vec.Vec eval.query.world.Reached × Usize) : Prop :=
  ∃ ps', q.2.2.2.2.val ≤ D.members.length ∧
    WS nodes P A N U heapB w wid T rs W0 heap0 ps0 q.1 q.2.1 ps' ∧
    q.2.2.2.1.val.length ≤
      ((D.members.take q.2.2.2.2.val).filter fun m => decide (RowList m)).length * (Nr + 1) ∧
    RowPrefix W0 heap0 i atSite leads mine0 count q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧
    MRFacts nodes w leads.val atSite D I ps0 mine0 q.1 q.2.1 ps' q.2.2.1 q.2.2.2.1.val q.2.2.2.2.val

/-- At a failed member the local vector is discarded. Its exact state is
the input of the terminating generated body call. -/
def RowStop (W : eval.query.world.World) (heap : eval.heap.Heap) (i d : Usize)
    (atSite : Bool) (leads : Slice Bool) (initial : eval.query.table.IdSet) (ps : List Place) (r : core.result.Result (alloc.vec.Vec eval.query.world.Reached)
    eval.outcome.Place × eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet)
    (ch : alloc.vec.Vec eval.query.world.Reached) : Prop :=
  ReadsOk ps r.2.2.2 ∧ ReadsAll ps ch.val ∧
    ∃ count V h prior k, eval.query.world.member_count W.ctx d = ok count ∧
      RowPrefix W heap i atSite leads initial count V h prior ch k ∧
      eval.query.world.World.global_member_rows_loop.body i atSite leads count V h prior ch k =
        ok (.done r) ∧ ReadsOk ps prior

def MRPostL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : WalkBudget)
    (heapB : eval.heap.Heap) (w : World) (wid : Bool) (T : List Key) (rs : Runs) (Nr : Nat)
    (i d : Usize) (leads : Slice Bool) (atSite : Bool) (D : Definition) (I : Instance)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (mine0 : eval.query.table.IdSet)
    (r : core.result.Result (alloc.vec.Vec eval.query.world.Reached) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet) : Prop :=
  ∃ ps', WS nodes P A N U heapB w wid T rs W0 heap0 ps0 r.2.1 r.2.2.1 ps' ∧
    (∀ out, r.1 = .Ok out →
      out.val.length ≤ (D.members.filter fun m => decide (RowList m)).length * (Nr + 1) ∧
      MRFacts nodes w leads.val atSite D I ps0 mine0 r.2.1 r.2.2.1 ps' r.2.2.2 out.val
        D.members.length) ∧
    (∀ e, r.1 = .Err e → (∃ ch, RowStop W0 heap0 i d atSite leads mine0 ps' r ch ∧
      ch.val.length ≤ (D.members.filter fun m => decide (RowList m)).length * (Nr + 1)) ∧
      MRErr nodes w leads.val atSite D I r.2.1 r.2.2.1 ps' e)

/-- **The loop of `World::global_member_rows` in the ledger**: over the members of the definition
`D` of a canonical instance `i` (`I`, a walked instance), the rows of each member walked
(`global_rows_L`), at most `N + 1` per list of rows, or the place one of them needs. -/
theorem global_member_rows_loop_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) (plan : P.queryRoom A N ≤ roomCap)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {W0 : eval.query.world.World} (hc : WCtx nodes W0.ctx w)
    {heap0 : eval.heap.Heap} (hreq : RequestRep heap0 W0.ctx.request w.ctx.req) {ps0 : List Place}
    (hw0 : WfHeap nodes heap0) (hcs0 : CellsSmall heap0)
    (h0 : WalkState nodes P A N U heapB w wid T rs W0 heap0 ps0) {i : Usize}
    {I : Instance} (hI : InstanceRep nodes heap0 i.val I) (hWI : WalkInst w I) {D : Definition}
    (hD : w.ctx.prog.definitions[I.definition]? = some D)
    (hnl : ∀ mm ∈ D.members, mm.label < nameLimit) (atSite : Bool) (leads : Slice Bool)
    {mine0 : eval.query.table.IdSet} (hmine0 : ReadsOk ps0 mine0) {count : Usize}
    {d : Usize} (countCall : eval.query.world.member_count W0.ctx d = ok count)
    (hcount : count.val = D.members.length) (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (hcap : rowLists w.ctx.prog I.definition * (L.rows + 1) + 2 * S P A N + 2 ≤ Usize.max)
    (hU : ∀ mi mm, D.members[mi]? = some mm → MemGo leads.val atSite D mi mm →
      RowsCover U w T I mm.label) :
    eval.query.world.World.global_member_rows_loop W0 heap0 i atSite leads mine0
      (alloc.vec.Vec.new _) count 0#usize ⦃ fun q =>
      MemberHistory W0 heap0 i atSite leads mine0 count
          (rowLists w.ctx.prog I.definition * (L.rows + 1)) q ∧
      MRPostL nodes P A N U heapB w wid T rs L.rows i d leads atSite D I W0 heap0 ps0 mine0 q ⦄ := by
  set NM := D.members.length with hNM
  have hAI : ∃ κ rs, AInstanceAt w κ I rs := ⟨_, hWI.1⟩
  have hRL := rowLists_eq hD
  unfold eval.query.world.World.global_member_rows_loop
  apply Lemma.Machine.history
    (measure := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet ×
      alloc.vec.Vec eval.query.world.Reached × Usize => NM + 1 - q.2.2.2.2.val)
    (inv := MRInvL nodes P A N U heapB w wid T rs L.rows i count leads atSite D I W0 heap0 ps0 mine0)
  · rintro ⟨W, heap, mine, ch, k⟩ ⟨ps, hk, hS, hcl, prefixRows, hrs, hsnd, hcmR, hcmp, hfin, hro, hH⟩
    dsimp only at hk hS hcl prefixRows hrs hsnd hcmR hcmp hfin hro hH ⊢
    have capReads := (walkCounts plan hf hS.wl hS.stp.wf).2
    have readNow : SmallReads mine := ⟨ps,capReads,hro⟩
    have part : PartialReads (rowLists w.ctx.prog I.definition * (L.rows + 1)) ch := by
      rw [hRL]
      exact ⟨hcl.trans (Nat.mul_le_mul_right _ ((List.take_sublist _ _).filter _).length_le),
        ps,capReads,hrs⟩
    unfold eval.query.world.World.global_member_rows_loop.body
    by_cases hlt : k < count
    · simp only [hlt, ↓reduceIte]
      have hk' : k.val < NM := by rw [← hcount]; simpa using hlt
      obtain ⟨mm, hmm⟩ : ∃ mm, D.members[k.val]? = some mm := ⟨_, List.getElem?_eq_getElem hk'⟩
      have hc' : WCtx nodes W.ctx w := hS.stp.ctx ▸ hc
      have hreq' : RequestRep heap W.ctx.request w.ctx.req := by
        rw [hS.stp.ctx]; exact gv_requestRep_ext hS.stp.ext hreq
      have hI' := gv_instanceRep_ext hS.stp.ext hI
      refine spec_bind (with_call (global_rows_L E plan h64 hf hwe hc' hreq' hS.stp.wf hS.small hS.wl hI' hD hmm
        (hnl mm (List.mem_of_getElem? hmm)) atSite leads hro hroom (hU k.val mm hmm) hAI)) ?_
      rintro ⟨r, W1, heap1, mine1⟩ ⟨rowCall,work,ps1, hS1, hok, herr⟩
      dsimp only at hS1 hok herr ⊢
      cases r with
      | Err e =>
        simp only [uncurry_apply_pair]
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨⟨prefixRows,readNow,part,.inr ⟨_,_,_,_,rowCall,work,rfl⟩⟩,ps1, hS.trans hS1, fun o ho => (by cases ho), fun e' he' => ?_⟩
        injection he' with he'
        subst he'
        obtain ⟨mineOk,σ, hσ, hgo, hdem, hu⟩ := herr e rfl
        refine ⟨⟨ch,⟨mineOk,readsAll_mono hS1.stp.pre hrs,count,W,heap,mine,k,countCall,prefixRows,?_,
          readsOk_mono hS1.stp.pre hro⟩,hcl.trans (Nat.mul_le_mul_right _
            ((List.take_sublist _ _).filter _).length_le)⟩,σ,hσ,⟨mm,⟨k.val,hk',hmm,hgo⟩,hdem⟩,hu⟩
        simp only [eval.query.world.World.global_member_rows_loop.body,hlt,↓reduceIte,rowCall,
          bind_ok,uncurry_apply_pair,branch_err',from_residual_err']
      | Ok val =>
        simp only [uncurry_apply_pair]
        rw [branch_ok', bind_ok]
        obtain ⟨⟨hrs1, hsnd1, hcmp1⟩, hlen1, hrd1, hcm1, hfin1, hro1, hH1, Js, hJnd, hJl, hJs⟩ :=
          hok val rfl
        have hdr : (alloc.vec.Vec.deref val).val = val.val := by simp [alloc.vec.Vec.deref]
        have hcp := wl_cells_places hf hS1.wl hS1.stp.wf
        have hcnt1 := hJl.trans (memRows_le E hWI hD hmm hJnd hJs)
        have htk : ((D.members.take (k.val + 1)).filter fun m => decide (RowList m)).length =
            ((D.members.take k.val).filter fun m => decide (RowList m)).length +
              if RowList mm then 1 else 0 := filter_take_succ RowList hmm
        have htkl : ((D.members.take (k.val + 1)).filter fun m => decide (RowList m)).length ≤
            rowLists w.ctx.prog I.definition := by
          rw [hRL]
          exact ((List.take_sublist _ _).filter _).length_le
        have hchB : ch.val.length + val.val.length ≤ rowLists w.ctx.prog I.definition * (L.rows + 1) := by
          have h1 : ch.val.length + val.val.length ≤
              ((D.members.take (k.val + 1)).filter fun m => decide (RowList m)).length * (L.rows + 1) := by
            rw [htk, Nat.add_mul]; omega
          exact h1.trans (Nat.mul_le_mul_right _ htkl)
        refine spec_bind (with_call (push_reached_spec (ps := ps1) ch (alloc.vec.Vec.deref val)
          (by rw [hdr]; exact hrs1) (by rw [hdr]; omega))) ?_
        rintro ch1 ⟨push,ys, hch1, hys⟩
        rw [hdr] at hys
        obtain ⟨k2, hk2, hk2v⟩ := usize_add_ok (x := k) (y := 1#usize)
          (by have : k.val + 1 ≤ count.val := by omega
              scalar_tac)
        have hk2' : k2.val = k.val + 1 := by simpa using hk2v
        rw [hk2, bind_ok, spec_ok]
        have hgoD : ∀ D' m, w.ctx.prog.definitions[I.definition]? = some D' →
            D'.member mm.label = some m → D.member mm.label = some m := by
          intro D' m h1 h2; rw [hD] at h1; cases h1; exact h2
        have hrsch : ∀ y ∈ ch.val, ReadsOk ps y.reads := hrs
        refine ⟨⟨prefixRows,readNow,part,.inr ⟨_,_,_,_,rowCall,work,ch1,k2,push,rfl⟩⟩,
          ⟨ps1, by dsimp only; omega, hS.trans hS1, ?_, prefixRows.next hlt rowCall push hk2, ?_, ?_, ?_, ?_, ?_, hro1, ?_⟩,
          by dsimp only; omega⟩
        · -- the count
          show ch1.val.length ≤ _
          rw [hch1, List.length_append, hys.length_eq, hk2', htk, Nat.add_mul]
          omega
        · -- reads ok
          intro y hy
          rw [hch1] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact readsOk_mono hS1.stp.pre (hrs y hy)
          · obtain ⟨a, ha, hya⟩ := forall₂_mem_left hys hy
            exact sameState_readsOk hya (hrs1 a ha)
        · -- each child
          intro y hy
          rw [hch1] at hy
          rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨mm', hat, J, hJ, hro', hrr⟩ := hsnd y hy
            refine ⟨mm', gmemAt_le (by rw [hk2']; omega) hat, J,
              gv_instanceRep_ext hS1.stp.ext hJ, hro',
              fun ρ hρ => hrr ρ ((holds_iff hS1.stp.pre (hrsch y hy)).mp hρ)⟩
          · obtain ⟨a, ha, hya⟩ := forall₂_mem_left hys hy
            obtain ⟨J, hJ, hgo, hJr⟩ := hsnd1 a ha
            refine ⟨mm, ⟨k.val, by rw [hk2']; omega, hmm, hgo⟩, J, hya.1 ▸ hJ, hJr, fun ρ hρ => ?_⟩
            exact hrd1 a ha J hJ ρ ((sameState_holds hya ρ).mp hρ)
        · -- reads complete
          intro mm' J ρ hat hrr
          rw [hk2', gmemAt_succ hmm] at hat
          rw [hch1]
          rcases hat with hat | ⟨rfl, hgo⟩
          · obtain ⟨y, hy, hJ, hρ⟩ := hcmR mm' J ρ hat hrr
            exact ⟨y, List.mem_append_left _ hy, gv_instanceRep_ext hS1.stp.ext hJ,
              holds_mono hS1.stp.pre hρ⟩
          · obtain ⟨a, ha, hJ, hρ⟩ := hcm1 J ρ hgo hrr
            obtain ⟨y, hy, hya⟩ := forall₂_mem_right hys ha
            exact ⟨y, List.mem_append_right _ hy, hya.1 ▸ hJ, (sameState_holds hya ρ).mpr hρ⟩
        · -- rows complete
          intro mm' J hat hJ
          rw [hk2', gmemAt_succ hmm] at hat
          rw [hch1]
          rcases hat with hat | ⟨rfl, hgo⟩
          · obtain ⟨y, hy, hJy⟩ := hcmp mm' J hat hJ
            exact ⟨y, List.mem_append_left _ hy, gv_instanceRep_ext hS1.stp.ext hJy⟩
          · obtain ⟨a, ha, hJa⟩ := hcmp1 J ⟨hgo, hJ⟩
            obtain ⟨y, hy, hya⟩ := forall₂_mem_right hys ha
            exact ⟨y, List.mem_append_right _ hy, hya.1 ▸ hJa⟩
        · -- finished reads
          intro y hy
          rw [hch1] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact readsFin_mono hS1.stp.keeps.1.1.1 (hfin y hy)
          · obtain ⟨a, ha, hya⟩ := forall₂_mem_left hys hy
            exact sameState_readsFin hya (hfin1 a ha)
        · -- mine
          intro ρ
          rw [hH1 ρ, hH ρ]
          constructor
          · rintro ((h | ⟨mm', hat, hrest⟩) | ⟨hgo, D', m, hD', hm', hRR, rfl⟩)
            · exact Or.inl h
            · exact Or.inr ⟨mm', gmemAt_le (by rw [hk2']; omega) hat, hrest⟩
            · exact Or.inr ⟨mm, ⟨k.val, by rw [hk2']; omega, hmm, hgo⟩, m, hgoD D' m hD' hm',
                by rw [hD] at hD'; cases hD'; exact hRR, rfl⟩
          · rintro (h | ⟨mm', hat, m, hm', hRR, rfl⟩)
            · exact Or.inl (Or.inl h)
            · rw [hk2', gmemAt_succ hmm] at hat
              rcases hat with hat | ⟨rfl, hgo⟩
              · exact Or.inl (Or.inr ⟨mm', hat, m, hm', hRR, rfl⟩)
              · exact Or.inr ⟨hgo, D, m, hD, hm', hRR, rfl⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : k.val = NM := by
        have : ¬ k.val < count.val := by simpa using hlt
        omega
      rw [hie] at hcl hsnd hcmR hcmp hH
      rw [List.take_of_length_le (by omega)] at hcl
      refine ⟨⟨prefixRows,readNow,part,.inl hlt⟩,ps, hS, fun o ho => ?_, fun e he => (by cases he)⟩
      injection ho with ho
      subst ho
      exact ⟨hcl, hrs, hsnd, hcmR, hcmp, hfin, hro, hH⟩
  · refine ⟨ps0, by simp, WS.refl hw0 h0 hcs0, by simp, .start, fun y hy => by simp at hy,
      fun y hy => by simp at hy, fun mm J ρ hat => ?_, fun mm J hat => ?_, fun y hy => by simp at hy,
      hmine0, fun ρ => ?_⟩
    · obtain ⟨mi, hmi, -⟩ := hat; simp at hmi
    · obtain ⟨mi, hmi, -⟩ := hat; simp at hmi
    · refine ⟨Or.inl, fun h => h.elim id ?_⟩
      rintro ⟨mm, ⟨mi, hmi, -⟩, -⟩
      simp at hmi

/-- **`World::global_member_rows` in the ledger** (`global_member_rows_loop_L`). -/
theorem global_member_rows_L {A' : Annotations} {L : Limits} (E : Demand.Env w A' L) (plan : P.queryRoom A N ≤ roomCap)
    {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1) (hf : UnivFits P A N U Dr heapB)
    (hwe : WfExprs nodes) {W0 : eval.query.world.World} (hc : WCtx nodes W0.ctx w)
    {heap0 : eval.heap.Heap} (hreq : RequestRep heap0 W0.ctx.request w.ctx.req) {ps0 : List Place}
    (hw0 : WfHeap nodes heap0) (hcs0 : CellsSmall heap0)
    (h0 : WalkState nodes P A N U heapB w wid T rs W0 heap0 ps0) {i : Usize}
    {I : Instance} (hI : InstanceRep nodes heap0 i.val I) (hWI : WalkInst w I) {d : Usize}
    (hd : d.val = I.definition) {D : Definition}
    (hD : w.ctx.prog.definitions[I.definition]? = some D)
    (hnl : ∀ mm ∈ D.members, mm.label < nameLimit) (atSite : Bool) (leads : Slice Bool)
    {mine0 : eval.query.table.IdSet} (hmine0 : ReadsOk ps0 mine0)
    (hroom : 4 * S P A N + 2 ≤ Usize.max)
    (hcap : rowLists w.ctx.prog I.definition * (L.rows + 1) + 2 * S P A N + 2 ≤ Usize.max)
    (hU : ∀ mi mm, D.members[mi]? = some mm → MemGo leads.val atSite D mi mm →
      RowsCover U w T I mm.label) :
    eval.query.world.World.global_member_rows W0 heap0 i d atSite leads mine0 ⦃ fun q =>
      (∃ count, eval.query.world.member_count W0.ctx d = ok count ∧
        MemberHistory W0 heap0 i atSite leads mine0 count
          (rowLists w.ctx.prog I.definition * (L.rows + 1)) q) ∧
      MRPostL nodes P A N U heapB w wid T rs L.rows i d leads atSite D I W0 heap0 ps0 mine0 q ⦄ := by
  unfold eval.query.world.World.global_member_rows
  have hD' : w.ctx.prog.definitions[d.val]? = some D := by rw [hd]; exact hD
  refine spec_bind (with_call (member_count_spec hc.agree.prog d hD')) ?_
  rintro count ⟨countCall,hcount⟩
  refine spec_mono (global_member_rows_loop_L E plan h64 hf hwe hc hreq hw0 hcs0 h0 hI hWI hD hnl atSite leads
    hmine0 countCall hcount hroom hcap hU) ?_
  exact fun _ post => ⟨⟨count,countCall,post.1⟩,post.2⟩

end Lemma.Link.QueryWorld
