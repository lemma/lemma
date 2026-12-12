module
public import Proofs.Query.RustWorldGlobalChildren
public import Proofs.Query.RustWorldGlobalApps
public import Proofs.Plan.ReportsSpots
public import Proofs.Query.RustWorldGlobalSizes
public import Proofs.Query.RustWorldGlobalReq

/-! Part C9d of goal 5: the rows of the members of a canonical instance of the global walk of
`world.rs` (`member_at`, `global_rows`, `first_rows`, `lead_rows`, `global_member_rows`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

/-! ## `Ctx::definition`, `member_at` -/

/-- **`Ctx::definition`** of a definition of the program. -/
theorem ctx_definition_spec {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (d : Usize) {D : Definition} (hD : P.definitions[d.val]? = some D) :
    eval.context.Ctx.definition ctx d ⦃ r => ∃ rd, r = some rd ∧
      ctx.program.definitions.val[d.val]? = some rd ∧ DefRep ctx.program.exprs.nodes.val rd D ⦄ := by
  have h1 := given_forall₂_getElem? hp.1 d.val
  rw [hD] at h1
  cases hrd : ctx.program.definitions.val[d.val]? with
  | none => rw [hrd] at h1; simp at h1
  | some rd =>
    rw [hrd] at h1
    have hlt : d.val < ctx.program.definitions.val.length := (List.getElem?_eq_some_iff.mp hrd).1
    unfold eval.context.Ctx.definition
    have hlt' : d < alloc.vec.Vec.len ctx.program.definitions := by simpa using hlt
    simp only [hlt', ↓reduceIte]
    simp only [alloc.vec.Vec.index_slice_index]
    rw [vec_idx d hrd, bind_ok, spec_ok]
    exact ⟨rd, rfl, rfl, h1⟩

/-- The member `mm` is a `given` list of rows of the definition `f`, from which a way leads to a
unit (`leads`): `leads_rows`. -/
def RowLead (leads : List Bool) (mm : MemberDecl) : Prop :=
  ∃ f, (mm.ty = .list (.inst {f}) ∨ mm.ty = .list (.row f)) ∧ leads[f]? = some true ∧
    mm.expr.IsGiven

/-- **`member_at`**: the label of the member at `mi`, whether it is a `given` list of rows that
leads to a unit, and whether it is the first member of its label. -/
theorem member_at_spec {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables) (d mi : Usize) {D : Definition}
    (hD : P.definitions[d.val]? = some D) (hmi : mi.val < D.members.length) (leads : Slice Bool) :
    eval.query.world.member_at ctx d mi leads ⦃ r => ∃ mm, D.members[mi.val]? = some mm ∧
      r.1.val = mm.label ∧ (r.2.1 = true ↔ RowLead leads.val mm) ∧
      (r.2.2 = true ↔ D.members.findIdx? (fun y => decide (y.label = mm.label)) = some mi.val) ⦄ := by
  unfold eval.query.world.member_at
  refine spec_bind (ctx_definition_spec hp d hD) ?_
  rintro o ⟨rd, rfl, hrd, hdr⟩
  dsimp only
  have hml : mi.val < rd.members.val.length := by rw [hdr.1.length_eq]; exact hmi
  obtain ⟨rm, hrm⟩ : ∃ rm, rd.members.val[mi.val]? = some rm :=
    ⟨_, List.getElem?_eq_getElem hml⟩
  obtain ⟨mm, hmm⟩ : ∃ mm, D.members[mi.val]? = some mm := ⟨_, List.getElem?_eq_getElem hmi⟩
  have hrep : MemberRep ctx.program.exprs.nodes.val rm mm := by
    have := given_forall₂_getElem? hdr.1 mi.val
    rw [hrm, hmm] at this
    exact this
  simp only [alloc.vec.Vec.index_slice_index]
  rw [vec_idx mi hrm, bind_ok]
  -- `leads_rows`
  have hlr : eval.query.world.leads_rows ctx rm leads ⦃ b => b = true ↔ RowLead leads.val mm ⦄ := by
    unfold eval.query.world.leads_rows
    refine spec_bind (Encode.row_definition_agree rm.ty mm.ty hrep.2.1) ?_
    rintro o ⟨hn, hs⟩
    cases o with
    | none =>
      rw [spec_ok]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨f, hf, -⟩
      exact hn rfl f hf
    | some f =>
      have hty := hs f rfl
      have huniq : ∀ f', (mm.ty = .list (.inst {f'}) ∨ mm.ty = .list (.row f')) → f' = f.val := by
        intro f' hf'
        rcases hty with h | h <;> rcases hf' with h' | h' <;> rw [h] at h' <;>
          simp_all [Finset.singleton_inj]
      dsimp only
      by_cases hfl : f < Slice.len leads
      · simp only [hfl, ↓reduceIte]
        have hfl' : f.val < leads.val.length := by simpa using hfl
        obtain ⟨b, hb⟩ : ∃ b, leads.val[f.val]? = some b := ⟨_, List.getElem?_eq_getElem hfl'⟩
        rw [slice_index_ok hb, bind_ok]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, false_iff]
          rintro ⟨f', hf', hl', -⟩
          rw [huniq f' hf', hb] at hl'
          cases hl'
        | true =>
          simp only [↓reduceIte]
          refine spec_mono (Encode.is_given_agree ctx rm mm hrep) ?_
          intro g hg
          rw [hg]
          exact ⟨fun h => ⟨f.val, hty, hb, h⟩, fun ⟨_, _, _, h⟩ => h⟩
      · simp only [hfl, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨f', hf', hl', -⟩
        rw [huniq f' hf'] at hl'
        have := (List.getElem?_eq_some_iff.mp hl').1
        exact hfl (by simpa using this)
  have hfm : eval.context.Ctx.is_first_member ctx d rm.label mi ⦃ b =>
      b = true ↔ D.members.findIdx? (fun y => decide (y.label = mm.label)) = some mi.val ⦄ := by
    unfold eval.context.Ctx.is_first_member
    refine spec_bind (given_member_index hT d rm.label) ?_
    intro o ho
    rw [hrd] at ho
    have hrel := findIdx?_rel hdr.1 (p := fun x => decide (x.label = rm.label))
      (q := fun y => decide (y.label = mm.label)) (fun a b hab => by
        have h1 := hab.1.1
        have h2 := hrep.1.1
        simp only [decide_eq_decide]
        constructor
        · intro h; rw [← h1, h]; exact h2
        · intro h; exact UScalar.eq_of_val_eq (by rw [h1, h, h2]))
    dsimp only at ho
    rw [hrel] at ho
    cases o with
    | none => simp only [spec_ok]; rw [← ho]; simp
    | some k =>
      simp only [spec_ok, decide_eq_true_eq]
      simp only [Option.map_some] at ho
      rw [← ho]
      exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq (Option.some.inj h)⟩
  refine spec_bind hlr ?_
  intro b hb
  refine spec_bind hfm ?_
  intro c hc
  rw [spec_ok]
  exact ⟨mm, hmm, hrep.1.1, hb, hc⟩

/-! ## `first_rows`, `lead_rows` -/

/-- Every id of a set is finished in `W`. -/
def ReadsFin (W : eval.query.world.World) (y : eval.query.table.IdSet) : Prop :=
  ∀ x ∈ idsOf y, W.finished.val[x]? = some true

theorem readsFin_of {W : eval.query.world.World} {s y : eval.query.table.IdSet}
    (hs : IdSetRep s []) (h : ReadsFrom W s y) : ReadsFin W y := by
  intro x hx
  rcases h x hx with h1 | h1
  · rw [idsOf_eq hs] at h1; cases h1
  · exact h1

theorem readsFin_mono {W W' : eval.query.world.World}
    (hk : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    {y : eval.query.table.IdSet} (h : ReadsFin W y) : ReadsFin W' y :=
  fun x hx => hk x (h x hx)

/-- A way through a row that reads nothing before it. -/
theorem rowRd_none {w : World} {I : Instance} {l : Nat} {k : Option Usize} {B : Place → Prop}
    (hB : ∀ ρ, ¬ B ρ) {J : Instance} {ρ : Place} (h : RowRd w I l k B J ρ) :
    RowRd w I l k (fun _ => False) J ρ := by
  obtain ⟨D, m, t, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨D, m, t, h1, h2, h3, h4, h5, h6, ?_⟩
  rcases h7 with h | h | h
  · exact absurd h (hB ρ)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- What the rows of the member of the label `l` of the instance `I` give (`global_rows`): when
`Go` (the member is the first of its label, a `given` list of rows that leads to a unit, and `I` is
at a site), the rows of its list, each reading finished places, and its list in `mine`; else
nothing. -/
def GMemPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key) (B : Nat)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (I : Instance) (l : Nat)
    (Go : Prop) (mine : eval.query.table.IdSet)
    (q : core.result.Result (alloc.vec.Vec eval.query.world.Reached) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet) : Prop :=
  ∃ ps', Stp nodes w wid T W heap ps q.2.1 q.2.2.1 ps' ∧ load q.2.1 q.2.2.1 ps' ≤ B ∧
    (CellsSmall heap → CellsSmall q.2.2.1) ∧
    (∀ r, q.1 = .Ok r →
      Covers nodes q.2.2.1 ps' (fun J => Go ∧ RowOf w I l none J) r.val ∧ r.val.length ≤ B ∧
      (∀ y ∈ r.val, ∀ J, InstanceRep nodes q.2.2.1 y.«instance».val J → ∀ ρ,
        Holds ps' y.reads ρ → RowRd w I l none (fun _ => False) J ρ) ∧
      (∀ J ρ, Go → RowRd w I l none (fun _ => False) J ρ →
        ∃ y ∈ r.val, InstanceRep nodes q.2.2.1 y.«instance».val J ∧ Holds ps' y.reads ρ) ∧
      (∀ y ∈ r.val, ReadsFin q.2.1 y.reads) ∧
      ReadsOk ps' q.2.2.2 ∧ ∀ ρ, Holds ps' q.2.2.2 ρ ↔ Holds ps mine ρ ∨
        (Go ∧ ∃ D m, w.ctx.prog.definitions[I.definition]? = some D ∧ D.member l = some m ∧
          w.RowsRead I l m ∧ ρ = ⟨I.frame l, m.expr⟩)) ∧
    (∀ e, q.1 = .Err e → ∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ Go ∧ RowDem w I l σ ∧
      Unfin q.2.1 ps' σ)

theorem memPost_congr {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    {B : Nat} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {I : Instance} {l : Nat} {Go Go' : Prop} (hG : Go ↔ Go') {mine : eval.query.table.IdSet}
    {q : core.result.Result (alloc.vec.Vec eval.query.world.Reached) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet}
    (h : GMemPost nodes w wid T B W heap ps I l Go mine q) :
    GMemPost nodes w wid T B W heap ps I l Go' mine q := by
  rw [← propext hG]; exact h

/-- Nothing, when the member is not walked. -/
theorem memPost_none {nodes : List ir.program.Node} {w : World} {wid : Bool} {T : List Key}
    {B : Nat} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {I : Instance} {l : Nat} {Go : Prop} (hG : ¬ Go) {mine : eval.query.table.IdSet}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) (hB : load W heap ps ≤ B)
    (hmine : ReadsOk ps mine) :
    GMemPost nodes w wid T B W heap ps I l Go mine
      (.Ok (alloc.vec.Vec.new _), W, heap, mine) := by
  refine ⟨ps, Stp.refl hw h, hB, id, fun r hr => ?_, fun e he => (by cases he)⟩
  injection hr with hr
  subst hr
  refine ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx, fun J hJ => absurd hJ.1 hG⟩,
    by simp, fun y hy => by simp at hy, fun J ρ hg => absurd hg hG, fun y hy => by simp at hy,
    hmine, fun ρ => ?_⟩
  exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h' => absurd h'.1 hG)⟩

/-- The bound of the rows of one member: `rows_place`, the list in `mine`, `row_children`. -/
def memB (g : Nat → Nat) (n : Nat) : Nat := rowF g (n + 5)

theorem grows_memB {g : Nat → Nat} (hg : Grows g) : Grows (memB g) := by
  have hR := grows_rowF hg
  exact ⟨fun a b h => hR.1 (by omega), fun n => le_trans (by omega) (hR.2 (n + 5))⟩

/-- **`World::first_rows`** of the label `l` of a canonical instance `i` (`I`): when `lead`, its
rows (`lead_rows`, `row_children` from a state that reads nothing) and its list in `mine`. -/
theorem first_rows_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) {i : Usize} {I : Instance}
    (hI : InstanceRep nodes heap i.val I) {l : Usize} (hl : l.val < nameLimit) (lead : Bool)
    {mine : eval.query.table.IdSet} (hmine : ReadsOk ps mine)
    (hroom : memB g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.first_rows W heap i l lead mine ⦃
      GMemPost nodes w wid T (memB g (load W heap ps)) W heap ps I l.val (lead = true) mine ⦄ := by
  have hM := grows_memB hg
  have hR := grows_rowF hg
  have hL0 : heap.cells.val.length + kidsSum heap heap.cells.val.length + ps.length ≤
      load W heap ps := by unfold load; omega
  unfold eval.query.world.World.first_rows
  cases lead with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact memPost_none (by simp) hw h (hM.2 _) hmine
  | true =>
    simp only [↓reduceIte]
    have hrm : rowF g (load W heap ps + 5) ≤ memB g (load W heap ps) := le_refl _
    have hrp : heap.cells.val.length + kidsSum heap heap.cells.val.length + 4 ≤ Usize.max := by
      unfold memB at hroom; have := hR.2 (load W heap ps + 5); omega
    step with rows_place_spec hwe hc.nodes hc.agree hw hreq hI hl hrp as ⟨o, heap1, hG, hsm1, hRP⟩
    obtain ⟨hS1, hl1⟩ := Stp.heap h hG
    cases o with
    | none =>
      dsimp only
      rw [spec_ok]
      refine ⟨ps, hS1, le_trans hl1 (le_trans (by omega) (hR.2 (load W heap ps + 5))),
        hsm1, fun r hr => ?_, fun e he => (by cases he)⟩
      injection hr with hr
      subst hr
      refine ⟨⟨fun x hx => by simp at hx, fun x hx => by simp at hx, fun J hJ => ?_⟩, by simp,
        fun y hy => by simp at hy, fun J ρ _ hJ => ?_, fun y hy => by simp at hy, hmine, fun ρ => ?_⟩
      · obtain ⟨-, D, m, t, hD, hm, hRR, -⟩ := hJ
        exact absurd hRR (hRP D m hD hm)
      · obtain ⟨D, m, t, hD, hm, hRR, -⟩ := hJ
        exact absurd hRR (hRP D m hD hm)
      · refine ⟨fun h => Or.inl h, fun h => h.elim id ?_⟩
        rintro ⟨-, D, m, hD, hm, hRR, -⟩
        exact absurd hRR (hRP D m hD hm)
    | some lp =>
      dsimp only
      obtain ⟨D, m, hD, hm, hRR, hpp⟩ := hRP
      unfold eval.query.world.World.lead_rows
      have hL1 : ps.length + 3 ≤ Usize.max := by
        unfold memB at hroom; have := hR.2 (load W heap ps + 5); omega
      refine spec_bind (insert_id_walk hwe hG.2.1 hS1.rep hpp hmine hL1) ?_
      rintro ⟨W2, mine2⟩ ⟨ps2, hS2, hro, hl2, j, xs, xs', hxs, hxs', hj, hmem⟩
      dsimp only at hS2 hro hl2 hxs' hj
      have hmine2 : ∀ ρ, Holds ps2 mine2 ρ ↔ Holds ps mine ρ ∨ ρ = ⟨I.frame l.val, m.expr⟩ :=
        fun ρ => by
          rw [holds_insert (s := mine2) (a := mine)
            (fun x => by rw [idsOf_eq hxs', idsOf_eq hxs]; exact hmem x) hj,
            holds_iff (hS1.trans hS2).pre hmine]
      refine spec_bind idSet_new_spec ?_
      intro is his
      have hI2 := gv_instanceRep_ext hS2.ext (gv_instanceRep_ext hG.1 hI)
      have hlw : load W2 heap1 ps2 ≤ load W heap ps + 5 := by omega
      have hrc : rowF g (load W2 heap1 ps2) + 3 ≤ Usize.max := by
        have := hR.1 hlw; unfold memB at hroom; omega
      have hc2 : WCtx nodes W2.ctx w := by rw [hS2.ctx, hS1.ctx]; exact hc
      have hreq2 : RequestRep heap1 W2.ctx.request w.ctx.req := by
        rw [hS2.ctx, hS1.ctx]; exact gv_requestRep_ext (heapExtends_trans hG.1 hS2.ext) hreq
      refine spec_bind (row_children_spec E hg hK hwe hc2
        (s := { «instance» := i, reads := is }) hreq2
        hS2.wf hS2.rep hI2 ⟨[], his, by simp⟩ hl none hrc) ?_
      rintro ⟨r, W3, heap3⟩ ⟨⟨ps3, hS3, hl3, hok, herr, hsm3⟩, hrf⟩
      dsimp only at hS3 hl3 hok herr hsm3 hrf
      show (ok (r, W3, heap3, mine2) : Result _) ⦃ _ ⦄
      rw [spec_ok]
      have hS := (hS1.trans hS2).trans hS3
      have hl3' : load W3 heap3 ps3 ≤ memB g (load W heap ps) := hl3.trans (hR.1 hlw)
      refine ⟨ps3, hS, hl3', fun h => hsm3 (hsm1 h), fun r' hr' => ?_, fun e he => ?_⟩
      · subst hr'
        obtain ⟨⟨hrs, hsnd, hcmp⟩, hlen, hrd, hcm⟩ := hok _ rfl
        refine ⟨⟨hrs, fun y hy => ?_, fun J hJ => hcmp J hJ.2⟩, hlen.trans (hR.1 hlw),
          fun y hy J hJ ρ hρ => rowRd_none (holds_empty his) (hrd y hy J hJ ρ hρ),
          fun J ρ _ hJ => ?_, fun y hy => readsFin_of his (hrf _ rfl y hy),
          readsOk_mono hS3.pre hro, fun ρ => ?_⟩
        · obtain ⟨J, hJ, hJr⟩ := hsnd y hy
          exact ⟨J, hJ, trivial, hJr⟩
        · obtain ⟨D', m', t, h1, h2, h3, h4, h5, h6, h7⟩ := hJ
          refine hcm J ρ ⟨D', m', t, h1, h2, h3, h4, h5, h6, ?_⟩
          rcases h7 with h | h | h
          · exact h.elim
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rw [holds_iff hS3.pre hro, hmine2 ρ]
          constructor
          · rintro (h | rfl)
            · exact Or.inl h
            · exact Or.inr ⟨trivial, D, m, hD, hm, hRR, rfl⟩
          · rintro (h | ⟨-, D', m', hD', hm', -, rfl⟩)
            · exact Or.inl h
            · rw [hD] at hD'; cases hD'; rw [hm] at hm'; cases hm'; exact Or.inr rfl
      · obtain ⟨σ, hσ, hdem, hu⟩ := herr e he
        exact ⟨σ, hσ, trivial, hdem, hu⟩

/-- The member at `mi` is walked by `global_rows`: the instance is at a site, the member is a
`given` list of rows that leads to a unit, and it is the first of its label. -/
def MemGo (leads : List Bool) (atSite : Bool) (D : Definition) (mi : Nat) (mm : MemberDecl) :
    Prop :=
  atSite = true ∧ RowLead leads mm ∧
    D.members.findIdx? (fun y => decide (y.label = mm.label)) = some mi

/-- **`World::global_rows`** of the member at `mi` (`mm`) of the definition `D` of a canonical
instance `i` (`I`). -/
theorem global_rows_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) {i : Usize} {I : Instance}
    (hI : InstanceRep nodes heap i.val I) {D : Definition}
    (hD : w.ctx.prog.definitions[I.definition]? = some D) {mi : Usize} {mm : MemberDecl}
    (hmm : D.members[mi.val]? = some mm) (hl : mm.label < nameLimit) (atSite : Bool)
    (leads : Slice Bool) {mine : eval.query.table.IdSet} (hmine : ReadsOk ps mine)
    (hroom : memB g (load W heap ps) + 3 ≤ Usize.max) :
    eval.query.world.World.global_rows W heap i mi atSite leads mine ⦃
      GMemPost nodes w wid T (memB g (load W heap ps)) W heap ps I mm.label
        (MemGo leads.val atSite D mi.val mm) mine ⦄ := by
  have hM := grows_memB hg
  unfold eval.query.world.World.global_rows
  step with gv_instance_definition hI as ⟨d, hd⟩
  have hD' : w.ctx.prog.definitions[d.val]? = some D := by rw [hd.1]; exact hD
  have hmi : mi.val < D.members.length := (List.getElem?_eq_some_iff.mp hmm).1
  refine spec_bind (member_at_spec hc.agree.prog hc.agree.tables d mi hD' hmi leads) ?_
  rintro ⟨label, lead, first⟩ ⟨mm', hmm', hlab, hlead, hfirst⟩
  rw [hmm] at hmm'
  cases hmm'
  dsimp only at hlab hlead hfirst ⊢
  have hlv : label.val < nameLimit := by rw [hlab]; exact hl
  have hcast : ∀ Go : Prop, GMemPost nodes w wid T (memB g (load W heap ps)) W heap ps I label.val
      Go mine = GMemPost nodes w wid T (memB g (load W heap ps)) W heap ps I mm.label Go mine :=
    fun Go => by rw [hlab]
  cases first with
  | false =>
    show (if false = true then (if atSite = true then W.first_rows heap i label lead mine
      else W.first_rows heap i label false mine)
      else ok (core.result.Result.Ok (alloc.vec.Vec.new _), W, heap, mine)) ⦃ _ ⦄
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine memPost_none (fun hG => ?_) hw h (hM.2 _) hmine
    exact absurd (hfirst.mpr hG.2.2) (by simp)
  | true =>
    show (if true = true then (if atSite = true then W.first_rows heap i label lead mine
      else W.first_rows heap i label false mine)
      else ok (core.result.Result.Ok (alloc.vec.Vec.new _), W, heap, mine)) ⦃ _ ⦄
    simp only [↓reduceIte]
    cases atSite with
    | true =>
      refine spec_mono (first_rows_spec E hg hK hwe hc hreq hw h hI hlv lead hmine hroom) ?_
      intro q hq
      rw [hcast] at hq
      refine memPost_congr ?_ hq
      exact ⟨fun h => ⟨rfl, hlead.mp h, hfirst.mp rfl⟩, fun h => hlead.mpr h.2.1⟩
    | false =>
      refine spec_mono (first_rows_spec E hg hK hwe hc hreq hw h hI hlv false hmine hroom) ?_
      intro q hq
      rw [hcast] at hq
      refine memPost_congr ?_ hq
      exact ⟨fun h => absurd h (by simp), fun h => absurd h.1 (by simp)⟩

/-! ## `global_member_rows` -/

/-- **`member_count`** of a definition of the program. -/
theorem member_count_spec {ctx : eval.context.Ctx} {P : Program} (hp : ProgramRep ctx.program P)
    (d : Usize) {D : Definition} (hD : P.definitions[d.val]? = some D) :
    eval.query.world.member_count ctx d ⦃ n => n.val = D.members.length ⦄ := by
  unfold eval.query.world.member_count
  refine spec_bind (ctx_definition_spec hp d hD) ?_
  rintro o ⟨rd, rfl, -, hdr⟩
  rw [spec_ok]
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]
  exact hdr.1.length_eq

/-- The member at `mi` of `D`, walked (`MemGo`), among the first `k`. -/
def GMemAt (leads : List Bool) (atSite : Bool) (D : Definition) (k : Nat) (mm : MemberDecl) : Prop :=
  ∃ mi, mi < k ∧ D.members[mi]? = some mm ∧ MemGo leads atSite D mi mm

/-- What the rows of the first `k` members of `D` of the instance `I` give: the rows of the
members walked, each reading finished places; the lists of those members in `mine`. -/
def MRFacts (nodes : List ir.program.Node) (w : World) (leads : List Bool) (atSite : Bool)
    (D : Definition) (I : Instance) (ps0 : List Place) (mine0 : eval.query.table.IdSet)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (mine : eval.query.table.IdSet) (ch : List eval.query.world.Reached) (k : Nat) : Prop :=
  ReadsAll ps ch ∧
    (∀ y ∈ ch, ∃ mm, GMemAt leads atSite D k mm ∧ ∃ J, InstanceRep nodes heap y.«instance».val J ∧
      RowOf w I mm.label none J ∧ ∀ ρ, Holds ps y.reads ρ → RowRd w I mm.label none (fun _ => False) J ρ) ∧
    (∀ mm J ρ, GMemAt leads atSite D k mm → RowRd w I mm.label none (fun _ => False) J ρ →
      ∃ y ∈ ch, InstanceRep nodes heap y.«instance».val J ∧ Holds ps y.reads ρ) ∧
    (∀ mm J, GMemAt leads atSite D k mm → RowOf w I mm.label none J →
      ∃ y ∈ ch, InstanceRep nodes heap y.«instance».val J) ∧
    (∀ y ∈ ch, ReadsFin W y.reads) ∧
    ReadsOk ps mine ∧ ∀ ρ, Holds ps mine ρ ↔ Holds ps0 mine0 ρ ∨ ∃ mm, GMemAt leads atSite D k mm ∧
      ∃ m, D.member mm.label = some m ∧ w.RowsRead I mm.label m ∧ ρ = ⟨I.frame mm.label, m.expr⟩

/-- The place an `Err` of the rows of the members of `D` names. -/
def MRErr (nodes : List ir.program.Node) (w : World) (leads : List Bool) (atSite : Bool)
    (D : Definition) (I : Instance) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (e : eval.outcome.Place) : Prop :=
  ∃ σ, PlaceRep nodes heap e σ ∧ (∃ mm, GMemAt leads atSite D D.members.length mm ∧
    RowDem w I mm.label σ) ∧ Unfin W ps σ

/-- The invariant of the loop of `global_member_rows`. -/
def MRInv (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key) (g : Nat → Nat)
    (leads : List Bool) (atSite : Bool) (D : Definition) (I : Instance)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (mine0 : eval.query.table.IdSet)
    (q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet ×
      alloc.vec.Vec eval.query.world.Reached × Usize) : Prop :=
  ∃ ps', q.2.2.2.2.val ≤ D.members.length ∧ Stp nodes w wid T W0 heap0 ps0 q.1 q.2.1 ps' ∧
    load q.1 q.2.1 ps' ≤ (memB g)^[q.2.2.2.2.val] (load W0 heap0 ps0) ∧
    (CellsSmall heap0 → CellsSmall q.2.1) ∧
    q.2.2.2.1.val.length ≤ q.2.2.2.2.val * (memB g)^[q.2.2.2.2.val] (load W0 heap0 ps0) ∧
    MRFacts nodes w leads atSite D I ps0 mine0 q.1 q.2.1 ps' q.2.2.1 q.2.2.2.1.val q.2.2.2.2.val

/-- What `global_member_rows` gives. -/
def MRPost (nodes : List ir.program.Node) (w : World) (wid : Bool) (T : List Key) (g : Nat → Nat)
    (leads : List Bool) (atSite : Bool) (D : Definition) (I : Instance)
    (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place)
    (mine0 : eval.query.table.IdSet)
    (r : core.result.Result (alloc.vec.Vec eval.query.world.Reached) eval.outcome.Place ×
      eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet) : Prop :=
  ∃ ps', Stp nodes w wid T W0 heap0 ps0 r.2.1 r.2.2.1 ps' ∧
    load r.2.1 r.2.2.1 ps' ≤ (memB g)^[D.members.length] (load W0 heap0 ps0) ∧
    (CellsSmall heap0 → CellsSmall r.2.2.1) ∧
    (∀ out, r.1 = .Ok out →
      out.val.length ≤ D.members.length * (memB g)^[D.members.length] (load W0 heap0 ps0) ∧
      MRFacts nodes w leads atSite D I ps0 mine0 r.2.1 r.2.2.1 ps' r.2.2.2 out.val
        D.members.length) ∧
    (∀ e, r.1 = .Err e → MRErr nodes w leads atSite D I r.2.1 r.2.2.1 ps' e)

theorem gmemAt_succ {leads : List Bool} {atSite : Bool} {D : Definition} {k : Nat}
    {mm mm' : MemberDecl} (hk : D.members[k]? = some mm') :
    GMemAt leads atSite D (k + 1) mm ↔ GMemAt leads atSite D k mm ∨
      (mm = mm' ∧ MemGo leads atSite D k mm') := by
  constructor
  · rintro ⟨mi, hmi, hm, hg⟩
    by_cases h : mi < k
    · exact Or.inl ⟨mi, h, hm, hg⟩
    · have : mi = k := by omega
      subst this
      rw [hk] at hm
      cases hm
      exact Or.inr ⟨rfl, hg⟩
  · rintro (⟨mi, hmi, hm, hg⟩ | ⟨rfl, hg⟩)
    · exact ⟨mi, by omega, hm, hg⟩
    · exact ⟨k, by omega, hk, hg⟩

theorem gmemAt_le {leads : List Bool} {atSite : Bool} {D : Definition} {k k' : Nat}
    (hk : k ≤ k') {mm : MemberDecl} (h : GMemAt leads atSite D k mm) :
    GMemAt leads atSite D k' mm := by
  obtain ⟨mi, hmi, hm, hg⟩ := h
  exact ⟨mi, by omega, hm, hg⟩

/-- A walked member is the member of its label. -/
theorem member_of_memGo {leads : List Bool} {atSite : Bool} {D : Definition} {mi : Nat}
    {mm : MemberDecl} (hm : D.members[mi]? = some mm) (hg : MemGo leads atSite D mi mm) :
    D.member mm.label = some mm := by
  obtain ⟨-, -, hf⟩ := hg
  unfold Definition.member
  rw [List.find?_eq_some_iff_getElem]
  obtain ⟨hlt, hmi, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
  refine ⟨by simp, mi, hlt, ?_, fun j hj => ?_⟩
  · have := List.getElem?_eq_some_iff.mp hm
    exact this.2
  · simpa using hbefore j hj

theorem sameState_readsFin {W : eval.query.world.World} {y a : eval.query.world.Reached}
    (h : SameState y a) (ha : ReadsFin W a.reads) : ReadsFin W y.reads := by
  obtain ⟨-, xs, hxa, hxy⟩ := h
  intro x hx
  rw [idsOf_eq hxy] at hx
  exact ha x (by rw [idsOf_eq hxa]; exact hx)

/-- **The loop of `World::global_member_rows`**: over the members of the definition `D` of a
canonical instance `i` (`I`), the rows of each member walked (`global_rows`), or the place one of
them needs. -/
theorem global_member_rows_loop_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W0 : eval.query.world.World}
    (hc : WCtx nodes W0.ctx w) {heap0 : eval.heap.Heap}
    (hreq : RequestRep heap0 W0.ctx.request w.ctx.req) {ps0 : List Place} {T : List Key}
    (hw0 : WfHeap nodes heap0) (h0 : WorldRep nodes heap0 W0 w wid ps0 T) {i : Usize}
    {I : Instance} (hI : InstanceRep nodes heap0 i.val I) {D : Definition}
    (hD : w.ctx.prog.definitions[I.definition]? = some D)
    (hnl : ∀ mm ∈ D.members, mm.label < nameLimit) (atSite : Bool) (leads : Slice Bool)
    {mine0 : eval.query.table.IdSet} (hmine0 : ReadsOk ps0 mine0) {count : Usize}
    (hcount : count.val = D.members.length)
    (hroom : (D.members.length + 2) * (memB g)^[D.members.length] (load W0 heap0 ps0) + 3 ≤
      Usize.max) :
    eval.query.world.World.global_member_rows_loop W0 heap0 i atSite leads mine0
      (alloc.vec.Vec.new _) count 0#usize ⦃
      MRPost nodes w wid T g leads.val atSite D I W0 heap0 ps0 mine0 ⦄ := by
  set N := D.members.length with hN
  set L0 := load W0 heap0 ps0 with hL0
  have hM := grows_memB hg
  have hMi := grows_iterate hM
  set B := (memB g)^[N] L0 with hB
  unfold eval.query.world.World.global_member_rows_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.world.World × eval.heap.Heap × eval.query.table.IdSet ×
      alloc.vec.Vec eval.query.world.Reached × Usize => N + 1 - q.2.2.2.2.val)
    (inv := MRInv nodes w wid T g leads.val atSite D I W0 heap0 ps0 mine0)
  · rintro ⟨W, heap, mine, ch, k⟩ ⟨ps, hk, hS, hl, hcs, hcl, hrs, hsnd, hcmR, hcmp, hfin, hro, hH⟩
    dsimp only at hk hS hl hcs hcl hrs hsnd hcmR hcmp hfin hro hH ⊢
    unfold eval.query.world.World.global_member_rows_loop.body
    by_cases hlt : k < count
    · simp only [hlt, ↓reduceIte]
      have hk' : k.val < N := by rw [← hcount]; simpa using hlt
      obtain ⟨mm, hmm⟩ : ∃ mm, D.members[k.val]? = some mm := ⟨_, List.getElem?_eq_getElem hk'⟩
      have hBk : (memB g)^[k.val] L0 ≤ (memB g)^[k.val + 1] L0 :=
        iterate_le_iterate hM (by omega) L0
      have hBk1 : (memB g)^[k.val + 1] L0 ≤ B := iterate_le_iterate hM (by omega) L0
      have hmB : memB g (load W heap ps) ≤ (memB g)^[k.val + 1] L0 := by
        rw [Function.iterate_succ_apply']; exact hM.1 hl
      have hNB : (N + 2) * B = N * B + 2 * B := Nat.add_mul _ _ _
      have hc' : WCtx nodes W.ctx w := hS.ctx ▸ hc
      have hreq' : RequestRep heap W.ctx.request w.ctx.req := by
        rw [hS.ctx]; exact gv_requestRep_ext hS.ext hreq
      have hI' := gv_instanceRep_ext hS.ext hI
      refine spec_bind (global_rows_spec E hg hK hwe hc' hreq' hS.wf hS.rep hI' hD hmm
        (hnl mm (List.mem_of_getElem? hmm)) atSite leads hro (by omega)) ?_
      rintro ⟨r, W1, heap1, mine1⟩ ⟨ps1, hS1, hl1, hcs1, hok, herr⟩
      dsimp only at hS1 hl1 hcs1 hok herr ⊢
      have hl1' : load W1 heap1 ps1 ≤ (memB g)^[k.val + 1] L0 := hl1.trans hmB
      cases r with
      | Err e =>
        simp only [uncurry_apply_pair]
        rw [branch_err', bind_ok]
        simp only [from_residual_err', bind_ok, spec_ok]
        refine ⟨ps1, hS.trans hS1, hl1'.trans hBk1, fun h => hcs1 (hcs h), fun o ho => (by cases ho),
          fun e' he' => ?_⟩
        injection he' with he'
        subst he'
        obtain ⟨σ, hσ, hgo, hdem, hu⟩ := herr e rfl
        exact ⟨σ, hσ, ⟨mm, ⟨k.val, hk', hmm, hgo⟩, hdem⟩, hu⟩
      | Ok val =>
        simp only [uncurry_apply_pair]
        rw [branch_ok', bind_ok]
        obtain ⟨⟨hrs1, hsnd1, hcmp1⟩, hlen1, hrd1, hcm1, hfin1, hro1, hH1⟩ := hok val rfl
        have hdr : (alloc.vec.Vec.deref val).val = val.val := by simp [alloc.vec.Vec.deref]
        have hps1 : ps1.length ≤ B := by
          have : ps1.length ≤ load W1 heap1 ps1 := by unfold load; omega
          omega
        have hchB : ch.val.length ≤ N * B :=
          hcl.trans (Nat.mul_le_mul (by omega) (hBk.trans hBk1))
        refine spec_bind (push_reached_spec (ps := ps1) ch (alloc.vec.Vec.deref val)
          (by rw [hdr]; exact hrs1) (by rw [hdr]; omega)) ?_
        rintro ch1 ⟨ys, hch1, hys⟩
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
        refine ⟨⟨ps1, by dsimp only; omega, hS.trans hS1, by dsimp only; rw [hk2']; exact hl1',
          fun h => hcs1 (hcs h), ?_, ?_, ?_, ?_, ?_, ?_, hro1, ?_⟩, by dsimp only; omega⟩
        · -- length
          show ch1.val.length ≤ k2.val * (memB g)^[k2.val] L0
          rw [hch1, List.length_append, hys.length_eq, hk2', Nat.succ_mul]
          have h1 := Nat.mul_le_mul (le_refl k.val) hBk
          have h2 := hlen1
          have h3 := hmB
          have h0 : ch.val.length ≤ k.val * (memB g)^[k.val] L0 := hcl
          omega
        · -- reads ok
          intro y hy
          rw [hch1] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact readsOk_mono hS1.pre (hrs y hy)
          · obtain ⟨a, ha, hya⟩ := forall₂_mem_left hys hy
            exact sameState_readsOk hya (hrs1 a ha)
        · -- each child
          intro y hy
          rw [hch1] at hy
          rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨mm', hat, J, hJ, hro', hrr⟩ := hsnd y hy
            refine ⟨mm', gmemAt_le (by rw [hk2']; omega) hat, J, gv_instanceRep_ext hS1.ext hJ, hro',
              fun ρ hρ => hrr ρ ((holds_iff hS1.pre (hrsch y hy)).mp hρ)⟩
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
            exact ⟨y, List.mem_append_left _ hy, gv_instanceRep_ext hS1.ext hJ, holds_mono hS1.pre hρ⟩
          · obtain ⟨a, ha, hJ, hρ⟩ := hcm1 J ρ hgo hrr
            obtain ⟨y, hy, hya⟩ := forall₂_mem_right hys ha
            exact ⟨y, List.mem_append_right _ hy, hya.1 ▸ hJ, (sameState_holds hya ρ).mpr hρ⟩
        · -- rows complete
          intro mm' J hat hJ
          rw [hk2', gmemAt_succ hmm] at hat
          rw [hch1]
          rcases hat with hat | ⟨rfl, hgo⟩
          · obtain ⟨y, hy, hJy⟩ := hcmp mm' J hat hJ
            exact ⟨y, List.mem_append_left _ hy, gv_instanceRep_ext hS1.ext hJy⟩
          · obtain ⟨a, ha, hJa⟩ := hcmp1 J ⟨hgo, hJ⟩
            obtain ⟨y, hy, hya⟩ := forall₂_mem_right hys ha
            exact ⟨y, List.mem_append_right _ hy, hya.1 ▸ hJa⟩
        · -- finished reads
          intro y hy
          rw [hch1] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact readsFin_mono hS1.keeps.1.1.1 (hfin y hy)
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
      have hie : k.val = N := by
        have : ¬ k.val < count.val := by simpa using hlt
        omega
      rw [hie] at hl hcl hsnd hcmR hcmp hH
      refine ⟨ps, hS, hl, hcs, fun o ho => ?_, fun e he => (by cases he)⟩
      injection ho with ho
      subst ho
      exact ⟨hcl, hrs, hsnd, hcmR, hcmp, hfin, hro, hH⟩
  · refine ⟨ps0, by simp, Stp.refl hw0 h0, by simp, id, by simp, fun y hy => by simp at hy,
      fun y hy => by simp at hy, fun mm J ρ hat => ?_, fun mm J hat => ?_, fun y hy => by simp at hy,
      hmine0, fun ρ => ?_⟩
    · obtain ⟨mi, hmi, -⟩ := hat; simp at hmi
    · obtain ⟨mi, hmi, -⟩ := hat; simp at hmi
    · refine ⟨Or.inl, fun h => h.elim id ?_⟩
      rintro ⟨mm, ⟨mi, hmi, -⟩, -⟩
      simp at hmi

/-- **`World::global_member_rows`** (`global_member_rows_loop_spec`). -/
theorem global_member_rows_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W0 : eval.query.world.World}
    (hc : WCtx nodes W0.ctx w) {heap0 : eval.heap.Heap}
    (hreq : RequestRep heap0 W0.ctx.request w.ctx.req) {ps0 : List Place} {T : List Key}
    (hw0 : WfHeap nodes heap0) (h0 : WorldRep nodes heap0 W0 w wid ps0 T) {i : Usize}
    {I : Instance} (hI : InstanceRep nodes heap0 i.val I) {d : Usize} (hd : d.val = I.definition)
    {D : Definition} (hD : w.ctx.prog.definitions[I.definition]? = some D)
    (hnl : ∀ mm ∈ D.members, mm.label < nameLimit) (atSite : Bool) (leads : Slice Bool)
    {mine0 : eval.query.table.IdSet} (hmine0 : ReadsOk ps0 mine0)
    (hroom : (D.members.length + 2) * (memB g)^[D.members.length] (load W0 heap0 ps0) + 3 ≤
      Usize.max) :
    eval.query.world.World.global_member_rows W0 heap0 i d atSite leads mine0 ⦃
      MRPost nodes w wid T g leads.val atSite D I W0 heap0 ps0 mine0 ⦄ := by
  unfold eval.query.world.World.global_member_rows
  have hD' : w.ctx.prog.definitions[d.val]? = some D := by rw [hd]; exact hD
  refine spec_bind (member_count_spec hc.agree.prog d hD') ?_
  intro count hcount
  exact global_member_rows_loop_spec E hg hK hwe hc hreq hw0 h0 hI hD hnl atSite leads hmine0
    hcount hroom

/-! ## `global_children` -/

/-- The load after `global_children`: `zero_to_one`, `own_sizes`, `global_apps`,
`global_member_rows`. -/
def gcF (g : Nat → Nat) (E U M n : Nat) : Nat :=
  (memB g)^[M] ((appF g)^[E] (2 * n + 3 * U))

/-- A child of `global_children` of the instance `I` (the definition `D`): an instance at an
application of `I` that leads to a unit, reading the place of the application; or a row of the
list of a member walked, reading what the way to it reads. -/
def GChild (nodes : List ir.program.Node) (w : World) (leads : List Bool) (atSite : Bool)
    (D : Definition) (I : Instance) (heap : eval.heap.Heap) (ps : List Place)
    (y : eval.query.world.Reached) : Prop :=
  (∃ J n, InstanceRep nodes heap y.«instance».val J ∧ AppliesLead w leads I.definition n ∧
    AppOf w I n J ∧ ∀ ρ, Holds ps y.reads ρ ↔ AppPlace w I n ρ) ∨
  (∃ mm, GMemAt leads atSite D D.members.length mm ∧ ∃ J, InstanceRep nodes heap y.«instance».val J ∧
    RowOf w I mm.label none J ∧ ∀ ρ, Holds ps y.reads ρ → RowRd w I mm.label none (fun _ => False) J ρ)

/-- **`World::global_children`** of a canonical instance `i` (`I`, of the definition `D`): its
children at its applications that lead to a unit and at the rows of its members walked, each reading
finished places, and all of them; in `mine` its size places and the lists of its members walked; or
a place needed. -/
theorem global_children_spec {nodes : List ir.program.Node} {w : World} {A : Annotations}
    {L : Limits} (E : Demand.Env w A L) {wid : Bool} {g : Nat → Nat} (hg : Grows g)
    (hK : KidsSpec nodes g) (hwe : WfExprs nodes) {W : eval.query.world.World}
    (hc : WCtx nodes W.ctx w) (hsite : SiteSpec nodes W.ctx w) {heap : eval.heap.Heap}
    (hreq : RequestRep heap W.ctx.request w.ctx.req) {ps : List Place} {T : List Key}
    (hw : WfHeap nodes heap) (h : WorldRep nodes heap W w wid ps T) {i : Usize}
    {I : Instance} (hI : InstanceRep nodes heap i.val I) {D : Definition}
    (hD : w.ctx.prog.definitions[I.definition]? = some D)
    (hnl : ∀ mm ∈ D.members, mm.label < nameLimit)
    (units : Slice (Usize × Usize × Usize)) (hu : ∀ sd, UnitsOk nodes sd units.val)
    (leads : Slice Bool)
    (hll : ∀ n l f args, w.ctx.evidence.application I.definition n = some (l, .apply f n args) →
      f < leads.val.length)
    (hal : ∀ n, AppliesLead w leads.val I.definition n → n < nameLimit)
    {mine : eval.query.table.IdSet} (hmine : ReadsOk ps mine)
    (hroom : (W.ctx.tables.application_of.entries.val.length + D.members.length + 4) *
      gcF g W.ctx.tables.application_of.entries.val.length units.val.length D.members.length
        (load W heap ps) + 5 ≤ Usize.max) :
    eval.query.world.World.global_children W heap i units leads mine ⦃ q => ∃ ps',
      Stp nodes w wid T W heap ps q.2.1 q.2.2.1 ps' ∧
      load q.2.1 q.2.2.1 ps' ≤ gcF g W.ctx.tables.application_of.entries.val.length
        units.val.length D.members.length (load W heap ps) ∧
      (CellsSmall heap → CellsSmall q.2.2.1) ∧
      (∀ out, q.1 = .Ok out →
        out.val.length ≤ (W.ctx.tables.application_of.entries.val.length + D.members.length) *
          gcF g W.ctx.tables.application_of.entries.val.length units.val.length D.members.length
            (load W heap ps) ∧
        ReadsAll ps' out.val ∧ (∀ y ∈ out.val, ReadsFin q.2.1 y.reads) ∧
        (∀ y ∈ out.val, GChild nodes w leads.val
          (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D I q.2.2.1 ps' y) ∧
        (∀ k e, k < W.ctx.tables.application_of.entries.val.length →
          W.ctx.tables.application_of.entries.val[k]? = some e → e.key.1.val = I.definition →
          AppliesLead w leads.val I.definition e.key.2.1.val → ∀ J, AppOf w I e.key.2.1.val J →
            ∃ y ∈ out.val, InstanceRep nodes q.2.2.1 y.«instance».val J) ∧
        (∀ mm J ρ, GMemAt leads.val (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D
          D.members.length mm → RowRd w I mm.label none (fun _ => False) J ρ →
          ∃ y ∈ out.val, InstanceRep nodes q.2.2.1 y.«instance».val J ∧ Holds ps' y.reads ρ) ∧
        (∀ mm J, GMemAt leads.val (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D
          D.members.length mm → RowOf w I mm.label none J →
          ∃ y ∈ out.val, InstanceRep nodes q.2.2.1 y.«instance».val J) ∧
        ReadsOk ps' q.2.2.2 ∧ ∀ ρ, Holds ps' q.2.2.2 ρ ↔ Holds ps mine ρ ∨
          (∃ sd : Usize, w.ctx.evidence.site (Demand.zeroToOne I.path) = some sd.val ∧
            SiteSize I sd units.val ρ) ∨
          ∃ mm, GMemAt leads.val (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D
            D.members.length mm ∧ ∃ m, D.member mm.label = some m ∧ w.RowsRead I mm.label m ∧
            ρ = ⟨I.frame mm.label, m.expr⟩) ∧
      (∀ e, q.1 = .Err e →
        (∃ σ, PlaceRep nodes q.2.2.1 e σ ∧ (∃ n, AppliesLead w leads.val I.definition n ∧
          AppPlace w I n σ) ∧ Unfin q.2.1 ps' σ) ∨
        MRErr nodes w leads.val (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome D I q.2.1
          q.2.2.1 ps' e) ⦄ := by
  set NE := W.ctx.tables.application_of.entries.val.length with hNE
  set NU := units.val.length with hNU
  set NM := D.members.length with hNM
  set L0 := load W heap ps with hL0
  set G := gcF g NE NU NM L0 with hG
  have hA := grows_appF hg
  have hAi := grows_iterate hA NE
  have hM := grows_memB hg
  have hMi := grows_iterate hM NM
  set B0 := 2 * L0 + 3 * NU with hB0
  set BA := (appF g)^[NE] B0 with hBA
  have hB0A : B0 ≤ BA := hAi.2 B0
  have hBAG : BA ≤ G := hMi.2 BA
  have hGe : (NE + NM + 4) * G = NE * G + NM * G + 4 * G := by ring
  have hcl0 : heap.cells.val.length + ps.length ≤ L0 := by rw [hL0]; unfold load; omega
  unfold eval.query.world.World.global_children
  step with gv_instance_definition hI as ⟨d, hd⟩
  step with gv_instance_path hI as ⟨path, hpath⟩
  have hplen : I.path.length ≤ path.val := pathRep_length_le hw hpath
  have hplt : path.val < heap.cells.val.length := hpath.lt
  obtain ⟨one, heap1, hz, hG1, hone, -, -⟩ := zero_to_one_step heap hw path I.path hpath (by omega)
  have hsm1 : CellsSmall heap → CellsSmall heap1 := by
    have := zero_to_one_small_spec heap hw path I.path hpath (by omega)
    rw [hz, spec_ok] at this
    exact this.2.2.2.2
  rw [hz, bind_ok]
  obtain ⟨hS1, hl1⟩ := Stp.heap h hG1
  have hw1 := hG1.2.1
  refine spec_bind (hsite heap1 one (Demand.zeroToOne I.path) hw1 hone) ?_
  rintro site ⟨hsv, -⟩
  have hI1 := gv_instanceRep_ext hS1.ext hI
  refine spec_bind (own_sizes_spec hwe hc hw1 hS1.rep hI1 site units (fun sd _ => hu sd) hmine
    (by omega)) ?_
  rintro ⟨W2, heap2, mine1⟩ ⟨ps2, hS2, hl2, hcs2, hm2, hH2⟩
  dsimp only at hS2 hl2 hcs2 hm2 hH2
  have hl2' : load W2 heap2 ps2 ≤ B0 := by omega
  have hS12 := hS1.trans hS2
  step with idSet_new_spec as ⟨is, his⟩
  have hsr : ReadsOk ps2 is := ⟨[], his, by simp⟩
  have hI2 := gv_instanceRep_ext hS2.ext hI1
  have hc2 : WCtx nodes W2.ctx w := hS12.ctx ▸ hc
  have hE2 : W2.ctx.tables.application_of.entries.val.length = NE := by rw [hS12.ctx]
  have hX2 : (appF g)^[NE] (load W2 heap2 ps2) ≤ BA := hAi.1 hl2'
  have hNA : (NE + 2) * (appF g)^[NE] (load W2 heap2 ps2) ≤ (NE + NM + 4) * G :=
    Nat.mul_le_mul (by omega) (hX2.trans hBAG)
  refine spec_bind (global_apps_spec E hg hK hwe hc2 hS2.wf hS2.rep
    (s := { «instance» := i, reads := is }) hI2 hsr hd.1 leads hll hal (by rw [hE2]; omega)) ?_
  rintro ⟨r, W3, heap3, children⟩ ⟨ps3, hS3, hl3, hcs3, hok3, herr3⟩
  dsimp only at hS3 hl3 hcs3 hok3 herr3
  rw [hE2] at hl3 hok3
  have hl3' : load W3 heap3 ps3 ≤ BA := hl3.trans hX2
  have hS13 := hS12.trans hS3
  have hcs13 : CellsSmall heap → CellsSmall heap3 := fun h => hcs3 (hcs2 (hsm1 h))
  cases r with
  | Err e =>
    simp only [uncurry_apply_pair]
    rw [branch_err', bind_ok]
    simp only [from_residual_err', bind_ok, spec_ok]
    refine ⟨ps3, hS13, hl3'.trans hBAG, hcs13, fun o ho => (by cases ho), fun e' he' => ?_⟩
    injection he' with he'
    subst he'
    exact .inl (herr3 e rfl)
  | Ok u =>
    simp only [uncurry_apply_pair]
    rw [branch_ok', bind_ok]
    have hb : site.isSome = (w.ctx.evidence.site (Demand.zeroToOne I.path)).isSome := by
      rw [← hsv]; cases site <;> rfl
    dsimp only
    rw [hb]
    have hc3 : WCtx nodes W3.ctx w := hS13.ctx ▸ hc
    have hreq3 : RequestRep heap3 W3.ctx.request w.ctx.req := by
      rw [hS13.ctx]; exact gv_requestRep_ext hS13.ext hreq
    have hI3 := gv_instanceRep_ext hS3.ext hI2
    have hm3 := readsOk_mono hS3.pre hm2
    have hX3 : (memB g)^[NM] (load W3 heap3 ps3) ≤ G := hMi.1 hl3'
    have hNB : (NM + 2) * (memB g)^[NM] (load W3 heap3 ps3) ≤ (NE + NM + 4) * G :=
      Nat.mul_le_mul (by omega) hX3
    refine spec_bind (global_member_rows_spec E hg hK hwe hc3 hreq3 hS3.wf hS3.rep hI3 hd.1 hD hnl
      _ leads hm3 (by show (NM + 2) * (memB g)^[NM] (load W3 heap3 ps3) + 3 ≤ Usize.max; omega)) ?_
    rintro ⟨r1, W4, heap4, mine2⟩ ⟨ps4, hS4, hl4, hcs4, hok4, herr4⟩
    dsimp only at hS4 hl4 hcs4 hok4 herr4
    have hl4' : load W4 heap4 ps4 ≤ G := hl4.trans hX3
    have hS14 := hS13.trans hS4
    cases r1 with
    | Err e =>
      simp only [uncurry_apply_pair]
      rw [branch_err', bind_ok]
      simp only [from_residual_err', bind_ok, spec_ok]
      refine ⟨ps4, hS14, hl4', fun h => hcs4 (hcs13 h), fun o ho => (by cases ho), fun e' he' => ?_⟩
      injection he' with he'
      subst he'
      exact .inr (herr4 e rfl)
    | Ok val =>
      simp only [uncurry_apply_pair]
      rw [branch_ok', bind_ok]
      obtain ⟨hlen3, hra3, hch3, hcov3, hrf3⟩ := hok3 rfl
      obtain ⟨hlen4, hra4, hrow4, hrrd4, hrin4, hfin4, hmo4, hmH4⟩ := hok4 val rfl
      have hdr : (alloc.vec.Vec.deref val).val = val.val := by simp [alloc.vec.Vec.deref]
      have hp4 : ps4.length ≤ G := by
        have : ps4.length ≤ load W4 heap4 ps4 := by unfold load; omega
        omega
      have hchE : children.val.length ≤ NE * G :=
        hlen3.trans (Nat.mul_le_mul (le_refl _) (hX2.trans hBAG))
      have hvM : val.val.length ≤ NM * G := hlen4.trans (Nat.mul_le_mul (le_refl _) hX3)
      refine spec_bind (push_reached_spec (ps := ps4) children (alloc.vec.Vec.deref val)
        (by rw [hdr]; exact hra4) (by rw [hdr]; omega)) ?_
      rintro ch1 ⟨ys, hch1, hys⟩
      rw [hdr] at hys
      rw [spec_ok]
      have hnone : ∀ ρ, ¬ Holds ps2 is ρ := by
        rintro ρ ⟨x, hx, -⟩
        rw [idsOf_eq his] at hx
        cases hx
      have hsiteI : ∀ ρ, (∃ sd, site = some sd ∧ SiteSize I sd units.val ρ) ↔
          ∃ sd : Usize, w.ctx.evidence.site (Demand.zeroToOne I.path) = some sd.val ∧
            SiteSize I sd units.val ρ := by
        intro ρ
        constructor
        · rintro ⟨sd, rfl, hx⟩
          exact ⟨sd, by rw [← hsv]; rfl, hx⟩
        · rintro ⟨sd, hsd, hx⟩
          rw [← hsv] at hsd
          cases site with
          | none => cases hsd
          | some sd' =>
            simp only [Option.map_some, Option.some.injEq] at hsd
            exact ⟨sd', rfl, (UScalar.eq_of_val_eq hsd) ▸ hx⟩
      refine ⟨ps4, hS14, hl4', fun h => hcs4 (hcs13 h), fun out hout => ?_, fun e he => (by cases he)⟩
      injection hout with hout
      subst hout
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hmo4, fun ρ => ?_⟩
      · rw [hch1, List.length_append, hys.length_eq]
        rw [Nat.add_mul]
        omega
      · intro x hx
        rw [hch1] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact readsOk_mono hS4.pre (hra3 x hx)
        · obtain ⟨a, ha, hxa⟩ := forall₂_mem_left hys hx
          exact sameState_readsOk hxa (hra4 a ha)
      · intro x hx
        rw [hch1] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact readsFin_mono hS4.keeps.1.1.1 (readsFin_of his (hrf3 x hx))
        · obtain ⟨a, ha, hxa⟩ := forall₂_mem_left hys hx
          exact sameState_readsFin hxa (hfin4 a ha)
      · intro x hx
        rw [hch1] at hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨J, n, hJ, hl, ha, hr⟩ := appChild_mono hS4.ext hS4.pre (hra3 x hx) (hch3 x hx)
          refine .inl ⟨J, n, hJ, hl, ha, fun ρ => ?_⟩
          rw [hr ρ]
          exact ⟨fun h => h.resolve_left (hnone ρ), .inr⟩
        · obtain ⟨a, ha, hxa⟩ := forall₂_mem_left hys hx
          obtain ⟨mm, hmm, J, hJ, hro, hrd⟩ := hrow4 a ha
          exact .inr ⟨mm, hmm, J, hxa.1 ▸ hJ, hro, fun ρ h => hrd ρ (by
            rwa [← sameState_holds hxa])⟩
      · intro k e hk he hk1 hale J hJ
        have hk1' : e.key.1 = d := UScalar.eq_of_val_eq (by rw [hd.1]; exact hk1)
        obtain ⟨x, hx, hxr⟩ := hcov3 k e hk
          (by rw [hS12.ctx]; exact he) hk1' hale J hJ
        exact ⟨x, by rw [hch1]; exact List.mem_append_left _ hx, gv_instanceRep_ext hS4.ext hxr⟩
      · intro mm J ρ hm hr
        obtain ⟨a, ha, hJ, hh⟩ := hrrd4 mm J ρ hm hr
        obtain ⟨y, hy, hya⟩ := forall₂_mem_right hys ha
        exact ⟨y, by rw [hch1]; exact List.mem_append_right _ hy, hya.1 ▸ hJ,
          (sameState_holds hya ρ).mpr hh⟩
      · intro mm J hm hr
        obtain ⟨a, ha, hJ⟩ := hrin4 mm J hm hr
        obtain ⟨y, hy, hya⟩ := forall₂_mem_right hys ha
        exact ⟨y, by rw [hch1]; exact List.mem_append_right _ hy, hya.1 ▸ hJ⟩
      · rw [hmH4 ρ, holds_iff hS3.pre hm2, hH2 ρ, hsiteI ρ, or_assoc]

end Lemma.Link.QueryWorld
