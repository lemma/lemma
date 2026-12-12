module
public import Proofs.Query.RustGraphKnownOpen
public import Proofs.Query.RustClose
public import Proofs.Query.RustWorldRulesGiven

/-! Part C6b of goal 5: `consults_rows` (`consults_rows_spec`). For a `given` met (`GivenAt`, as
`AGiven` by `GivenRep`) of a member of its definition: the row keys of the value the request
supplies, of the shape of the member, with at most the rows of the limits and kept by the ends
(`SupKeys`, `EndsF`), as direct runs; and when a request of the world may yet supply it and its
member is not yet `walked`, the site walk of the member (`open_walk_spec`). A `given` of no member
adds nothing. The heap is preserved. Each distinct emitted direct key pays for its chain once. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryGraphKnown

open Lemma.Ir Lemma.Ir.Closure Lemma.Link Lemma.Link.TableSpec Lemma.Link.QueryTable
  Lemma.Link.QueryGraph Lemma.Link.RoomUnit Lemma.Link.QueryClose

/-! ## The length of a row key -/

theorem cost_le_costs {x : ReqVal} : ∀ {items : List ReqVal}, x ∈ items → x.cost ≤ ReqVal.costs items
  | [], h => by cases h
  | y :: ys, h => by
    rw [ReqVal.costs]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := cost_le_costs h; omega

/-- A row key is not empty and has at most as many segments as the value costs. -/
theorem rowKey_len {RV : ReqVal} {κ : Key} (h : ReqVal.RowKey RV κ) : κ ≠ [] ∧ 2 * κ.length ≤ RV.cost := by
  induction h with
  | @amount n fs f q rest l j hf hq =>
    refine ⟨by simp, ?_⟩
    have hl : (q ++ [Segment.label l]).length + 1 ≤ f.1.length := by rw [hq]; simp
    have hle : 8 * (f.1.length + 3) ≤ (fs.map fun f => 8 * (f.1.length + 3)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hf)
    rw [ReqVal.cost]; omega
  | rangeLo _ ih => exact ⟨ih.1, by rw [ReqVal.cost]; omega⟩
  | rangeHi _ ih => exact ⟨ih.1, by rw [ReqVal.cost]; omega⟩
  | item hx _ ih =>
    have := cost_le_costs hx
    exact ⟨ih.1, by rw [ReqVal.cost]; omega⟩

/-- A row key is a prefix of a factor of an amount nested in the supplied value. -/
theorem rowKey_reqPath {c : Ctx} {rv : ReqVal} {k : Key} (row : rv.RowKey k)
    (value : rv ∈ c.reqVals) : k ∈ c.reqPaths := by
  induction row with
  | @amount n fs f q rest l j hf eq =>
    exact .inr (.inr ⟨_, value, n, fs, f, rfl, hf, ⟨.position j :: rest, by simp [eq]⟩⟩)
  | rangeLo row ih =>
    obtain ⟨p, x, req, sub⟩ := value
    exact ih ⟨p, x, req, sub.head (by simp [ReqVal.parts])⟩
  | rangeHi row ih =>
    obtain ⟨p, x, req, sub⟩ := value
    exact ih ⟨p, x, req, sub.head (by simp [ReqVal.parts])⟩
  | @item items y k mem row ih =>
    obtain ⟨p, x, req, sub⟩ := value
    exact ih ⟨p, x, req, sub.head (show y ∈ (ReqVal.list items).parts from mem)⟩

/-- The branch that rejects the member shape contributes no direct run, regardless of value cost. -/
theorem no_supKeys_of_mismatch {c : Ctx} {L : Limits} {g : AGiven} {D : Definition}
    {m : MemberDecl} {v : ReqVal} (hd : c.prog.definitions[g.definition]? = some D)
    (hm : D.member g.label = some m) (sup : g.supplied = some v)
    (mismatch : ¬ Shape c g.definition g.label m.ty v) (k : Key) : ¬ SupKeys c L g k := by
  rintro ⟨D', m', v', hd', hm', sup', shape, -⟩
  rw [hd] at hd'; cases hd'
  rw [hm] at hm'; cases hm'
  rw [sup] at sup'; cases sup'
  exact mismatch shape

def ConsultSite (W : eval.query.world.World) (c : Ctx) (L : Limits) (g : AGiven)
    (ends : eval.query.graph.Ends) (walked : eval.table.KeyTable)
    (out : eval.query.graph.GraphBuilder) : Prop :=
  (∃ D m, c.prog.definitions[g.definition]? = some D ∧ D.member g.label = some m) →
    g.opens = true → keyGet walked g.definition g.label 0 = none →
      SiteRun W c L g.definition g.label ends out

/-- The heap is held throughout. The distinct direct keys and the site walk pay for the graph. -/
def ConsOut (nodes : List ir.program.Node) (W : eval.query.world.World) (w : World) (L : Limits)
    (heap : eval.heap.Heap) (g : AGiven) (ends : eval.query.graph.Ends)
    (walked : eval.table.KeyTable) (a : AClosed) (gsel : List AGiven) (direct : List BRun)
    (walks : List WPart) (N : Nat)
    (r : eval.query.world.World × eval.heap.Heap × eval.query.graph.GraphBuilder ×
      eval.table.KeyTable) : Prop :=
  r.1 = W ∧ HeapExtends heap r.2.1 ∧ WfHeap nodes r.2.1 ∧
    r.2.1.cells.val.length ≤ heap.cells.val.length ∧
    ConsultSite W w.ctx L g ends walked r.2.2.1 ∧
    (∃ dnew wnew A' E', PState a gsel (direct ++ dnew) (walks ++ wnew) w.ctx.prog.root L.rows
        r.2.2.1 A' E' ∧
      Sz r.2.2.1 (N + rowParts (emittedPool w.ctx L a) (direct ++ dnew) + walkCharge w.ctx g.definition g.label g.opens (keyGet walked g.definition g.label 0 = none) (TW W w.ctx L.rows)) ∧
      (∀ k, (∃ q ∈ dnew, List.Forall₂ SegPat.Spells q.2.1 k) ↔
        SupKeys w.ctx L g k ∧ EndsF w.ctx.prog w.ctx.ann ends k) ∧
      ∀ k, (∃ w' ∈ wnew, WSem w'.Ed L.rows w'.sel w.ctx.prog.root 0 k) ↔
        g.opens = true ∧ OpenWalk w.ctx L g.definition g.label (EndsSel w.ctx.prog ends) k ∧
          keyGet walked g.definition g.label 0 = none) ∧
    WfKeyTable r.2.2.2 ∧
    (∀ d' l', keyGet r.2.2.2 d' l' 0 ≠ none ↔ keyGet walked d' l' 0 ≠ none ∨
      (g.opens = true ∧ d' = g.definition ∧ l' = g.label ∧
        ∃ D m, w.ctx.prog.definitions[g.definition]? = some D ∧ D.member g.label = some m)) ∧
    r.2.2.2.entries.val.length ≤ walked.entries.val.length + 1

section Consults

variable {nodes : List ir.program.Node} {W : eval.query.world.World} {w : World} {L : Limits}
  {heap : eval.heap.Heap} {ps : List Place}
  {a : AClosed} {gsel : List AGiven} {direct : List BRun} {walks : List WPart}
  {b : eval.query.graph.GraphBuilder} {A : Built} {E : Nat}

/-- Without a member, `consults_rows` adds nothing. -/
theorem consOut_none {g : AGiven} (hw : WfHeap nodes heap)
    (hno : ¬ ∃ D m, w.ctx.prog.definitions[g.definition]? = some D ∧ D.member g.label = some m)
    (ends : eval.query.graph.Ends) (walked : eval.table.KeyTable) (hwk : WfKeyTable walked)
    (I : PState a gsel direct walks w.ctx.prog.root L.rows b A E) {N : Nat} (hS : Sz b (N + rowParts (emittedPool w.ctx L a) direct)) :
    ConsOut nodes W w L heap g ends walked a gsel direct walks N (W, heap, b, walked) := by
  refine ⟨rfl, heapExtends_refl _, hw, le_refl _, fun h => (hno h).elim,
    ⟨[], [], A, E, by simpa using I, (by simpa only [List.append_nil] using hS.mono (Nat.le_add_right _ _)), fun k => ?_, fun k => ?_⟩, hwk,
    fun d' l' => ?_, Nat.le_succ _⟩
  · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
    rintro ⟨D, m, rv, hD, hm, -⟩
    exact absurd ⟨D, m, hD, hm⟩ hno
  · simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
    rintro - ⟨⟨D, m, -, hD, hm, -⟩, -⟩
    exact absurd ⟨D, m, hD, hm⟩ hno
  · constructor
    · exact Or.inl
    · rintro (h | ⟨-, -, -, h⟩)
      · exact h
      · exact absurd h hno

/-- The open walk as the last step of `consults_rows`, when the member exists, after the direct
runs `dnew` of the row keys (none when no row key was added). -/
theorem consOut_walk {g : AGiven} (hC : CEnv nodes W w L heap ps)
    {D : Definition} {m : MemberDecl}
    (hD : w.ctx.prog.definitions[g.definition]? = some D) (hm : D.member g.label = some m)
    {d l : Usize} (hd : d.val = g.definition) (hl : l.val = g.label) (op : Bool)
    (hop : op = g.opens)
    (ends : eval.query.graph.Ends) (walked : eval.table.KeyTable) (hwk : WfKeyTable walked)
    (hwkl : walked.entries.val.length + 2 ≤ Usize.max) {heapX : eval.heap.Heap}
    (hx : HeapExtends heap heapX) (hwX : WfHeap nodes heapX)
    (hcX : heapX.cells.val.length ≤ heap.cells.val.length) {dnew : List BRun}
    (I : PState a gsel (direct ++ dnew) walks w.ctx.prog.root L.rows b A E) {N : Nat}
    (hS : Sz b (N + rowParts (emittedPool w.ctx L a) (direct ++ dnew)))
    (hdn : ∀ k, (∃ q ∈ dnew, List.Forall₂ SegPat.Spells q.2.1 k) ↔
      SupKeys w.ctx L g k ∧ EndsF w.ctx.prog w.ctx.ann ends k)
    (hroom : N + rowBudget w.ctx L a + walkCharge w.ctx g.definition g.label g.opens (keyGet walked g.definition g.label 0 = none) (TW W w.ctx L.rows) + 4 ≤ Usize.max) :
    (if op then (do
      let (b2, walked1) ← eval.table.KeyTable.insert walked (d, l, 0#usize) 0#usize
      if b2 then (do
        let units ← eval.query.graph.nameable_units W.ctx d l
        let s := alloc.vec.Vec.deref units
        let b3 ← eval.query.graph.site_walk W.ctx b 0#usize s W.rows_limit ends
        ok (W, heapX, b3, walked1))
      else ok (W, heapX, b, walked1))
    else ok (W, heapX, b, walked)) ⦃ r =>
      ConsOut nodes W w L heap g ends walked a gsel direct walks N r ⦄ := by
  have hdl : ∃ D m, w.ctx.prog.definitions[d.val]? = some D ∧ D.member l.val = some m :=
    ⟨D, m, hd ▸ hD, hl ▸ hm⟩
  have cap : rowParts (emittedPool w.ctx L a) (direct ++ dnew) ≤ rowBudget w.ctx L a := rowParts_le _
  subst op
  refine spec_mono (open_walk_spec hC hdl g.opens ends walked hwk hwkl I hS (by simpa only [hd, hl] using (show N + rowParts (emittedPool w.ctx L a) (direct ++ dnew) + _ + 4 ≤ Usize.max by omega)) heapX W) ?_
  rintro r ⟨h1, h2, site, ⟨wnew, A', E', hP, hS', hsem⟩, hwk', hwal, hlen⟩
  refine ⟨h1, by rw [h2]; exact hx, by rw [h2]; exact hwX, by rw [h2]; exact hcX,
    fun _ => by simpa only [hd, hl] using site, ⟨dnew, wnew, A', E', by simpa using hP, by simpa only [hd, hl] using hS', hdn, fun k => ?_⟩, hwk', fun d' l' => ?_, hlen⟩
  · rw [hsem k, hd, hl]
  · rw [hwal d', hd, hl]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h3, D, m, hD, hm⟩
    · rintro (h | ⟨h1, h2, h3, -⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h3⟩

/-- **`consults_rows`.** -/
theorem consults_rows_spec (hC : CEnv nodes W w L heap ps)
    {gR : eval.query.machine.GivenAt} {g : AGiven}
    (hg : GivenRep W.ctx.request.values.val heap ps gR g)
    (inClosure : g ∈ a.givens)
    (hgd : g.place.frame.instance.definition = g.definition)
    (hgc : ∀ rv, g.supplied = some rv → ∃ k, w.ctx.req k = some rv)
    (ends : eval.query.graph.Ends) (walked : eval.table.KeyTable) (hwk : WfKeyTable walked)
    (hwkl : walked.entries.val.length + 2 ≤ Usize.max)
    (I : PState a gsel direct walks w.ctx.prog.root L.rows b A E) {N : Nat} (hS : Sz b (N + rowParts (emittedPool w.ctx L a) direct))
    (hroom : N + rowBudget w.ctx L a + walkCharge w.ctx g.definition g.label g.opens (keyGet walked g.definition g.label 0 = none) (TW W w.ctx L.rows) + 4 ≤ Usize.max)
    (hheap : heap.cells.val.length < Usize.max) :
    eval.query.graph.consults_rows W heap b gR walked ends ⦃ r =>
      ConsOut nodes W w L heap g ends walked a gsel direct walks N r ⦄ := by
  unfold eval.query.graph.consults_rows
  rw [hC.kind]
  refine spec_bind (core.cmp.PartialEq.ne.trait_default.spec _ _ _ ?_) ?_
  · show eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq .Widening .Widening ⦃ _ ⦄
    rw [QueryWorld.kind_eq_spec, spec_ok]
    simp
  intro bb hbb
  have hbb' : bb = false := by simpa using hbb
  subst hbb'
  simp only [massert, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, bind_ok]
  have V := QueryWorld.vEnv_of_w hC.wc hC.wh hC.rep.2.1
  obtain ⟨-, hpl, -, hdef, hlab, -, hsup, hop⟩ := hg
  refine spec_bind (given_member V.prog V.tables gR.definition gR.label) ?_
  intro o ho
  rw [hdef] at ho
  cases hD : w.ctx.prog.definitions[g.definition]? with
  | none =>
    rw [hD] at ho
    dsimp only at ho
    subst ho
    rw [spec_ok]
    exact consOut_none hC.hw (by rintro ⟨D, m, hD', -⟩; rw [hD] at hD'; cases hD') ends walked hwk
      I hS
  | some D =>
    rw [hD] at ho
    dsimp only at ho
    rw [hlab] at ho
    cases hm : D.member g.label with
    | none =>
      rw [hm] at ho
      dsimp only at ho
      subst ho
      rw [spec_ok]
      exact consOut_none hC.hw (by
        rintro ⟨D', m, hD', hm'⟩; rw [hD] at hD'; cases hD'; rw [hm] at hm'; cases hm') ends walked
        hwk I hS
    | some md =>
      rw [hm] at ho
      dsimp only at ho
      obtain ⟨mR, rfl, hmr⟩ := ho
      dsimp only
      have hmd : D.member gR.label.val = some md := hlab ▸ hm
      cases hs : gR.supplied with
      | none =>
        have hgs : g.supplied = none := by
          rw [hs] at hsup
          cases hg' : g.supplied with
          | none => rfl
          | some x => rw [hg'] at hsup; exact hsup.elim
        exact consOut_walk hC hD hm hdef hlab gR.open hop ends walked hwk hwkl
          (heapExtends_refl _) hC.hw (le_refl _) (dnew := []) (by simpa using I)
          (by simpa using hS) (fun k => by
            simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
            rintro ⟨-, -, rv, -, -, h, -⟩
            rw [hgs] at h; cases h) hroom
      | some v =>
        obtain ⟨RV, hgs, hRV⟩ : ∃ RV, g.supplied = some RV ∧
            ReqValRep W.ctx.request.values.val heap v.val RV := by
          rw [hs] at hsup
          cases hg' : g.supplied with
          | none => rw [hg'] at hsup; exact hsup.elim
          | some RV => rw [hg'] at hsup; exact ⟨RV, rfl, hsup⟩
        obtain ⟨key, req⟩ := hgc RV hgs
        have valueCost := hC.rep.2.2.2.2.1 key RV req
        dsimp only
        refine spec_bind (placeTable_place_spec hC.table hpl) ?_
        rintro p ⟨hp, -⟩
        refine spec_bind (QueryWorld.shape_of_member_spec hC.rep hC.δ hC.set hC.wc.agree hC.wh hC.hw
          hC.req hp.1 (by rw [hgd]; exact hD) hmd hmr.2.1 hRV valueCost) ?_
        intro b2 hb2
        rw [hgd, hlab] at hb2
        cases b2 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact consOut_walk hC hD hm hdef hlab gR.open hop ends walked hwk hwkl
            (heapExtends_refl _) hC.hw (le_refl _) (dnew := []) (by simpa using I)
            (by simpa using hS) (fun k => by
              simp only [List.not_mem_nil, false_and, exists_false, false_iff, not_and]
              intro keys
              exact (no_supKeys_of_mismatch hD hm hgs (fun h => by simpa using hb2.mpr h) k keys).elim) hroom
        | true =>
          simp only [↓reduceIte]
          have hsh : Shape w.ctx g.definition g.label md.ty RV := hb2.mp rfl
          refine spec_bind (row_keys_spec W.ctx hC.hw hC.wh.wfReq hRV valueCost (by omega)) ?_
          rintro ⟨keys, heap1⟩ ⟨hx1, hw1, hc1, hkl, hsound, hcomp⟩
          dsimp only at hx1 hw1 hc1 hkl hsound hcomp ⊢
          subst heap1
          have keyLen (id : Usize) (hid : id ∈ keys.val) :
              ∃ κ, PathRep heap id.val κ ∧ κ ≠ [] ∧ Segment.position 0 ∉ κ ∧
                (Key.rows κ ≤ W.rows_limit.val → κ ∈ emittedPool w.ctx L a) := by
            obtain ⟨κ, hκ, row⟩ := hsound id hid
            have len := (rowKey_len row).2
            have small := hC.rep.2.2.2.2.2.2.2.2 key RV req
            have path := rowKey_reqPath row (c := w.ctx) ⟨key, RV, req, .refl⟩
            refine ⟨κ, hκ, (rowKey_len row).1, no_zero_rowKey hsh row, fun limit => ?_⟩
            classical
            exact Finset.mem_filter.mpr ⟨mem_rowPool hC.rep.2.2 path (by omega),
              g, inClosure, D, md, RV, hD, hm, hgs, hsh, row, hC.rows ▸ limit⟩
          refine spec_bind (rows_loop_spec hC.wc.agree ends W.rows_limit keys hw1 keyLen
            I hS (by change N + rowBudget w.ctx L a + 3 ≤ Usize.max; omega)) ?_
          rintro ⟨heap2, b3⟩ ⟨hx2, hw2, hc2, dnew, A2, E2, I2, hS2, hsem2⟩
          dsimp only at hx2 hw2 hc2 I2 hS2 hsem2 ⊢
          refine consOut_walk hC hD hm hdef hlab gR.open hop ends walked hwk hwkl
            (heapExtends_trans hx1 hx2) hw2 (by omega) I2 hS2 (fun k => ?_)
            hroom
          rw [hsem2 k]
          unfold RowsOf SupKeys
          rw [hC.rows]
          constructor
          · rintro ⟨id, hid, κ, hκ, rfl, hr, hF⟩
            obtain ⟨κ', hκ', hrk⟩ := hsound id hid
            obtain rfl := QueryWorld.pathRep_fun hκ hκ'
            exact ⟨⟨D, md, RV, hD, hm, hgs, hsh, hrk, hr⟩, hF⟩
          · rintro ⟨⟨D', m', rv, hD', hm', hs', -, hrk, hr⟩, hF⟩
            rw [hgs] at hs'; cases hs'
            obtain ⟨id, hid, hκ⟩ := hcomp k hrk
            exact ⟨id, hid, k, hκ, rfl, hr, hF⟩

end Consults

end Lemma.Link.QueryGraphKnown
