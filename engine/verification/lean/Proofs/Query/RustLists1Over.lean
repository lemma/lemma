module

public import Proofs.Query.SizeLists
public import Proofs.Query.RustLists1EwSpec
public import Proofs.Query.RustLists1FindAll
public import Proofs.Query.RustLists1BodyAbs
public import Proofs.Query.RustLists1Comp
public import Proofs.Query.RustLists1EndSpec

/-! **`over_list_spec`**, `over_list` of `astep/lists.rs` (the rule of a list operator with a body but
`map`, over one list `v` of its list place, a place pinned to `v`: `ListAt`), one post for the three
rules (`OverPost`):

- `filter`, `sort`, `sum`, `product`: `elementwise_spec` (`over_list_ew`);
- `find`: `find_spec` (`over_list_find`);
- `any`, `all`: `element_places_spec` and `anyAll_junction_spec` (`over_list_junction`).

**`over_lists_spec`**: the loop over the lists of a list place, none or one. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryLists

open Lemma.Link Lemma.Link.HeapSpec Lemma.Ir Lemma.Ir.AbsStep Lemma.Ir.RecordJoin
open Lemma.Link.QueryTable Lemma.Link.QuerySearch Lemma.Link.Lists Lemma.Link.QueryDecide
open Lemma.plan.occurrences.Direct.Insts
open Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family

/-! ## The rule of the node -/

/-- `over_list` at `filter`, `sort`, `sum` or `product` is `elementwise` with the body. -/
theorem over_list_ew {heap : eval.heap.Heap}
    {«at» : eval.query.astep.lists.At} (v : Usize) (g : eval.query.astep.Gathered)
    (more : alloc.vec.Vec eval.outcome.Place) {lI eI : Usize}
    (hnode : «at».ctx.program.exprs.nodes.val[«at».place.expr.val]? = some (.Filter lI eI) ∨
      (∃ d, «at».ctx.program.exprs.nodes.val[«at».place.expr.val]? = some (.Sort lI eI d)) ∨
      (∃ ty, «at».ctx.program.exprs.nodes.val[«at».place.expr.val]? = some (.Sum lI eI ty)) ∨
      «at».ctx.program.exprs.nodes.val[«at».place.expr.val]? = some (.Product lI eI)) :
    Lemma.Size.directOver heap «at» v g more =
      Lemma.Size.directEw heap «at» v eI g more := by
  unfold Lemma.Size.directOver Lemma.Size.rowCall eval.query.astep.lists.over_list
  rcases hnode with h | ⟨d, h⟩ | ⟨ty, h⟩ | h <;> rw [HeapSpec.vec_index_ok h, bind_ok] <;> rfl

/-- `over_list` at `find` is `find` with the condition. -/
theorem over_list_find {heap : eval.heap.Heap}
    {«at» : eval.query.astep.lists.At} (v : Usize) (g : eval.query.astep.Gathered)
    (more : alloc.vec.Vec eval.outcome.Place) {lI eI : Usize}
    (hnode : «at».ctx.program.exprs.nodes.val[«at».place.expr.val]? = some (.Find lI eI)) :
    Lemma.Size.directOver heap «at» v g more = (do
      let (r, heap1, g1, _) ← eval.query.astep.lists.try_find Lemma_irEvalSteps_listsFindBuffer
        directIds (Lemma_irPlanTypingSlot eval.outcome.Place) directReps (Lemma_irPlanTypingSlot Bool)
        (Lemma_irPlanTypingSlot Candidate) heap «at» v eI g ()
      ok (r, heap1, g1, more)) := by
  unfold Lemma.Size.directOver Lemma.Size.rowCall eval.query.astep.lists.over_list
  rw [HeapSpec.vec_index_ok hnode, bind_ok]
  simp only [Std.bind_assoc,uncurry,bind_ok]
  rfl

/-- `over_list` at `any` (`b = true`) or `all` (`b = false`) is the junction over the element
places, after the list. -/
theorem over_list_junction {heap : eval.heap.Heap}
    {«at» : eval.query.astep.lists.At} (v : Usize) (g : eval.query.astep.Gathered)
    (more : alloc.vec.Vec eval.outcome.Place) {lI eI : Usize} (b : Bool)
    (hnode : «at».ctx.program.exprs.nodes.val[«at».place.expr.val]? =
      some (if b then .Any lI eI else .All lI eI)) :
    Lemma.Size.directOver heap «at» v g more = (do
      let ((_, ps), heap1) ← Lemma.Link.QueryLists.directElements heap «at».place v eI
      let (r, heap2, g1) ← Lemma.Link.QueryLists.directJunction heap1 «at».look (some «at».rho)
        (alloc.vec.Vec.deref ps) b g
      ok (r, heap2, g1, more)) := by
  unfold Lemma.Size.directOver Lemma.Size.rowCall eval.query.astep.lists.over_list
  cases b <;> rw [HeapSpec.vec_index_ok hnode, bind_ok] <;>
    simp only [Bool.false_eq_true,↓reduceIte,Std.bind_assoc,uncurry,bind_ok] <;> exact Lemma.Size.direct_quantifier ..

theorem grew_kept {nodes : List ir.program.Node}
    {heap heap' : eval.heap.Heap} {k : Nat} (h : Grew nodes heap heap' k) (hcs : CellsSmall heap) :
    Kept nodes heap heap' :=
  ⟨h.1, h.2.1, h.2.2.2 hcs⟩

/-! ## One list -/

section

variable {w : Late.World} {A : Annotations} {«at» : eval.query.astep.lists.At} {heap : eval.heap.Heap}
  {gv : List Place} {R : Place → ARec} {Φ : Ir.Frame} {x l e : Expr} {vI : Usize} {v : Value}
  {ts : List Thunk} {g : eval.query.astep.Gathered} {Ag : ARep} {rs : List Place} {any : Bool}
  {T : Outcome → Prop} {more : alloc.vec.Vec eval.outcome.Place}

theorem ListAt.raise (P : ListAt w A «at» heap gv R Φ x l vI v ts) :
    RaiseEnv «at».ctx w.ctx := by
  rw [P.ctx]
  exact ⟨P.reps.env.ctxRep.1, P.reps.env.wf.1, P.reps.env.delta, P.reps.env.wf.2.2.2.2⟩

theorem over_find_result (P : ListAt w A «at» heap gv R Φ (.find l e) l vI v ts)
    {r : core.result.Result Unit eval.query.table.Halt} {heap1 : eval.heap.Heap}
    {g1 : eval.query.astep.Gathered}
    (herr : ∀ err, r = .Err err → ∃ q, err = .Need q ∧ g1 = g ∧
      Grew «at».look.ctx.program.exprs.nodes.val heap heap1 (3 * ts.length) ∧
      FindErr «at».look.ctx.program.exprs.nodes.val heap1 gv R (elementPlaces (.find l e) Φ ts e) ts q)
    (hok : ∀ u, r = .Ok u → Grew «at».look.ctx.program.exprs.nodes.val heap heap1 (3 * ts.length + 3) ∧
      FindOk «at».look.ctx.program.exprs.nodes.val w R Φ l e ts Ag rs T heap1 g1) :
    OverPost «at».look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, .find l e⟩ rs T more
      (r,heap1,g1,more) := by
  have hcs := P.room.2
  have F := P.reps.env.fam
  have hl : Late.MayOut w ⟨Φ, l⟩ (.val v) := (P.pin _).mpr rfl
  refine ⟨?_, fun e' he' => ?_, fun u hu => ?_⟩
  · cases r with
    | Err e' =>
      obtain ⟨q, -, -, hG, -⟩ := herr e' rfl
      exact grew_kept hG hcs
    | Ok u => exact grew_kept (hok u rfl).1 hcs
  · obtain ⟨q, rfl, -, -, π, hq, hng, hk⟩ := herr e' he'
    refine askErr_one hq ⟨hng, ?_⟩
    rcases hk with ⟨k, hk, -⟩ | ⟨-, k, ⟨a, e'', Ψ, -, -, ht, rfl⟩, -⟩
    · refine wanted_element F P.place.good (b := e) rfl (fun h => P.fix h) hl P.elems ?_
      have hkl := (List.getElem?_eq_some_iff.mp hk).1
      rw [fScan_get hkl] at hk
      exact List.mem_of_getElem? hk
    · exact wanted_picked F P.place.good (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))) (fun h => P.fix h) hl P.elems
        (List.mem_of_getElem? ht) (by simp [Thunk.reads])
  · obtain ⟨-, C, rs', hgC, hC, -, hnd, hrs'⟩ := hok u hu
    exact ⟨rfl, C, rs', hgC, hC, hnd, hrs'⟩

/-- `over_list` at `find`. -/
theorem over_list_find_spec (P : ListAt w A «at» heap gv R Φ (.find l e) l vI v ts)
    (hg : GatheredRep «at».look.ctx.program.exprs.nodes.val heap g Ag rs any)
    (hAg : Exact (Clo T) Ag) (hroomR : rs.length + 2 * ts.length + 3 ≤ Usize.max) :
    Lemma.Size.directOver heap «at» vI g more ⦃ r =>
      OverPost «at».look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, .find l e⟩ rs T more r ⦄ := by
  have hN : «at».look.ctx.program.exprs.nodes.val = «at».ctx.program.exprs.nodes.val := by
    rw [P.ctx]
  obtain ⟨lI, eI, hnode, -, he⟩ : ∃ lI eI : Usize,
      «at».look.ctx.program.exprs.nodes.val[«at».place.expr.val]? = some (.Find lI eI) ∧
      ExprRep «at».look.ctx.program.exprs.nodes.val lI.val l ∧
      ExprRep «at».look.ctx.program.exprs.nodes.val eI.val e := by
    cases P.place.rep.2 with
    | find h hl he => exact ⟨_, _, h, hl, he⟩
  rw [over_list_find vI g more (by rw [← hN]; exact hnode)]
  refine spec_bind (find_spec hN P.reps.env.wf.1.1 P.reps.env.wf.2.2.1 P.room P.raise P.reps.reps
    P.reps.recs P.place.rep.1 P.place.rep.2 he P.rho P.val P.elems P.pin P.fix hg hAg hroomR) ?_
  rintro ⟨r, heap1, g1, ⟨⟩⟩ ⟨herr, hok, -⟩
  dsimp only at herr hok
  simp only [Std.uncurry_apply_pair, spec_ok]
  exact over_find_result P herr hok

theorem after_element_places (P : ListAt w A «at» heap gv R Φ x l vI v ts) {b : Bool}
    (hxb : (x = .any l e ∧ b = true) ∨ (x = .all l e ∧ b = false))
    (hg : GatheredRep «at».look.ctx.program.exprs.nodes.val heap g Ag rs any)
    (hAg : Exact (Clo T) Ag) (hroomR : rs.length + 2 * ts.length + 3 ≤ Usize.max)
    (hroomA : Ag.size + 2 ≤ Usize.max) {heap1 : eval.heap.Heap}
    {pv : alloc.vec.Vec eval.outcome.Place}
    (hG1 : Grew «at».look.ctx.program.exprs.nodes.val heap heap1 (3 * ts.length))
    (hpv : List.Forall₂ (PlaceRep «at».look.ctx.program.exprs.nodes.val heap1)
      pv.val (elementPlaces x Φ ts e)) :
    directJunction heap1 «at».look (some «at».rho) (alloc.vec.Vec.deref pv) b g ⦃ r =>
      OverPost «at».look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, x⟩ rs T more
        (r.1,r.2.1,r.2.2,more) ⦄ := by
  have hn := P.reps.env.wf.1.1
  have hcs := P.room.2
  have hcl : heap.cells.val.length ≤ heapRoom := P.room.1
  have hbig : 4294967295 ≤ Usize.max := by scalar_tac
  have hl : Late.MayOut w ⟨Φ, l⟩ (.val v) := (P.pin _).mpr rfl
  have hn30 : ts.length ≤ stepRoom := P.room.asList_len P.val P.elems
  have hrr1 := readRepsRep_mono hG1.1 P.reps.reps
  have hg1 := gatheredRep_mono hG1.1 hg
  have hrho1 := placeRep_mono (nodesMono_refl _) hG1.1 P.rho
  have hpv' : List.Forall₂ (PlaceRep «at».look.ctx.program.exprs.nodes.val heap1)
      (alloc.vec.Vec.deref pv).val (elementPlaces x Φ ts e) := by
    rw [Lemma.Proofs.deref_val]
    exact hpv
  have hl1 : heap1.cells.val.length ≤ heap.cells.val.length + 3 * ts.length := hG1.2.2.1
  refine spec_mono (anyAll_junction_spec hn hG1.2.1 hrr1 P.reps.recs
    (fun ρ h => by have := given_size P.reps.reps ρ h; omega) hxb P.pin P.elems P.fix hrho1 hpv'
    hg1 hAg (by omega) (by omega) hroomA) ?_
  rintro ⟨r, heap2, g2⟩ ⟨herr, hok⟩
  dsimp only at herr hok
  refine ⟨?_, fun e' he' => ?_, fun u hu => ?_⟩
  · cases r with
    | Err e' =>
      obtain ⟨rfl, -⟩ := herr e' rfl
      exact grew_kept hG1 hcs
    | Ok u => exact grew_kept (hG1.trans (hok u rfl).2.1) hcs
  · obtain ⟨rfl, -, q, k, π, rfl, hk, hng, -, hq'⟩ := herr e' he'
    have hk' : (elementPlaces x Φ ts e)[k]? = some π := by
      obtain ⟨tl, htl⟩ := jScan_prefix b R (elementPlaces x Φ ts e)
      rw [← htl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
      exact hk
    obtain ⟨t, ht, htr⟩ := Lemma.Link.forall₂_getElem?' hpv' hk'
    rw [hq'] at ht
    cases ht
    refine askErr_one htr ⟨hng, wanted_element P.reps.env.fam P.place.good (b := e)
      (by rcases hxb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl) (fun h => P.fix h) hl P.elems
      (List.mem_of_getElem? hk')⟩
  · obtain ⟨-, -, C, rs', hgC, hC, -, hnd, hrs', -⟩ := hok u hu
    exact ⟨rfl, C, rs', hgC, hC, hnd, hrs'⟩

/-- `over_list` at `any` (`b = true`) and `all` (`b = false`). -/
theorem over_list_anyAll_spec (P : ListAt w A «at» heap gv R Φ x l vI v ts) {b : Bool}
    (hxb : (x = .any l e ∧ b = true) ∨ (x = .all l e ∧ b = false))
    (hg : GatheredRep «at».look.ctx.program.exprs.nodes.val heap g Ag rs any)
    (hAg : Exact (Clo T) Ag) (hroomR : rs.length + 2 * ts.length + 3 ≤ Usize.max)
    (hroomA : Ag.size + 2 ≤ Usize.max) :
    Lemma.Size.directOver heap «at» vI g more ⦃ r =>
      OverPost «at».look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, x⟩ rs T more r ⦄ := by
  have hN : «at».look.ctx.program.exprs.nodes.val = «at».ctx.program.exprs.nodes.val := by
    rw [P.ctx]
  have hn := P.reps.env.wf.1.1
  have hw := P.reps.env.wf.2.2.1
  have hop := P.place.rep.2
  obtain ⟨lI, eI, hnode, he⟩ : ∃ lI eI : Usize,
      «at».look.ctx.program.exprs.nodes.val[«at».place.expr.val]? =
        some (if b then .Any lI eI else .All lI eI) ∧
      ExprRep «at».look.ctx.program.exprs.nodes.val eI.val e := by
    rcases hxb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hop with
      | any h _ he => exact ⟨_, _, h, he⟩
    · cases hop with
      | all h _ he => exact ⟨_, _, h, he⟩
  rw [over_list_junction vI g more b (by rw [← hN]; exact hnode)]
  obtain ⟨⟨⟨tv, pv⟩, heap1⟩, hep, hG1, -, hpv⟩ := spec_imp_exists
    (element_places_spec hw hn P.room «at».place vI eI P.val P.elems P.place.rep.1 hop he)
  rw [hep, bind_ok]
  dsimp only at hG1 hpv
  refine spec_bind (after_element_places (more := more) P hxb hg hAg hroomR hroomA
    (pv := pv) hG1 hpv) ?_
  rintro ⟨r,h2,g2⟩ post
  simp only [Std.uncurry_apply_pair, spec_ok]
  exact post

/-- **`over_list`** of `astep/lists.rs`: the rule of a list operator with a body but `map` over the
one list `v` (at `vI`) of its list place, pinned to `v`. -/
theorem over_list_spec (P : ListAt w A «at» heap gv R Φ x l vI v ts) (hX : ListBody x l e)
    (hg : GatheredRep «at».look.ctx.program.exprs.nodes.val heap g Ag rs any)
    (hAg : Exact (Clo T) Ag) (hmore : more.val.length + ts.length ≤ Usize.max)
    (hroomR : rs.length + 2 * ts.length + 3 ≤ Usize.max) (hroomA : Ag.size + 2 ≤ Usize.max) :
    Lemma.Size.directOver heap «at» vI g more ⦃ r =>
      OverPost «at».look.ctx.program.exprs.nodes.val w A heap gv ⟨Φ, x⟩ rs T more r ⦄ := by
  rcases hX with hX | rfl | rfl | rfl
  · have hN : «at».look.ctx.program.exprs.nodes.val = «at».ctx.program.exprs.nodes.val := by
      rw [P.ctx]
    have hop := P.place.rep.2
    obtain ⟨eI, he, heq⟩ : ∃ eI : Usize,
        ExprRep «at».look.ctx.program.exprs.nodes.val eI.val e ∧
        Lemma.Size.directOver heap «at» vI g more =
          Lemma.Size.directEw heap «at» vI eI g more := by
      rcases id hX with rfl | ⟨d, rfl⟩ | ⟨ty, rfl⟩ | rfl
      · cases hop with
        | filter h _ he => exact ⟨_, he, over_list_ew vI g more (Or.inl (by rw [← hN]; exact h))⟩
      · cases hop with
        | sort h _ he =>
          exact ⟨_, he, over_list_ew vI g more (Or.inr (Or.inl ⟨_, by rw [← hN]; exact h⟩))⟩
      · cases hop with
        | sum h _ he _ =>
          exact ⟨_, he, over_list_ew vI g more
            (Or.inr (Or.inr (Or.inl ⟨_, by rw [← hN]; exact h⟩)))⟩
      · cases hop with
        | product h _ he =>
          exact ⟨_, he, over_list_ew vI g more
            (Or.inr (Or.inr (Or.inr (by rw [← hN]; exact h))))⟩
    rw [heq]
    exact elementwise_spec P hX he hg hAg hmore (by omega)
  · exact over_list_find_spec P hg hAg hroomR
  · exact over_list_anyAll_spec P (Or.inl ⟨rfl, rfl⟩) hg hAg hroomR hroomA
  · exact over_list_anyAll_spec P (Or.inr ⟨rfl, rfl⟩) hg hAg hroomR hroomA

end

/-! ## The loop -/

/-- A result of `over_list`. -/
abbrev ORes := core.result.Result Unit eval.query.table.Halt × eval.heap.Heap ×
  eval.query.astep.Gathered × alloc.vec.Vec eval.outcome.Place

/-- **`over_lists`** over no list or one list: a stop for want of an index, nothing, or `over_list`
once, in the room of a step. -/
theorem over_lists_with_storage {M : Type}
    {find : eval.steps_lists.FindBuffer M} {buf : eval.query.astep.SearchBuffer M}
    {step : eval.query.astep.SearchStep M} {reps : plan.typing.Slot M eval.query.table.Rep}
    {flags : plan.typing.Slot M Bool} {hits : plan.typing.Slot M Candidate} {state : M} (heap : eval.heap.Heap) («at» : eval.query.astep.lists.At)
    (lists : Slice Usize) (g : eval.query.astep.Gathered)
    (more : alloc.vec.Vec eval.outcome.Place) {Q : ORes → M → Prop}
    (hstop : heapRoom < heap.cells.val.length ∨ heapRoom < g.reads.val.length →
      Q (.Err (.Stop .Index), heap, g, more) state)
    (h : (lists.val = [] ∧ Q (.Ok (), heap, g, more) state) ∨ ∃ vI, lists.val = [vI] ∧
      (heap.cells.val.length ≤ heapRoom → g.reads.val.length ≤ heapRoom →
        eval.query.astep.lists.over_list find buf step reps flags hits heap «at» vI g more state ⦃ r => Q (r.1,r.2.1,r.2.2.1,r.2.2.2.1) r.2.2.2.2 ⦄)) :
    eval.query.astep.lists.over_lists find buf step reps flags hits heap «at» lists g more state ⦃ r => Q (r.1,r.2.1,r.2.2.1,r.2.2.2.1) r.2.2.2.2 ⦄ := by
  unfold eval.query.astep.lists.over_lists eval.query.astep.lists.over_lists_loop
  have hl1 : lists.val.length ≤ 1 := by
    rcases h with ⟨h, -⟩ | ⟨vI, h, -⟩ <;> rw [h] <;> simp
  apply loop.spec_decr_nat
    (measure := fun x : eval.heap.Heap × eval.query.astep.Gathered ×
      alloc.vec.Vec eval.outcome.Place × M × Usize => 1 - x.2.2.2.2.val)
    (inv := fun x => x = (heap, g, more, state, 0#usize) ∨
      (lists.val.length ≤ x.2.2.2.2.val ∧ Q (.Ok (), x.1, x.2.1, x.2.2.1) x.2.2.2.1))
  · rintro ⟨heap1, g1, more1, mid, k⟩ hI
    unfold eval.query.astep.lists.over_lists_loop.body
    have hsl := Slice.len_val lists
    have fin : lists.val.length ≤ k.val → Q (.Ok (), heap1, g1, more1) mid →
        ¬ (k < Slice.len lists) := fun h1 _ => by scalar_tac
    rcases hI with hI | ⟨hk, hQ⟩
    · simp only [Prod.mk.injEq] at hI
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hI
      rcases h with ⟨h0, hQ⟩ | ⟨vI, h1, hP⟩
      · simp only [fin (by rw [h0]; simp) hQ, ↓reduceIte]
        exact (spec_ok _).mpr hQ
      · have hlt : 0#usize < Slice.len lists := by
          have : lists.val.length = 1 := by rw [h1]; rfl
          scalar_tac
        simp only [hlt, ↓reduceIte]
        obtain ⟨r2, hr2, hr2v⟩ := spec_imp_exists
          (WorldEnsure.table_room_exact (alloc.vec.Vec.len heap1.cells))
        rw [hr2, bind_ok]
        cases r2 with
        | Err h =>
          simp only at hr2v
          obtain ⟨rfl,full⟩ := hr2v
          simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
          exact hstop (Or.inl (by simpa using full))
        | Ok _ =>
        simp only [QueryWorld.branch_ok', bind_ok]
        obtain ⟨r3, hr3, hr3v⟩ := spec_imp_exists
          (WorldEnsure.table_room_exact (alloc.vec.Vec.len g1.reads))
        rw [hr3, bind_ok]
        cases r3 with
        | Err h =>
          simp only at hr3v
          obtain ⟨rfl,full⟩ := hr3v
          simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
          exact hstop (Or.inr (by simpa using full))
        | Ok _ =>
        simp only [QueryWorld.branch_ok', bind_ok]
        rw [Lemma.Link.typ_slice_index _ _ _ (show lists.val[(0#usize).val]? = some vI by rw [h1]; rfl),
          bind_ok]
        refine spec_bind (hP (by simpa using hr2v) (by simpa using hr3v)) ?_
        rintro ⟨r4, heap2, g2, more2, next⟩ hp
        dsimp only at hp
        simp only [Std.uncurry_apply_pair]
        cases r4 with
        | Err e =>
          simp only [QueryWorld.branch_err', bind_ok, QueryWorld.from_residual_err', spec_ok]
          exact hp
        | Ok u =>
          obtain ⟨k1, hk1, hk1v⟩ := Cursor.usize_succ (k := 0#usize) (by scalar_tac)
          simp only [QueryWorld.branch_ok', bind_ok]
          rw [hk1, bind_ok, spec_ok]
          dsimp only
          have : k1.val = 1 := by simpa using hk1v
          exact ⟨Or.inr ⟨by omega, hp⟩, by simp [this]⟩
    · dsimp only at hk hQ ⊢
      simp only [fin hk hQ, ↓reduceIte]
      exact (spec_ok _).mpr hQ
  · exact Or.inl rfl

theorem over_lists_spec (heap : eval.heap.Heap) («at» : eval.query.astep.lists.At)
    (lists : Slice Usize) (g : eval.query.astep.Gathered)
    (more : alloc.vec.Vec eval.outcome.Place) {Q : ORes → Prop}
    (hstop : heapRoom < heap.cells.val.length ∨ heapRoom < g.reads.val.length → Q (.Err (.Stop .Index), heap, g, more))
    (h : (lists.val = [] ∧ Q (.Ok (), heap, g, more)) ∨ ∃ vI, lists.val = [vI] ∧
      (heap.cells.val.length ≤ heapRoom → g.reads.val.length ≤ heapRoom →
        Lemma.Size.directOver heap «at» vI g more ⦃ Q ⦄)) :
    Lemma.Size.directBatch heap «at» lists g more ⦃ Q ⦄ := by
  unfold Lemma.Size.directBatch
  refine spec_bind (over_lists_with_storage (Q := fun r _ => Q r) heap «at» lists g more hstop ?_) ?_
  · rcases h with none | ⟨v,hv,one⟩
    · exact .inl none
    · refine .inr ⟨v,hv,fun hh hg => ?_⟩
      rw [Lemma.Size.over_direct]
      refine spec_bind (one hh hg) ?_
      rintro ⟨r,h1,g1,m1⟩ hq
      exact (spec_ok _).mpr hq
  · rintro ⟨r,h1,g1,m1,⟨⟩⟩ hq
    exact (spec_ok _).mpr hq

end Lemma.Link.QueryLists
