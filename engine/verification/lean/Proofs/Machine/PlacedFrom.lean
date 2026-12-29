module
public import Proofs.Machine.PlacedAdd
public import Proofs.Machine.TotalModel
public import Proofs.Machine.PlacedSem
public import Proofs.Machine.ForwardValue
public import Proofs.Machine.TypedFacts
public import Proofs.Machine.SweepPlace
public import Proofs.Machine.ScanCore
public import Proofs.Machine.CostReads
public import Proofs.Encode.IntakeReach
public import Proofs.Encode.IntakeParts
public import Proofs.Plan.OccRep
public import Proofs.CommonRust

/-! `placed_from`, the run from a place of the request and the places that
it gives (`PlacedStep`): the places its rule reads, which the machine kept when it made the entry,
and the parts of its expression in its frame (`rule_places`), the body of a list operator in the
frame of each element of its list (`add_element_places`), and the places that its value gives and
the sizes of the units of the instances inside it (`add_value_places`). An earlier queued
producer can supply the value edges. The closed queue contains every `PlacedStep` edge. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Link.Encode Lemma.Ir

/-- The places of the rule of a place: the places that its entry reads, and the parts of its
expression in its frame. -/
def RulePlaces (es : List Entry) (π0 π : Place) : Prop :=
  (∃ e ∈ es, e.place = π0 ∧ π ∈ e.reads) ∨ ∃ x ∈ π0.expr.framedParts, π = ⟨π0.frame, x⟩

/-- The parts outside the bodies of a node are the parts of its expression in its frame. -/
theorem framedParts_rep {nodes : List ir.program.Node} {i : Nat} {e : Expr} {n : ir.program.Node}
    (h : ExprRep nodes i e) (hn : nodes[i]? = some n) :
    List.Forall₂ (fun j x => ExprRep nodes j x) (partsOutside n) e.framedParts := by
  obtain ⟨n', hn', hnone, hsome⟩ := exprRep_partsOutside h
  rw [hn] at hn'
  obtain rfl := Option.some.inj hn'
  unfold Expr.framedParts
  rcases hb : e.bodyOp? with _ | ⟨l, b⟩
  · exact hnone hb
  · obtain ⟨j, hj, hl⟩ := hsome l b hb
    rw [hj]
    exact List.Forall₂.cons hl .nil

/-- `storage::room` of the length of a vector. -/
theorem room_len_spec {T : Type} (v : alloc.vec.Vec T) :
    ∃ r, eval.storage.room (alloc.vec.Vec.len v) = ok r ∧
      match r with
      | .Ok _ => v.val.length ≤ heapRoom
      | .Err s => s = .Index ∧ heapRoom < v.val.length := by
  obtain ⟨r, hr, hpost⟩ := spec_imp_exists (room_spec (alloc.vec.Vec.len v))
  refine ⟨r, hr, ?_⟩
  cases r with
  | Ok u =>
    have h : (alloc.vec.Vec.len v).val ≤ heapRoom := hpost
    rw [alloc.vec.Vec.len_val] at h
    exact h
  | Err s =>
    refine ⟨hpost.1, ?_⟩
    have h : heapRoom < (alloc.vec.Vec.len v).val := hpost.2
    rw [alloc.vec.Vec.len_val] at h
    exact h

/-- `rule_places`: the places that the entry of a place reads, kept beside the memo, and the parts
of its expression in its frame. The places that an entry reads are entries of the memo, so the
distinct ones are at most half of the indices. -/
theorem try_rule_places_spec {M : Type} {c : Ctx} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {es : List Entry} {memo : eval.outcome.Memo} {trail : eval.machine.Trail}
    {p : eval.outcome.Place} {π0 : Place}
    (writer : PlaceWriter M (es.length + π0.expr.framedParts.length))
    (state : M) (live : writer.live state)
    (hn : WfExprs ctx.program.exprs.nodes.val) (hw : WfHeap ctx.program.exprs.nodes.val heap)
    (hm : MemoRep c ctx.program.exprs.nodes.val heap memo es) (hA : IsAnswer c es)
    (hd : Lemma.Bytes.MemoDoubled memo)
    (hk : KeptRep ctx.program.exprs.nodes.val heap trail.reads es)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0) (he : HasEntry es π0)
    (hparts : π0.expr.parts.length ≤ stepRoom) (hmax : 2 ^ 32 - 1 ≤ Usize.max) :
    eval.machine.try_rule_places writer.table writer.slot ctx memo trail p state ⦃ r =>
      writer.ResultOf r fun out =>
      ∃ ps, PlaceSetRep ctx.program.exprs.nodes.val heap out ps ∧ ps.Nodup ∧
        ps.length ≤ es.length + π0.expr.framedParts.length ∧
        ps.length ≤ Usize.max / 2 + stepRoom ∧ ∀ π, π ∈ ps ↔ RulePlaces es π0 π ⦄ := by
  unfold eval.machine.try_rule_places
  step with index_of_spec hn hw hm hp as ⟨o, ho⟩
  cases o with
  | none =>
    exfalso
    obtain ⟨e, he1, hep⟩ := he
    exact (ho.1.mp rfl) e he1 hep
  | some k =>
    obtain ⟨e, hek, hep⟩ := ho.2 k rfl
    simp only
    obtain ⟨rs, hrs, hrse⟩ := Lemma.Link.forall₂_getElem?' hk hek
    simp only [vec_index_usize_ok _ _ _ hrs, bind_ok]
    have hesl : es.length ≤ Usize.max / 2 := by
      have h1 := List.Forall₂.length_eq hm.1
      have h2 : 2 * memo.entries.val.length ≤ memo.slots.val.length := hd.1
      have h3 : memo.slots.val.length ≤ Usize.max := memo.slots.property
      omega
    -- the places that the entry reads
    have hrd : ∀ π, π ∈ e.reads ↔ ∃ e' ∈ es, e'.place = π0 ∧ π ∈ e'.reads := by
      intro π
      constructor
      · intro h; exact ⟨e, List.mem_of_getElem? hek, hep, h⟩
      · rintro ⟨e', he', hp', hr'⟩
        have : e' = e :=
          List.inj_on_of_nodup_map hA.1 he' (List.mem_of_getElem? hek) (hp'.trans hep.symm)
        subst this
        exact hr'
    have hreadsE : ∀ l : List Place, l.Nodup → (∀ π ∈ l, π ∈ e.reads) →
        l.length ≤ es.length := fun l hl hsub =>
      (nodup_places_length_le hl (fun π hπ => by
        obtain ⟨e', he', hp'⟩ := reads_have_entries hA hek π (hsub π hπ)
        exact ⟨e', List.mem_of_mem_take he', hp'⟩))
    obtain ⟨t,first,hs0⟩ := spec_imp_exists (placeSet_new_spec ctx.program.exprs.nodes.val heap)
    let s0 : eval.machine.PlaceSet := ⟨alloc.vec.Vec.new eval.outcome.Place,t⟩
    refine spec_bind (writer.start live first) ?_
    rintro ⟨start,st⟩ initial
    cases start
    case Err reason =>
      simp [PlaceWriter.ResultOf, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact initial
    rename_i initialSet
    obtain ⟨active,eq⟩ := initial
    subst initialSet
    simp only [uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    have hadd := reads_loop_spec writer st active hn hw s0 rs (ps0 := []) (qs := e.reads) hs0 List.nodup_nil hrse
      (B := es.length) (by omega) (by omega)
      (fun l hl hsub => hreadsE l hl (fun π hπ => by
        rcases hsub π hπ with h | h
        · simp at h
        · exact h))
    refine spec_bind hadd ?_
    rintro ⟨result,next⟩ post
    cases result
    case Err reason =>
      simp [PlaceWriter.ResultOf, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact post
    rename_i pl
    obtain ⟨alive,ps1,hps1,hnd1,hmem1⟩ := post
    simp only [uncurry, bind_ok]
    have hps1l : ps1.length ≤ es.length := hreadsE ps1 hnd1 (fun π hπ => by
      rcases (hmem1 π).mp hπ with h | h
      · simp at h
      · exact h)
    obtain ⟨n, hn1, -, -⟩ := exprRep_partsOutside hp.2
    simp only [vec_index_usize_ok _ _ _ hn1, bind_ok]
    have hfr := framedParts_rep hp.2 hn1
    have h2 : π0.expr.framedParts.length ≤ stepRoom := by
      unfold Expr.framedParts
      split <;> simp_all; omega
    have hpl : (partsOutside n).length < Usize.max := by
      have h1 := hfr.length_eq
      omega
    obtain ⟨parts, view, hparts'⟩ := outside_view n hpl
    rw [view,bind_ok]
    have hxs : List.Forall₂ (fun (j : Usize) x => ExprRep ctx.program.exprs.nodes.val j.val x)
        parts.val π0.expr.framedParts := by
      unfold ids at hparts'
      rw [← hparts'] at hfr
      exact List.forall₂_map_left_iff.mp hfr
    have hboth : ∀ l : List Place, l.Nodup →
        (∀ π ∈ l, π ∈ ps1 ∨ ∃ x ∈ π0.expr.framedParts, π = ⟨π0.frame, x⟩) →
        l.length ≤ es.length + π0.expr.framedParts.length := by
      intro l hl hsub
      have := nodup_length_le_add (a := ps1)
        (b := π0.expr.framedParts.map fun x => (⟨π0.frame, x⟩ : Place)) hl (fun π hπ => by
          rcases hsub π hπ with h | ⟨x, hx, rfl⟩
          · exact Or.inl h
          · exact Or.inr (List.mem_map.mpr ⟨x, hx, rfl⟩))
      rw [List.length_map] at this
      omega
    refine spec_mono (parts_loop_spec writer next alive hn hw p.frame hp.1 pl n parts hparts' hps1 hnd1 hxs
      (B := es.length + π0.expr.framedParts.length) (by omega) le_rfl hboth) ?_
    rintro ⟨res,last⟩ status
    cases res
    case Err => exact status
    obtain ⟨current,ps,hps,hnd,hmem⟩ := status
    have := hboth ps hnd (fun π hπ => (hmem π).mp hπ)
    refine ⟨current,ps,hps,hnd,this,by omega, fun π => ?_⟩
    rw [hmem π, hmem1 π, RulePlaces, ← hrd π]
    simp

/-- The places of the body of a list operator in the frame of each element of its list, by the
outcomes of an answer (`MayRead.element`). -/
def ElemStep (es : List Entry) (π0 π : Place) : Prop :=
  ∃ l b v ts, π0.expr.bodyOp? = some (l, b) ∧ Memo.ofEntries es ⟨π0.frame, l⟩ = some (.val v) ∧
    v.asList? = some ts ∧ ElemPlaces π0.frame π0.expr b ts ts.length π

/-- The places of the body of a list operator in the frames of the elements of a list: as many as
the elements, each once. -/
theorem elem_list (Φ : Frame) (e b : Expr) (ts : List Thunk) :
    ∃ el : List Place, el.length = ts.length ∧ el.Nodup ∧
      ∀ x ∈ el, ElemPlaces Φ e b ts ts.length x := by
  let f : Fin ts.length → Place := fun k => ⟨Φ.extend e ts[k] (k.val + 1), b⟩
  have hinj : Function.Injective f := by
    intro k1 k2 h
    simp only [f, Place.mk.injEq, Frame.extend, Frame.mk.injEq, List.cons.injEq,
      Prod.mk.injEq] at h
    exact Fin.ext (by omega)
  refine ⟨List.ofFn f, by simp, List.nodup_ofFn.mpr hinj, fun x hx => ?_⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
  exact ⟨k.val, ts[k], k.isLt, by simp, rfl⟩

/-- A place is in the frame of an element of the list of the list operator of a place. -/
def ElemOf (π0 x : Place) : Prop := ∃ t k, x.frame = π0.frame.extend π0.expr t k

/-- The frames of the elements of the lists of two places are distinct when the places are. -/
theorem elemOf_inj {π0 π1 x : Place} (h0 : ElemOf π0 x) (h1 : ElemOf π1 x) : π0 = π1 := by
  obtain ⟨t0, k0, h0⟩ := h0
  obtain ⟨t1, k1, h1⟩ := h1
  have h := h0.symm.trans h1
  rcases π0 with ⟨⟨i0, b0, o0⟩, e0⟩
  rcases π1 with ⟨⟨i1, b1, o1⟩, e1⟩
  simp only [Frame.extend, Frame.mk.injEq, List.cons.injEq, Prod.mk.injEq] at h
  obtain ⟨hi, ⟨⟨-, he⟩, hb⟩, ho⟩ := h
  subst hi hb ho he
  rfl
/-- `add_element_places`: the run from the list of a list operator, and the body of the operator in
the frame of each element of the list. It stops only for the work. -/
theorem add_element_places_spec (named : NamedModel) {ctx : eval.context.Ctx}
    {c : Ctx} {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {places : eval.machine.PlaceSet} {p : eval.outcome.Place}
    {ps0 : List Place}
    (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (trail : eval.machine.Trail) (hkey : trail.key.val = c.prog.maxKey)
    (hkeep : trail.keep = true)
    (hbud : heap.cells.val.length + c.requestPaths + rates.entry * (E.length - es0.length) +
      rates.push * E.length + (rates.supplied - supSum c es0) + 3 * E.length ≤
        W + named.size trail.named)
    (henv : AnswerEnv ctx heap c memo es0) (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hcl : ClaimedPlaced c es0) (hπ0 : PlacedIn c es0 π0) (he0 : HasEntry es0 π0)
    (hk : KeptRep ctx.program.exprs.nodes.val heap trail.reads es0)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap places ps0)
    (hnd : ps0.Nodup) (hps0E : ∀ π ∈ ps0, ∃ e ∈ E, e.place = π)
    (hninv : named.Inv ctx c heap (Memo.ofEntries es0) trail.named)
    {M : Type} {ops : eval.machine.TotalHost M} (model : TotalModel ops E W)
    (state : M) (live : model.live state) :
    eval.machine.add_element_places ops ctx heap memo trail places p state ⦃ r =>
      match r.1 with
      | .Err s => model.blocked s
      | .Ok next => model.live next ∧ ∃ es, (∃ new, es = es0 ++ new) ∧ HeapExtends heap r.2.1 ∧
        (∃ el : List Place, el.Nodup ∧ (∀ x ∈ el, ∃ e ∈ E, e.place = x) ∧
          (∀ x ∈ el, ElemOf π0 x) ∧
          r.2.1.cells.val.length + named.size trail.named ≤ heap.cells.val.length +
            named.size r.2.2.2.1.named + rates.entry * (es.length - es0.length) +
            (supSum c es - supSum c es0) + 3 * el.length) ∧
        AnswerEnv ctx r.2.1 c r.2.2.1 es ∧
        KeptRep ctx.program.exprs.nodes.val r.2.1 r.2.2.2.1.reads es ∧
        TrailKept named trail r.2.2.2.1 ∧
        named.Inv ctx c r.2.1 (Memo.ofEntries es) r.2.2.2.1.named ∧
        (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧ ClaimedPlaced c es ∧
        (∀ l b, π0.expr.bodyOp? = some (l, b) → HasEntry es ⟨π0.frame, l⟩) ∧
        ∃ ps, PlaceSetRep ctx.program.exprs.nodes.val r.2.1 r.2.2.2.2 ps ∧ ps.Nodup ∧
          ps.length ≤ max ps0.length (heapRoom + stepRoom) ∧
          ∀ π, π ∈ ps ↔ π ∈ ps0 ∨ ElemStep es π0 π ⦄ := by
  rcases π0 with ⟨Φ, e0⟩
  have hn : WfExprs ctx.program.exprs.nodes.val := henv.2.1.1.1
  have hA0 : IsAnswer c es0 := henv.2.2.2.2.2.2.1
  have hle0 := ofEntries_le_ref hdet hA0 hE hsub
  have hword : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hpl0 : places.places.val.length = ps0.length := List.Forall₂.length_eq hps.1
  have hps0l : ps0.length ≤ E.length := nodup_places_length_le hnd hps0E
  have hWlen := hW.len
  unfold eval.machine.add_element_places
  obtain ⟨n, hn1, -, -⟩ := exprRep_partsOutside hp.2
  obtain ⟨o, ho, hmatch⟩ := ExprRep.body_op_rep hp.2 hn1
  simp only [scan_vec_index_ok _ _ _ hn1, ho, bind_ok]
  cases o with
  | none =>
    have hb : e0.bodyOp? = none := by
      cases h : e0.bodyOp? with
      | none => rfl
      | some _ => rw [h] at hmatch; simp at hmatch
    simp only [spec_ok]
    refine ⟨live,es0, ⟨[], by simp⟩, HeapSpec.heapExtends_refl _,
      ⟨[], List.nodup_nil, by simp, by simp, by simp⟩, henv, hk,
      ⟨rfl, rfl, named.ext_refl _⟩, hninv, hsub, hcl,
      fun l b h => by simp [hb] at h, ps0, hps, hnd, le_max_left _ _, fun π => ?_⟩
    simp [ElemStep, hb]
  | some ab =>
    obtain ⟨a, b⟩ := ab
    obtain ⟨l, B, hb, ha, hbB⟩ : ∃ l B, e0.bodyOp? = some (l, B) ∧
        ExprRep ctx.program.exprs.nodes.val a.val l ∧
        ExprRep ctx.program.exprs.nodes.val b.val B := by
      cases h : e0.bodyOp? with
      | none => rw [h] at hmatch; simp at hmatch
      | some lB =>
        obtain ⟨l, B⟩ := lB
        rw [h] at hmatch
        exact ⟨l, B, rfl, hmatch.2.1, hmatch.2.2⟩
    simp only
    -- the operand, a part of the expression in its frame
    have hpl : PlaceRep ctx.program.exprs.nodes.val heap { p with expr := a } ⟨Φ, l⟩ :=
      ⟨hp.1, ha⟩
    have hlP : PlacedIn c es0 ⟨Φ, l⟩ := .read hπ0 he0 (.part (by simp [Expr.framedParts, hb]))
    have hlE : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = ⟨Φ, l⟩ := by
      obtain ⟨e, he, hep⟩ := hEP _ (hlP.mono (fun π o h => hle0 π o h))
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
      exact ⟨i, e, hi, hep⟩
    obtain ⟨⟨res, heap1, memo1, trail1⟩, call, post⟩ := spec_imp_exists
      (model.visit live named hdet hE hEall hDB hNum hHas valid hW trail hkey (by omega) henv
        hsub hpl hlE (fun _ => hk) hninv)
    simp only [call, bind_ok, uncurry]
    cases res with
    | Err reason =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] using post
    | Ok u =>
    obtain ⟨current,es1, hext1, hlen1, henv1, hdone, hkept1, htk, hinv1⟩ := post
    simp only at hext1 hlen1 henv1 hkept1 htk hinv1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hk1 : KeptRep ctx.program.exprs.nodes.val heap1 trail1.reads es1 := hkept1.1 hkeep
    have hw1 : WfHeap ctx.program.exprs.nodes.val heap1 := henv1.2.1.2.2.1
    have hm1 : MemoRep c ctx.program.exprs.nodes.val heap1 memo1 es1 := henv1.2.2.2.2.2.1
    have hA1 : IsAnswer c es1 := henv1.2.2.2.2.2.2.1
    have hcs1 : CellsSmall heap1 := henv1.2.2.2.2.2.2.2.1
    obtain ⟨new1, hnew1⟩ := hdone.2.1
    have hπ01 : PlacedIn c es1 ⟨Φ, e0⟩ := by rw [hnew1]; exact hπ0.append
    have he01 : HasEntry es1 ⟨Φ, e0⟩ := by
      obtain ⟨e, he, hep⟩ := he0
      exact ⟨e, by rw [hnew1]; exact List.mem_append_left _ he, hep⟩
    have hcl1 : ClaimedPlaced c es1 := claimedPlaced_extend hlP hcl hdone
    have hsub1 := hdone.2.2.1
    have hle1 := ofEntries_le_ref hdet hA1 hE hsub1
    have hes1E : es1.length ≤ E.length := entries_le hE hA1 hsub1
    have hSes1 : supSum c es1 ≤ rates.supplied := supSum_le_of_ref hA1 hsub1 valid.values
    have hS01 : supSum c es0 ≤ supSum c es1 := supSum_ext hdone.2.1
    have hK : rates.entry * (es1.length - es0.length) ≤
        rates.entry * (E.length - es0.length) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsz1 := named.size_le hinv1
    have hhasl : HasEntry es1 ⟨Φ, l⟩ := hdone.2.2.2.1
    have hopl : ∀ l' b', (⟨Φ, e0⟩ : Place).expr.bodyOp? = some (l', b') →
        HasEntry es1 ⟨(⟨Φ, e0⟩ : Place).frame, l'⟩ := by
      intro l' b' h
      simp only at h ⊢
      rw [hb] at h
      cases h
      exact hhasl
    have hpl1 := Lemma.Link.HeapSpec.heapExtends_place hext1 hpl
    have hps1 := placeSetRep_mono hext1 hps
    obtain ⟨ov, hoveq, hov⟩ := spec_imp_exists (value_of_place_spec hn hw1 hm1 hA1.1 hpl1)
    rw [hoveq]
    simp only [bind_ok]
    cases ov with
    | none =>
      simp only [spec_ok]
      refine ⟨current,es1, ⟨new1, hnew1⟩, hext1, ⟨[], List.nodup_nil, by simp, by simp, by simpa using hlen1⟩,
        henv1, hk1, htk, hinv1, hsub1, hcl1, hopl, ps0, hps1, hnd, le_max_left _ _, fun π => ?_⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨l', b', v, ts, h1, h2, -⟩)
        · exact h
        · simp only at h1 h2
          rw [hb] at h1
          cases h1
          exact absurd h2 (hov.2 rfl v)
    | some x =>
      obtain ⟨w, hw1v, hxw⟩ := hov.1 x rfl
      obtain ⟨on, honeq, hon⟩ := spec_imp_exists (list_len_spec heap1 x w hxw)
      simp only [honeq, bind_ok]
      cases on with
      | none =>
        have hts : w.asList? = none := by
          cases h : w.asList? with
          | none => rfl
          | some _ => rw [h] at hon; simp at hon
        simp only [spec_ok]
        refine ⟨current,es1, ⟨new1, hnew1⟩, hext1,
          ⟨[], List.nodup_nil, by simp, by simp, by simpa using hlen1⟩,
          henv1, hk1, htk, hinv1, hsub1, hcl1, hopl, ps0, hps1, hnd, le_max_left _ _, fun π => ?_⟩
        constructor
        · exact Or.inl
        · rintro (h | ⟨l', b', v, ts, h1, h2, h3, -⟩)
          · exact h
          · simp only at h1 h2
            rw [hb] at h1
            cases h1
            rw [hw1v] at h2
            cases h2
            rw [hts] at h3
            cases h3
      | some n1 =>
        obtain ⟨ts, hts, hnl⟩ : ∃ ts, w.asList? = some ts ∧ n1.val = ts.length := by
          cases h : w.asList? with
          | none => rw [h] at hon; simp at hon
          | some ts => rw [h] at hon; exact ⟨ts, rfl, hon⟩
        obtain ⟨r1, hr1, hpost1⟩ := room_len_spec heap1.cells
        simp only [hr1, bind_ok]
        cases r1 with
        | Err s1 =>
          have hst : Stopped W s1 := ⟨hpost1.1, by have := hpost1.2; omega⟩
          simpa [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] using model.limit hst
        | Ok u1 =>
        have hroom1 : heap1.cells.val.length ≤ heapRoom := hpost1
        simp only [bind_ok]
        obtain ⟨r2, hr2, hpost2⟩ := room_len_spec places.places
        simp only [hr2, bind_ok]
        cases r2 with
        | Err s2 =>
          have hst : Stopped W s2 := ⟨hpost2.1, by have := hpost2.2; omega⟩
          simpa [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] using model.limit hst
        | Ok u2 =>
        have hroom2 : places.places.val.length ≤ heapRoom := hpost2
        have hElemE : ∀ π, ElemPlaces Φ e0 B ts ts.length π → ∃ e ∈ E, e.place = π := by
          rintro π ⟨k, t, -, ht, rfl⟩
          have hP : PlacedIn c es1 ⟨Φ.extend e0 t (k + 1), B⟩ :=
            .read hπ01 he01 (.element hb hw1v hts ht)
          exact hEP _ (hP.mono (fun π o h => hle1 π o h))
        obtain ⟨el, hell, helnd, helm⟩ := elem_list Φ e0 B ts
        have htsE : ts.length ≤ E.length := by
          rw [← hell]
          exact nodup_places_length_le helnd (fun x hx => hElemE x (helm x hx))
        have htsmall : ts.length ≤ stepRoom := asList_len_of_small hcs1 hxw hts
        obtain ⟨writer,conn,rows⟩ := model.bodies current (heap1.cells.val.length + 3 * ts.length)
          (places := ps0.length + ts.length) (by omega) (by omega) (by omega)
        have hloop := element_loop_spec hn heap1 p.frame p.expr b x n1 (Φ := Φ) (e := e0) (B := B)
          (w := w) (ts := ts) places hw1 (Lemma.Link.HeapSpec.heapExtends_place hext1 hp).1 hp.2 hbB hxw
          hts hnl (by omega) hps1 hnd (by omega) writer u conn.start
        obtain ⟨⟨result, heap2, places1, next⟩, call3, post⟩ := spec_imp_exists hloop
        rw [rows,conn.table,conn.slot] at call3
        simp only [eval.machine.add_bodies, call3, bind_ok, uncurry]
        cases result
        case Err reason =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          exact conn.stop post
        obtain ⟨alive, hgrew, ps, hps', hnd', hpsl, hmem⟩ := post
        simp only [bind_ok, spec_ok]
        obtain ⟨hext2, hw2, hlen2, hcs2⟩ := hgrew
        simp only at hext2 hw2 hlen2 hcs2 hps' hpsl
        refine ⟨conn.next alive,es1, ⟨new1, hnew1⟩, HeapSpec.heapExtends_trans hext1 hext2,
          ⟨el, helnd, fun x hx => hElemE x (helm x hx), fun x hx => ?_, by omega⟩,
          stepEnv_extend henv1 hext2 hw2 (memoRep_mono' hext2 hm1) hA1 (hcs2 hcs1)
            henv1.doubled,
          keptRep_mono hext2 hk1, htk, named.inv_mono hinv1 hext2 hw2 (fun _ _ h => h),
          hsub1, hcl1, hopl, ps, hps', hnd', by omega, fun π => ?_⟩
        · obtain ⟨k, t, -, -, rfl⟩ := helm x hx
          exact ⟨t, k + 1, rfl⟩
        rw [hmem π]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨l, B, w, ts, hb, hw1v, hts, h⟩
        · rintro (h | ⟨l', b', v, ts', h1, h2, h3, h4⟩)
          · exact Or.inl h
          · simp only at h1 h2 h4
            rw [hb] at h1
            cases h1
            rw [hw1v] at h2
            cases h2
            rw [hts] at h3
            cases h3
            exact Or.inr h4

/-- The places of the sizes of the units of the instances inside a value are the places of the
sizes of the instances that a scan of the value finds. -/
theorem sizedBy_iff {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {x : Usize}
    {w : Value} (hx : ValueRep ctx.program.exprs.nodes.val heap x.val w)
    {heap1 : eval.heap.Heap} (hext : HeapExtends heap heap1)
    {instances : alloc.vec.Vec Usize}
    (himemI : ∀ j, j ∈ instances.val ↔
      ∃ y, ReadyReach heap x y ∧ j ∈ heldInstsOf heap y) (π : Place) :
    SizedBy c w π ↔ ∃ y ∈ instances.val,
      InstSizes ctx.program.exprs.nodes.val heap1 c.prog y π := by
  constructor
  · rintro ⟨J, D, t, r, hin, hD, ht, hr, rfl⟩
    obtain ⟨y, j, hry, hj, hJ⟩ := inside_inst_found hx hin
    refine ⟨j, (himemI j).mpr ⟨y, hry, hj⟩, J, D, HeapSpec.heapExtends_instance hext hJ, hD, ?_⟩
    unfold sizePlacesS rowPlacesS
    exact List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨r, hr, rfl⟩⟩
  · rintro ⟨y, hy, J, D, hJ, hD, hm⟩
    obtain ⟨y', hr, hj⟩ := (himemI y).mp hy
    obtain ⟨J', hJ', -⟩ := insts_rep (reach_inside hx hr).choose_spec.1 hj
    have hJJ : J' = J := instanceFun (HeapSpec.heapExtends_instance hext hJ') J hJ
    subst hJJ
    have hins : Inside w (.inst J') := reach_inst_inside hx hr hj hJ'
    unfold sizePlacesS rowPlacesS at hm
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hm
    exact ⟨J', D, t, r, hins, hD, ht, hr', rfl⟩

/-- The only value forms that can contribute a pending element or an instance. -/
def mayHoldPlaces : Value → Bool
  | .list _ | .inst _ | .keyed _ => true
  | _ => false

theorem inside_mayHoldPlaces {v w : Value} (h : Inside v w) :
    mayHoldPlaces w = true → mayHoldPlaces v = true := by
  induction h with
  | refl => exact id
  | ready _ _ _ ih => exact fun _ => ih rfl
  | row _ _ ih => exact fun _ => ih rfl

theorem value_places_possible {v : Value} {c : Ctx} {π : Place}
    (h : FoundBy c v π ∨ SizedBy c v π) : mayHoldPlaces v = true := by
  rcases h with (⟨ts, t, e, Φ, rfl, -⟩ | ⟨j, D, m, hi, -⟩) | ⟨j, D, t, r, hi, -⟩
  · rfl
  · exact inside_mayHoldPlaces hi rfl
  · exact inside_mayHoldPlaces hi rfl

theorem has_value_places_eq {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {x : Usize} {v : Value} (h : ValueRep nodes heap x.val v) :
    eval.machine.has_value_places heap x = ok (mayHoldPlaces v) := by
  unfold eval.machine.has_value_places
  cases h with
  | bool hc | num hc | amt hc | text hc | range hc | list hc | inst hc | keyed hc =>
    rw [scan_vec_index_ok _ _ _ hc, bind_ok]
    rfl


def ValuePlacesPost (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (E es : List Entry) (π0 : Place) (ps0 : List Place) (W : Nat)
    (result : core.result.Result eval.machine.PlaceSet eval.storage.Stop) (heap1 : eval.heap.Heap) : Prop :=
      HeapExtends heap heap1 ∧ WfHeap ctx.program.exprs.nodes.val heap1 ∧ CellsSmall heap1 ∧
      match result with
      | .Err s => Stopped W s
      | .Ok out => heap1.cells.val.length ≤ heap.cells.val.length + 2 * E.length ∧
        ∃ ps, PlaceSetRep ctx.program.exprs.nodes.val heap1 out ps ∧ ps.Nodup ∧
          ps.length ≤ max ps0.length (3 * (Usize.max / 4)) ∧
          ∀ π, π ∈ ps ↔ π ∈ ps0 ∨
            ∃ w, Memo.ofEntries es π0 = some (.val w) ∧ (FoundBy c w π ∨ SizedBy c w π)

/-- The scan, merge and size expansion share one allocation history.
Only a failure of a writer may interrupt their normal work contract. -/
theorem add_value_places_spec {M : Type} {limit : Nat} (writer : SweepReader M limit) (state : M)
    (live : writer.live state) {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {E es : List Entry} {memo : eval.outcome.Memo} {places : eval.machine.PlaceSet}
    {p : eval.outcome.Place} {π0 : Place} {ps0 : List Place} {W : Nat}
    (hwf : WfCtx ctx heap) (hrep : CtxRep ctx heap c) (hcs : CellsSmall heap)
    (hmemD : ∀ D ∈ c.prog.definitions, D.members.length + 2 ≤ Usize.max / 2)
    (hszD : ∀ (J : Instance) (D : Definition), D ∈ c.prog.definitions →
      (sizePlacesS J D).length + 2 ≤ Usize.max / 2)
    (hmax : 2 ^ 32 - 1 ≤ Usize.max)
    (hm : MemoRep c ctx.program.exprs.nodes.val heap memo es)
    (hdup : (es.map (·.place)).Nodup)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0)
    (hps : PlaceSetRep ctx.program.exprs.nodes.val heap places ps0)
    (hnd : ps0.Nodup) (hps0E : ∀ π ∈ ps0, ∃ e ∈ E, e.place = π)
    (hid : ∀ w, Memo.ofEntries es π0 = some (.val w) → InstDefinedIn c w)
    (hin : ∀ w π, Memo.ofEntries es π0 = some (.val w) → (FoundBy c w π ∨ SizedBy c w π) →
      ∃ e ∈ E, e.place = π)
    (budget : W ≤ limit)
    (members : ∀ D ∈ c.prog.definitions, D.members.length ≤ limit)
    (sizes : ∀ J D, D ∈ c.prog.definitions → (sizePlacesS J D).length ≤ limit)
    (hroom : heap.cells.val.length + 2 * E.length ≤ W) :
    eval.machine.add_value_places writer.frames writer.table writer.slot writer.search
      ctx heap memo places p state ⦃ r =>
        (writer.live r.2.2 ∧ ValuePlacesPost ctx heap c E es π0 ps0 W r.1 r.2.1) ∨
          ∃ reason, r.1 = .Err reason ∧ writer.failed reason ⦄ := by
  have hn : WfExprs ctx.program.exprs.nodes.val := hwf.1.1
  have hw : WfHeap ctx.program.exprs.nodes.val heap := hwf.2.2.1
  have hTs : TablesRep ctx.program ctx.annotations ctx.tables := hwf.2.2.2.2
  have hps0l : ps0.length ≤ E.length := nodup_places_length_le hnd hps0E
  have hpl0 : places.places.val.length = ps0.length := List.Forall₂.length_eq hps.1
  unfold eval.machine.add_value_places
  step with value_of_place_spec hn hw hm hdup hp as ⟨ov, hov⟩
  cases ov with
  | none =>
    simp only [spec_ok]
    refine .inl ⟨live, HeapSpec.heapExtends_refl _, hw, hcs, Nat.le_add_right _ _, ps0, hps, hnd,
      le_max_left _ _, fun π => ?_⟩
    constructor
    · exact Or.inl
    · rintro (h | ⟨w, hw', -⟩)
      · exact h
      · exact absurd hw' (hov.2 rfl w)
  | some x =>
    obtain ⟨w, hw1, hxw⟩ := hov.1 x rfl
    simp only
    rw [has_value_places_eq hxw, bind_ok]
    cases hmay : mayHoldPlaces w
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      refine .inl ⟨live, HeapSpec.heapExtends_refl _, hw, hcs, Nat.le_add_right _ _, ps0, hps, hnd,
        le_max_left _ _, fun π => ?_⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨v, hv, h⟩)
        · exact h
        · rw [hw1] at hv
          cases hv
          exact absurd (value_places_possible h) (by simp [hmay])
    simp only [↓reduceIte]
    have hfound : ∀ π, FoundBy c w π → ∃ e ∈ E, e.place = π :=
      fun π h => hin w π hw1 (Or.inl h)
    refine spec_bind (swept_by_value_using writer state live hwf hrep hcs hmemD
      (by omega) members (fun l nd _ sub =>
        (nodup_places_length_le nd (fun π h => hfound π (sub π h))).trans (by omega))
      hxw (hid w hw1)) ?_
    rintro ⟨res1,heap1,mid⟩ (⟨active,post1⟩ | ⟨reason,eq,denial⟩)
    case inr =>
      dsimp only at eq
      subst res1
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact .inr denial
    simp only [uncurry]
    obtain ⟨hext1, hw1', hcs1, psk, hndk, hfk, hlen1, hbig, hres⟩ := post1
    simp only at hext1 hw1' hcs1 hlen1 hres
    have hpskE : psk.length ≤ E.length :=
      nodup_places_length_le hndk (fun π hπ => hfound π (hfk π hπ))
    cases res1 with
    | Err s =>
      have hpost : HeapExtends heap heap1 ∧ WfHeap ctx.program.exprs.nodes.val heap1 ∧
          CellsSmall heap1 ∧ Stopped W s :=
        ⟨hext1, hw1', hcs1, hres.1, by have := hres.2; omega⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact .inl ⟨active,hpost⟩
    | Ok pair =>
    obtain ⟨swept, instances⟩ := pair
    obtain ⟨hqs, hcomplete, hroom0, himemI⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨r2, hr2, hpost2⟩ := room_len_spec places.places
    simp only [hr2, bind_ok]
    cases r2 with
    | Err s2 =>
      have hpost : HeapExtends heap heap1 ∧ WfHeap ctx.program.exprs.nodes.val heap1 ∧
          CellsSmall heap1 ∧ Stopped W s2 :=
        ⟨hext1, hw1', hcs1, hpost2.1, by have := hpost2.2; omega⟩
      simp [
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact .inl ⟨active,hpost⟩
    | Ok u2 =>
    have hroom2 : places.places.val.length ≤ heapRoom := hpost2
    simp only [bind_ok]
    have hps1 := placeSetRep_mono hext1 hps
    refine spec_bind (reads_loop_spec writer.toPlaceWriter mid active hn hw1' places swept hps1 hnd hqs
      (B := sweepPlaces limit) (by unfold sweepPlaces mergedPlaceRoom; omega) le_rfl
      (fun l hl hsub => (nodup_length_le_add hl hsub).trans (by unfold sweepPlaces mergedPlaceRoom; omega))) ?_
    rintro ⟨merged,afterMerge⟩ merge
    cases merged with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact .inr merge
    | Ok places1 =>
    obtain ⟨mergedLive,ps1,hps1',hnd1,hmem1⟩ := merge
    simp only [uncurry,bind_ok]
    have hps1l : ps1.length ≤ ps0.length + psk.length :=
      nodup_length_le_add hnd1 (fun π hπ => (hmem1 π).mp hπ)
    have hinst : ∀ y ∈ instances.val, ∃ (J : Instance) (D : Definition),
        InstanceRep ctx.program.exprs.nodes.val heap1 y.val J ∧
        c.prog.definitions[J.definition]? = some D := by
      intro y hy
      obtain ⟨y', hr, hj⟩ := (himemI y).mp hy
      obtain ⟨w', hv, -⟩ := reach_inside hxw hr
      obtain ⟨J, hJ, -⟩ := insts_rep hv hj
      obtain ⟨D, hD⟩ := hid w hw1 J (reach_inst_inside hxw hr hj hJ)
      exact ⟨J, D, HeapSpec.heapExtends_instance hext1 hJ, hD⟩
    have hsz := sizedBy_iff (c := c) hxw hext1 himemI
    have hallE : ∀ π, (π ∈ ps1 ∨ ∃ y ∈ instances.val,
        InstSizes ctx.program.exprs.nodes.val heap1 c.prog y π) →
        ∃ e ∈ E, e.place = π := by
      rintro π (h | h)
      · rcases (hmem1 π).mp h with h | h
        · exact hps0E π h
        · exact hfound π (hfk π h)
      · exact hin w π hw1 (Or.inr ((hsz π).mpr h))
    refine spec_bind (sizes_loop_spec hrep.1 hrep.2.2.2 hn hTs hszD heap1 instances places1 hw1' hcs1 hinst
      hps1' hnd1 (by omega) sizes
      (fun l nd sub => (nodup_places_length_le nd (fun π h => hallE π (sub π h))).trans (by omega))
      writer.toSweepWriter afterMerge mergedLive) ?_
    rintro ⟨res4, heap2, places2, last⟩
      (⟨alive,hext2, hw2, hcs2, psk2, hps2, hnd2, hsub2, hps1sub, hlen2, hbig2, hres2⟩ |
        ⟨reason,eq,denial⟩)
    case inr =>
      dsimp only at eq
      subst res4
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact .inr denial
    simp only at hext2 hw2 hcs2 hps2 hlen2 hres2
    have hpsk2E : psk2.length ≤ E.length :=
      nodup_places_length_le hnd2 (fun π hπ => hallE π (hsub2 π hπ))
    cases res4 with
    | Err s =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact .inl ⟨alive,HeapSpec.heapExtends_trans hext1 hext2, hw2, hcs2, hres2.1,
        by have := hres2.2; omega⟩
    | Ok u4 =>
      simp only [uncurry,bind_ok,spec_ok]
      refine .inl ⟨alive,HeapSpec.heapExtends_trans hext1 hext2, hw2, hcs2, ?_, psk2, hps2, hnd2, ?_,
        fun π => ?_⟩
      · omega
      · have div : 2 * heapRoom + Usize.max / 2 ≤ 3 * (Usize.max / 4) := by
          rcases System.Platform.numBits_eq with bits | bits <;>
            simp [Usize.max, UScalarTy.numBits, Usize.numBits, bits]
        exact hbig2.trans (max_le (by omega) (by omega))
      · constructor
        · intro h
          rcases hsub2 π h with h | h
          · rcases (hmem1 π).mp h with h | h
            · exact Or.inl h
            · exact Or.inr ⟨w, hw1, Or.inl (hfk π h)⟩
          · exact Or.inr ⟨w, hw1, Or.inr ((hsz π).mpr h)⟩
        · rintro (h | ⟨w', hw', h⟩)
          · exact hps1sub π ((hmem1 π).mpr (Or.inl h))
          · rw [hw1] at hw'
            cases hw'
            rcases h with h | h
            · exact hps1sub π ((hmem1 π).mpr (Or.inr (hcomplete π h)))
            · exact hres2 π ((hsz π).mp h)

/-- What the rule of a place that has an entry may read, by the outcomes of a longer answer: the
places that its entry reads and the parts of its expression in its frame (`RulePlaces`), and the
body of a list operator in the frame of each element of its list (`ElemStep`). -/
theorem mayRead_iff {c : Ctx} {es1 es2 : List Entry} {π0 π : Place} (hA2 : IsAnswer c es2)
    (hext : ∃ new, es2 = es1 ++ new) (he1 : HasEntry es1 π0) :
    MayRead c (Memo.ofEntries es2) π0 π ↔ RulePlaces es1 π0 π ∨ ElemStep es2 π0 π := by
  obtain ⟨new, rfl⟩ := hext
  obtain ⟨e, he, hep⟩ := he1
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_append_left new he)
  have hs := step_full hA2 hi
  rw [hep] at hs
  rcases π0 with ⟨Φ, e0⟩
  constructor
  · intro h
    cases h with
    | part hp => exact Or.inl (Or.inr ⟨_, hp, rfl⟩)
    | @element _ _ l b v ts t j hb hl hv ht =>
      exact Or.inr ⟨l, b, v, ts, hb, hl, hv, j, t, (List.getElem?_eq_some_iff.mp ht).1, ht, rfl⟩
    | read hs' hr =>
      have hag : (Memo.ofEntries (es1 ++ new)).Agree (Memo.ofEntries (es1 ++ new)) := by
        intro ρ o1 o2 h1 h2
        rw [h1] at h2
        exact Option.some.inj h2
      have hrs := (Step.det hag hs' hs).1
      exact Or.inl (Or.inl ⟨e, he, hep, hrs ▸ hr⟩)
  · rintro ((⟨e', he', hep', hr⟩ | ⟨x, hx, rfl⟩) | ⟨l, b, v, ts, hb, hl, hv, j, t, -, ht, rfl⟩)
    · obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp (List.mem_append_left new he')
      have hs' := step_full hA2 hi'
      rw [hep'] at hs'
      exact .read hs' hr
    · exact .part hx
    · exact .element hb hl hv ht
/-- `placed_from`: the run from a place of the request and the queue covering its
`PlacedStep` edges directly or through an earlier producer. It stops only for the work. -/
theorem placed_from_spec (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {p : eval.outcome.Place} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hEP : ∀ π, PlacedIn c E π → HasEntry E π)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (trail : eval.machine.Trail) (hkey : trail.key.val = c.prog.maxKey)
    (hkeep : trail.keep = true)
    (hbud : heap.cells.val.length + c.requestPaths + rates.entry * (E.length - es0.length) +
      rates.push * E.length + (rates.supplied - supSum c es0) + 5 * E.length ≤
        W + named.size trail.named)
    (hTF : ∀ es : List Entry, IsAnswer c es → ClaimedPlaced c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w)
    (henv : AnswerEnv ctx heap c memo es0) (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hcl : ClaimedPlaced c es0) (hπ0 : PlacedIn c es0 π0)
    (hk : KeptRep ctx.program.exprs.nodes.val heap trail.reads es0)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap p π0)
    (hninv : named.Inv ctx c heap (Memo.ofEntries es0) trail.named)
    {M : Type} {ops : eval.machine.TotalHost M} (model : TotalModel ops E W)
    (state : M) (live : model.live state) :
    eval.machine.placed_from ops ctx heap memo trail p state ⦃ r =>
      match r.1 with
      | .Err s => model.blocked s
      | .Ok pair => model.live pair.2 ∧ ∃ es, (∃ new, es = es0 ++ new) ∧ HeapExtends heap r.2.1 ∧
        (∃ el : List Place, el.Nodup ∧ (∀ x ∈ el, ∃ e ∈ E, e.place = x) ∧
          (∀ x ∈ el, ElemOf π0 x) ∧
          r.2.1.cells.val.length + named.size trail.named ≤ heap.cells.val.length +
            named.size r.2.2.2.named + rates.entry * (es.length - es0.length) +
            (supSum c es - supSum c es0) + 3 * el.length + 2 * E.length) ∧
        AnswerEnv ctx r.2.1 c r.2.2.1 es ∧
        KeptRep ctx.program.exprs.nodes.val r.2.1 r.2.2.2.reads es ∧
        TrailKept named trail r.2.2.2 ∧
        named.Inv ctx c r.2.1 (Memo.ofEntries es) r.2.2.2.named ∧
        (∀ e ∈ es, ∃ e' ∈ E, e'.place = e.place) ∧
        ClaimedPlaced c es ∧ HasEntry es π0 ∧
        (∀ l b, π0.expr.bodyOp? = some (l, b) → HasEntry es ⟨π0.frame, l⟩) ∧
        ∃ ps, List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val r.2.1) pair.1.val ps ∧
          ps.Nodup ∧ (∀ π ∈ ps, ∃ e ∈ E, e.place = π) ∧ ps.length ≤ 3 * (Usize.max / 4) ∧
          SweepEdges c es ps π0 ⦄ := by
  have hA0 : IsAnswer c es0 := henv.2.2.2.2.2.2.1
  have hle0 := ofEntries_le_ref hdet hA0 hE hsub
  have hπE : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0 := by
    obtain ⟨e, he, hep⟩ := hEP _ (hπ0.mono (fun π o h => hle0 π o h))
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    exact ⟨i, e, hi, hep⟩
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have space := henv.2.2.1.1.items
  have hparts : π0.expr.parts.length ≤ stepRoom := by
    obtain ⟨i, e, hi, hep⟩ := hπE
    apply parts_room henv.2.2.1
    rw [← hep]
    exact hHas e (List.mem_of_getElem? hi)
  have planned := hW.program
  unfold planWork at planned
  have hmemD : ∀ D ∈ c.prog.definitions,
      D.members.length + 2 ≤ Usize.max / 2 ∧ D.members.length ≤ W := by
    intro D hD
    have members : D.members.length ≤ c.prog.memberCount :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨D, hD, rfl⟩)
    omega
  have hszD : ∀ (J : Instance) (D : Definition), D ∈ c.prog.definitions →
      (sizePlacesS J D).length + 2 ≤ Usize.max / 2 ∧ (sizePlacesS J D).length ≤ W := by
    intro J D hD
    have rows : (D.tables.map fun t => t.rows.length).sum ≤ c.prog.rowCount :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨D, hD, rfl⟩)
    simp only [sizePlacesS, rowPlacesS, List.length_flatMap, List.length_map]
    omega
  have hWlen := hW.len
  unfold eval.machine.placed_from
  -- the run from the place
  obtain ⟨⟨res, heap1, memo1, trail1⟩, call, post⟩ := spec_imp_exists
    (model.visit live named hdet hE hEall hDB hNum hHas valid hW trail hkey (by omega) henv hsub
      hp hπE (fun _ => hk) hninv)
  simp only [call, bind_ok, uncurry]
  cases res with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using post
  | Ok u =>
  obtain ⟨current,es1, hext1, hlen1, henv1, hdone1, hkept1, htk1, hinv1⟩ := post
  simp only at hext1 hlen1 henv1 hkept1 htk1 hinv1
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have hk1 : KeptRep ctx.program.exprs.nodes.val heap1 trail1.reads es1 := hkept1.1 hkeep
  have hn : WfExprs ctx.program.exprs.nodes.val := henv1.2.1.1.1
  have hw1 : WfHeap ctx.program.exprs.nodes.val heap1 := henv1.2.1.2.2.1
  have hm1 : MemoRep c ctx.program.exprs.nodes.val heap1 memo1 es1 := henv1.2.2.2.2.2.1
  have hA1 : IsAnswer c es1 := henv1.2.2.2.2.2.2.1
  obtain ⟨new1, hnew1⟩ := hdone1.2.1
  have hπ01 : PlacedIn c es1 π0 := by rw [hnew1]; exact hπ0.append
  have he1 : HasEntry es1 π0 := hdone1.2.2.2.1
  have hcl1 : ClaimedPlaced c es1 := claimedPlaced_extend hπ0 hcl hdone1
  have hsub1 := hdone1.2.2.1
  have hle1 := ofEntries_le_ref hdet hA1 hE hsub1
  have hes1E : es1.length ≤ E.length := entries_le hE hA1 hsub1
  have hSes1 : supSum c es1 ≤ rates.supplied := supSum_le_of_ref hA1 hsub1 valid.values
  have hS01 : supSum c es0 ≤ supSum c es1 := supSum_ext hdone1.2.1
  have hes01 : es0.length ≤ es1.length := by rw [hnew1]; simp
  have hp1 := Lemma.Link.HeapSpec.heapExtends_place hext1 hp
  have hsz1 := named.size_le hinv1
  have hkeep1 : trail1.keep = true := htk1.1.trans hkeep
  have hkey1 : trail1.key.val = c.prog.maxKey := by rw [htk1.2.1]; exact hkey
  -- the places of its rule
  have hin1 : ∀ π, RulePlaces es1 π0 π → ∃ e ∈ E, e.place = π := by
    intro π h
    have hmr : MayRead c (Memo.ofEntries es1) π0 π :=
      (mayRead_iff hA1 ⟨[], by simp⟩ he1).mpr (Or.inl h)
    exact hEP _ ((PlacedIn.read hπ01 he1 hmr).mono (fun π o h => hle1 π o h))
  have room : es1.length + π0.expr.framedParts.length < Usize.max := by
    have eLen := List.Forall₂.length_eq hm1.1
    have slots : 2 * memo1.entries.val.length ≤ memo1.slots.val.length := henv1.doubled.1
    have cap : memo1.slots.val.length ≤ Usize.max := memo1.slots.property
    have few : π0.expr.framedParts.length ≤ stepRoom := by
      unfold Expr.framedParts
      split <;> simp_all; omega
    omega
  have framed : π0.expr.framedParts.length ≤ W := by
    have parts : π0.expr.parts.length ≤ W := by
      obtain ⟨i,e,hi,hep⟩ := hπE
      rw [← hep]
      rcases hHas e (List.mem_of_getElem? hi) with actual | ⟨m,u,synthetic⟩
      · have maxPart := ((Program.largest_spec henv.2.2.1.1.2.2.1).2.2 _ actual).1
        unfold Program.size at planned
        omega
      · simp [synthetic,Expr.parts]
    unfold Expr.framedParts
    split
    · obtain ⟨i,e,hi,_⟩ := hπE
      obtain ⟨positive,_⟩ := List.getElem?_eq_some_iff.mp hi
      have := hW.len
      simp only [List.length_singleton]
      omega
    · exact parts
  obtain ⟨writer,conn⟩ := model.rules current room (by have := hW.len; omega)
  obtain ⟨⟨built,mid⟩,ruleCall,rulePost⟩ := spec_imp_exists
    (try_rule_places_spec writer u conn.start hn hw1 hm1 hA1 henv1.doubled hk1 hp1 he1 hparts hmax)
  rw [conn.table,conn.slot] at ruleCall
  simp only [ruleCall,bind_ok,uncurry]
  cases built
  case Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact conn.stop rulePost
  rename_i places
  obtain ⟨ready,ps1,hps1,hnd1,_,hps1l,hmem1⟩ := rulePost
  simp only [bind_ok]
  -- the body of a list operator in the frame of each element of its list
  have hK1 : rates.entry * (es1.length - es0.length) +
      rates.entry * (E.length - es1.length) =
      rates.entry * (E.length - es0.length) := by
    rw [← Nat.mul_add]; congr 1; omega
  obtain ⟨⟨res2, heap2, memo2, trail2, places1⟩, call2, post2⟩ := spec_imp_exists
    (add_element_places_spec named hdet hE hEall hEP hDB hNum hHas valid hW trail1 hkey1 hkeep1
      (by omega) henv1 hsub1 hcl1 hπ01 he1 hk1 hp1 hps1 hnd1
      (fun π hπ => hin1 π ((hmem1 π).mp hπ)) hinv1 model mid (conn.next ready))
  simp only [call2, bind_ok, uncurry]
  cases res2 with
  | Err s =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using post2
  | Ok u2 =>
  obtain ⟨alive,es2, ⟨new2, hnew2⟩, hext2, ⟨el, helnd, helE, helO, hlen2⟩, henv2, hk2, htk2, hinv2,
    hsub2, hcl2, hop2, ps2, hps2, hnd2, hps2l, hmem2⟩ := post2
  simp only at hext2 hlen2 henv2 hk2 htk2 hinv2 hps2
  simp only [bind_ok]
  have hell : el.length ≤ E.length := nodup_places_length_le helnd helE
  have hm2 : MemoRep c ctx.program.exprs.nodes.val heap2 memo2 es2 := henv2.2.2.2.2.2.1
  have hA2 : IsAnswer c es2 := henv2.2.2.2.2.2.2.1
  have hπ02 : PlacedIn c es2 π0 := by rw [hnew2]; exact hπ01.append
  have he2 : HasEntry es2 π0 := by
    obtain ⟨e, he, hep⟩ := he1
    exact ⟨e, by rw [hnew2]; exact List.mem_append_left _ he, hep⟩
  have hle2 := ofEntries_le_ref hdet hA2 hE hsub2
  have hes2E : es2.length ≤ E.length := entries_le hE hA2 hsub2
  have hSes2 : supSum c es2 ≤ rates.supplied := supSum_le_of_ref hA2 hsub2 valid.values
  have hS12 : supSum c es1 ≤ supSum c es2 := supSum_ext ⟨new2, hnew2⟩
  have hes12 : es1.length ≤ es2.length := by rw [hnew2]; simp
  have hK2 : rates.entry * (es1.length - es0.length) +
      rates.entry * (es2.length - es1.length) =
      rates.entry * (es2.length - es0.length) := by
    rw [← Nat.mul_add]; congr 1; omega
  have hK3 : rates.entry * (es2.length - es0.length) ≤
      rates.entry * (E.length - es0.length) :=
    Nat.mul_le_mul_left _ (by omega)
  have hsz2 := named.size_le hinv2
  have hstep : ∀ π, PlacedStep c es2 π0 π → ∃ e ∈ E, e.place = π := fun π h =>
    hEP _ ((placedIn_of_step hπ02 he2 h).mono (fun π o h => hle2 π o h))
  have hmr : ∀ π, MayRead c (Memo.ofEntries es2) π0 π ↔
      RulePlaces es1 π0 π ∨ ElemStep es2 π0 π := fun π => mayRead_iff hA2 ⟨new2, hnew2⟩ he1
  have hps2E : ∀ π ∈ ps2, ∃ e ∈ E, e.place = π := by
    intro π hπ
    rcases (hmem2 π).mp hπ with h | h
    · exact hin1 π ((hmem1 π).mp h)
    · exact hstep π (Or.inl ((hmr π).mpr (Or.inr h)))
  -- the places that its value gives
  have hid : ∀ w, Memo.ofEntries es2 π0 = some (.val w) → InstDefinedIn c w := by
    intro w hw
    obtain ⟨e, he, -, heo⟩ := Lemma.Link.Lists.kd_ofEntries_exists hw
    exact hTF es2 hA2 hcl2 e he w heo
  have hin2 : ∀ w π, Memo.ofEntries es2 π0 = some (.val w) →
      (FoundBy c w π ∨ SizedBy c w π) → ∃ e ∈ E, e.place = π :=
    fun w π hw h => hstep π (Or.inr ⟨w, hw, h⟩)
  have hp2 := Lemma.Link.HeapSpec.heapExtends_place hext2 hp1
  obtain ⟨forward,decision,src⟩ := spec_imp_exists
    (forwards_value_spec hn henv2.2.1.2.2.1 hm2 hA2.1 hp2 he2
      (outgoing := alloc.vec.Vec.deref places1.places) (ps := ps2) (by rw [deref_val]; exact hps2.1))
  simp only [decision, bind_ok]
  cases forward
  swap
  · simp only [↓reduceIte, spec_ok]
    refine ⟨alive, es2, ⟨new1 ++ new2, by rw [hnew2, hnew1, List.append_assoc]⟩,
      HeapSpec.heapExtends_trans hext1 hext2, ⟨el, helnd, helE, helO, by omega⟩,
      henv2, hk2,
      ⟨htk2.1.trans htk1.1, htk2.2.1.trans htk1.2.1, named.ext_trans htk1.2.2 htk2.2.2⟩,
      hinv2, hsub2, hcl2, he2, hop2, ps2, hps2.1, hnd2, hps2E, by omega, ?_⟩
    exact SweepEdges.forward (fun π => by rw [hmem2 π, hmem1 π, hmr π]) (src rfl)
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨reader,link,frames,search⟩ := model.values alive
  obtain ⟨⟨res3, heap3, last⟩, call3, post⟩ := spec_imp_exists
    (add_value_places_spec reader u2 link.start (W := W) henv2.2.1 henv2.1 henv2.2.2.2.2.2.2.2.1
      (fun D hD => (hmemD D hD).1) (fun J D hD => (hszD J D hD).1)
      hmax hm2 hA2.1 hp2 hps2 hnd2 hps2E hid hin2 le_rfl
      (fun D hD => (hmemD D hD).2) (fun J D hD => (hszD J D hD).2) (by omega))
  rw [frames,link.table,link.slot,search] at call3
  rcases post with ⟨done,hext3,hw3,hcs3,post3⟩ | ⟨reason,eq,denial⟩
  case inr =>
    dsimp only at eq
    subst res3
    simp [call3,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact link.stop denial
  simp only at hext3 hw3 hcs3 post3
  simp only [call3, bind_ok, uncurry]
  cases res3 with
  | Err s =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using model.limit post3
  | Ok u3 =>
  obtain ⟨hlen3, ps, hps, hnd, hpsl, hmem⟩ := post3
  simp only [bind_ok, spec_ok]
  refine ⟨link.next done, es2, ⟨new1 ++ new2, by rw [hnew2, hnew1, List.append_assoc]⟩,
    HeapSpec.heapExtends_trans hext1 (HeapSpec.heapExtends_trans hext2 hext3),
    ⟨el, helnd, helE, helO, by omega⟩,
    stepEnv_extend henv2 hext3 hw3 (memoRep_mono' hext3 hm2) hA2 hcs3 henv2.doubled,
    keptRep_mono hext3 hk2,
    ⟨htk2.1.trans htk1.1, htk2.2.1.trans htk1.2.1, named.ext_trans htk1.2.2 htk2.2.2⟩,
    named.inv_mono hinv2 hext3 hw3 (fun _ _ h => h),
    hsub2, hcl2, he2, hop2, ps, hps.1, hnd, ?_, by omega, ?_⟩
  · intro π hπ
    rcases (hmem π).mp hπ with h | h
    · exact hps2E π h
    · obtain ⟨w, hw, h⟩ := h
      exact hin2 w π hw h
  · apply SweepEdges.direct
    intro π
    rw [hmem π, hmem2 π, hmem1 π, PlacedStep, hmr π]

/-- A value of an answer each entry of which is for a place of the request, or read by a later one,
is made of instances of defined definitions. -/
theorem instDefined_placed {c : Ctx} {A : Annotations} (hS : Setup c A) :
    ∀ es : List Entry, IsAnswer c es → ClaimedPlaced c es → ∀ e ∈ es, ∀ w,
      e.outcome = .val w → InstDefinedIn c w := by
  intro es hA hcl e he w ho
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  obtain ⟨Φ, D, T, hv, hw⟩ := Lemma.F1.f1_entry_valty hS hA hcl i es[i] (List.getElem?_eq_getElem hi) w ho
  exact instDefined_of_valty hv hw

end Lemma.Machine
