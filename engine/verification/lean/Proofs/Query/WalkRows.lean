module
public import Proofs.Query.DirectChildren

public import Proofs.Query.WalkChildren
public import Proofs.Query.WorldSupplies

/-! **The rows of a list of rows of an instance that `AInstanceAt` reaches** (`world.rs`):
`rows_place` gives the place of the list when reading a unit along a path reads it (`RowsRead`), and
`row_children` the rows of its elements at a position, or at any (`RowChild`). Every element of such a
list that may be an instance is ready, so no place is read to force it. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open Lemma.Link.Lists Lemma.Ir.QuerySimGiven Lemma.Link.WorldSupplies

variable {nodes : List ir.program.Node} {c : Ctx} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## The place of the list -/

/-- **`World::rows_read`** of a member whose expression is `m.expr` (`World.RowsRead`). -/
theorem rows_read_spec (hS : Setup c c.ann) (A : At nodes c (wide c) R E id.val π pi W heap ps)
    (hfit : Fit heap 128) {i l e : Usize} {I : Instance} {ln : Nat} {m : MemberDecl}
    (hI : InstanceRep nodes heap i.val I) (hl : NatRep l ln) (he : ExprRep nodes e.val m.expr) :
    eval.query.world.World.try_rows_read
        plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer W heap i l e () ⦃ r =>
      ∃ b, r.1 = .Ok b ∧
      (b = true ↔ (c.widening c.ann).RowsRead I ln m) ∧ Grew nodes heap r.2.1 1 ⦄ := by
  have hw := A.known.wf
  have E := A.env (stage_wide hS)
  have hg0 : Grew nodes heap heap 1 := (Grew.refl hw).mono (by omega)
  have hN := A.known.core.nodesEq
  have hlv : l.val = ln := hl.1
  unfold eval.query.world.World.try_rows_read
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer.extend,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (gv_instance_argument hI l) ?_
  intro o ho
  cases o with
  | some t =>
    obtain ⟨T, hT, -⟩ := ho
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, spec_ok]
    refine ⟨_,rfl,iff_of_false Bool.false_ne_true fun h => ?_, hg0⟩
    rw [hlv] at hT
    rw [h.1] at hT
    cases hT
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [hlv] at ho
    refine spec_bind (gv_instance_path hI) ?_
    intro path hpath
    refine spec_bind (Apply.path_push_grew (Machine.gvInternAt_of A.exprs) (s := .Label l)
      (g := .label ln) hw (hfit.room (by omega)) hpath hl) ?_
    rintro ⟨key, heap1⟩ ⟨hg1, hkey⟩
    dsimp only at hg1 hkey
    have hfb := given_without_fallback_spec W.ctx e l (hN.symm ▸ he)
    rw [hlv] at hfb
    have hrest : (∀ n, c.req (I.path ++ [.label ln]) ≠ some (.rows n)) →
        (do
          let b1 ← eval.query.world.given_without_fallback W.ctx e l
          ok ((.Ok b1 : core.result.Result Bool eval.storage.Stop), heap1, ())) ⦃ r =>
          ∃ b, r.1 = .Ok b ∧ (b = true ↔ (c.widening c.ann).RowsRead I ln m) ∧ Grew nodes heap r.2.1 1 ⦄ := by
      intro hno
      refine spec_bind hfb ?_
      intro b hb
      rw [spec_ok]
      refine ⟨_,rfl,hb.trans ⟨fun h => ⟨ho, Or.inr h⟩, ?_⟩, hg1⟩
      rintro ⟨-, ⟨n, h⟩ | h⟩
      · exact absurd h (hno n)
      · exact h
    refine spec_bind (given_request_lookup hg1.2.1 (gv_requestRep_ext hg1.1 E.req) hkey) ?_
    rintro o1 (⟨rfl, hnone⟩ | ⟨v, y, rfl, hy, hsome⟩)
    · exact hrest fun n h => by rw [hnone] at h; cases h
    · dsimp only
      obtain ⟨cv, hcv, hrows⟩ := reqVal_cell hy
      rw [Lemma.Link.HeapSpec.vec_index_ok hcv, bind_ok]
      cases cv with
      | Rows n =>
        simp only [spec_ok]
        obtain ⟨n', rfl⟩ := hrows.mp ⟨n, rfl⟩
        exact ⟨_,rfl,iff_of_true rfl ⟨ho, Or.inl ⟨n', hsome⟩⟩, hg1⟩
      | _ =>
        refine hrest fun n h => ?_
        rw [hsome] at h
        cases h
        obtain ⟨_, e'⟩ := hrows.mpr ⟨n, rfl⟩
        cases e'

/-- **`World::rows_place`**: the place of the list of the member, when reading a unit along a path
reads it. -/
theorem try_rows_place_spec (hS : Setup c c.ann) (A : At nodes c (wide c) R E id.val π pi W heap ps)
    (hfit : Fit heap 64) {i l : Usize} {I : Instance} {ln : Nat}
    (hI : InstanceRep nodes heap i.val I) (hl : NatRep l ln) :
    eval.query.world.World.try_rows_place
      plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer
      plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer W heap i l () ⦃ r =>
      ∃ place, r.1 = .Ok place ∧ Grew nodes heap r.2.1 2 ∧
      match place with
      | none => ∀ D m, c.prog.definitions[I.definition]? = some D → D.member ln = some m →
          ¬ (c.widening c.ann).RowsRead I ln m
      | some p => ∃ D m, c.prog.definitions[I.definition]? = some D ∧ D.member ln = some m ∧
          (c.widening c.ann).RowsRead I ln m ∧ PlaceRep nodes r.2.1 p ⟨I.frame ln, m.expr⟩ ⦄ := by
  have hw := A.known.wf
  have hca := (A.env (stage_wide hS)).agree
  have hg0 : Grew nodes heap heap 2 := (Grew.refl hw).mono (by omega)
  have hN := A.known.core.nodesEq
  unfold eval.query.world.World.try_rows_place
  refine spec_bind (gv_instance_definition hI) ?_
  intro d hd
  refine spec_bind (given_member hca.prog hca.tables d l) ?_
  intro o ho
  rw [hd.1, hl.1] at ho
  cases hD : c.prog.definitions[I.definition]? with
  | none =>
    rw [hD] at ho
    dsimp only at ho
    subst ho
    simp only [spec_ok]
    exact ⟨_,rfl,hg0, fun D m h => by cases h⟩
  | some D =>
  rw [hD] at ho
  dsimp only at ho
  cases hm : D.member ln with
  | none =>
    rw [hm] at ho
    dsimp only at ho
    subst ho
    simp only [spec_ok]
    exact ⟨_,rfl,hg0, fun D' m h h' => by cases h; rw [hm] at h'; cases h'⟩
  | some m =>
  rw [hm] at ho
  obtain ⟨mr, rfl, hmr⟩ := ho
  have he : ExprRep nodes mr.expr.val m.expr := by rw [← hN]; exact hmr.2.2.2.1
  dsimp only
  refine spec_bind (rows_read_spec hS A (hfit.mono (by omega)) hI hl he) ?_
  rintro ⟨res, heap1, ⟨⟩⟩ ⟨b, rfl,hb, hg1⟩
  dsimp only at hb hg1
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    refine ⟨_,rfl,hg1.mono (by omega), fun D' m' h h' hr => ?_⟩
    cases h
    rw [hm] at h'
    cases h'
    simpa using hb.mpr hr
  | true =>
    simp only [↓reduceIte,plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,
      Std.bind_assoc,uncurry,bind_ok]
    refine spec_bind (kd_make_frame_spec heap1 _ (some l) I (some ln) hg1.2.1
      ((hfit.grew hg1).room (by omega)) (heapExtends_instance hg1.1 hI) hl) ?_
    rintro ⟨f, heap2⟩ ⟨hg2, hf⟩
    dsimp only at hg2 hf
    simp only [spec_ok]
    exact ⟨_,rfl,hg1.trans hg2, D, m, rfl, hm, hb.mp rfl, hf, he⟩

theorem rows_place_spec (hS : Setup c c.ann) (A : At nodes c (wide c) R E id.val π pi W heap ps)
    (hfit : Fit heap 64) {i l : Usize} {I : Instance} {ln : Nat}
    (hI : InstanceRep nodes heap i.val I) (hl : NatRep l ln) :
    Lemma.Link.WorldStorage.directRowsPlace W heap i l ⦃ r => Grew nodes heap r.2 2 ∧
      match r.1 with
      | none => ∀ D m, c.prog.definitions[I.definition]? = some D → D.member ln = some m →
          ¬ (c.widening c.ann).RowsRead I ln m
      | some p => ∃ D m, c.prog.definitions[I.definition]? = some D ∧ D.member ln = some m ∧
          (c.widening c.ann).RowsRead I ln m ∧ PlaceRep nodes r.2 p ⟨I.frame ln, m.expr⟩ ⦄ := by
  unfold Lemma.Link.WorldStorage.directRowsPlace
  refine spec_bind (try_rows_place_spec hS A hfit hI hl) ?_
  rintro ⟨res,h,⟨⟩⟩ ⟨place,rfl,hg,hm⟩
  simp only [uncurry,plan.types.copied,bind_ok,spec_ok]
  exact ⟨hg,hm⟩

/-! ## The rows of an element -/

/-- **`row_at`**: whether an instance is at a row of the key `key`, at the position `k` or at any. -/
theorem row_at_spec (hw : WfHeap nodes heap) {j key : Usize} {J : Instance} {K : Key}
    (hJ : InstanceRep nodes heap j.val J) (hK : PathRep heap key.val K) (k : Option Usize) :
    eval.query.world.row_at heap j key k ⦃ b => b = true ↔
      ∃ x, J.path = K ++ [.position x] ∧ ∀ y, k.map (·.val) = some y → x = y ⦄ := by
  unfold eval.query.world.row_at
  refine spec_bind (gv_instance_path hJ) ?_
  intro p hp
  generalize hq : J.path = q at hp ⊢
  cases hp with
  | nil h =>
    rw [given_index_cell heap p _ h, bind_ok]
    simp
  | @push _ b s q' g h hp' hs =>
    rw [given_index_cell heap p _ h, bind_ok]
    have hlast : ∀ x, q' ++ [g] = K ++ [.position x] → q' = K ∧ g = .position x := fun x e => by
      obtain ⟨e1, e2⟩ := List.append_inj' e rfl
      exact ⟨e1, by simpa using e2⟩
    cases s with
    | Label u =>
      cases g <;> simp only [SegRep] at hs
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨x, e, -⟩
      exact absurd (hlast x e).2 (by simp)
    | Application u =>
      cases g <;> simp only [SegRep] at hs
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨x, e, -⟩
      exact absurd (hlast x e).2 (by simp)
    | Position u =>
      cases g with
      | label _ => simp only [SegRep] at hs
      | application _ => simp only [SegRep] at hs
      | position g =>
      simp only [SegRep] at hs
      have hu := hs.1
      dsimp only
      have hiff : b = key ↔ q' = K := by
        constructor
        · rintro rfl; exact Lists.pathFun hp' _ hK
        · rintro rfl; exact UScalar.eq_of_val_eq (given_pathRep_inj hw hp' hK)
      by_cases hb : b = key
      · simp only [hb, ↓reduceIte]
        have hqK := hiff.mp hb
        cases k with
        | none =>
          simp only [spec_ok]
          exact iff_of_true trivial ⟨g, by rw [hqK], by simp⟩
        | some y =>
          simp only [spec_ok, decide_eq_true_eq]
          constructor
          · rintro rfl
            exact ⟨g, by rw [hqK], by simp [hu]⟩
          · rintro ⟨x, e, hx⟩
            have e2 := (hlast x e).2
            have := hx y.val rfl
            simp only [Segment.position.injEq] at e2
            exact UScalar.eq_of_val_eq (by omega)
      · simp only [hb, ↓reduceIte, spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨x, e, -⟩
        exact hb (hiff.mpr (hlast x e).1)

/-- **`World::forced_insts`** of a ready element: its instance, if it is one, with no place read. -/
theorem forced_ready_spec {t : Usize} {x : Value} (ht : ThunkRep nodes heap t.val (.ready x)) :
    eval.query.world.World.try_forced_insts
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRecordBuffer
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _) W heap t () ⦃ r => ∃ fs, r = (.Ok fs, W, ()) ∧
      fs.val.length ≤ 1 ∧ (∀ y ∈ fs.val, y.2 = none) ∧
      (∀ y ∈ fs.val, ∃ J, x = .inst J ∧ InstanceRep nodes heap y.1.val J) ∧
      ∀ J, x = .inst J → ∃ y ∈ fs.val, InstanceRep nodes heap y.1.val J ⦄ := by
  unfold eval.query.world.World.try_forced_insts
  cases ht with
  | @ready _ v x hc hv =>
    rw [given_index_cell heap t _ hc, bind_ok]
    dsimp only
    by_cases hx : ∃ I, x = .inst I
    · obtain ⟨I, rfl⟩ := hx
      obtain ⟨j, hj, j', rfl, hjr⟩ := spec_imp_exists (gv_instance_of_value hv)
      rw [hj, bind_ok]
      dsimp only
      obtain ⟨out, ho, hov⟩ := spec_imp_exists (alloc.vec.Vec.push_spec
        (alloc.vec.Vec.new (Usize × Option eval.outcome.Place)) (j', none)
        (by have := usize_big; simp [alloc.vec.Vec.new]; omega))
      simp only [plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,ho,
        eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,spec_ok]
      have hov' : out.val = [(j', none)] := by rw [hov]; simp [alloc.vec.Vec.new]
      refine ⟨out, rfl, by rw [hov']; simp, by rw [hov']; simp, ?_, ?_⟩
      · rw [hov']
        intro y hy
        rw [List.mem_singleton] at hy
        subst hy
        exact ⟨I, rfl, hjr⟩
      · rintro J h
        cases h
        exact ⟨_, by rw [hov']; exact List.mem_singleton_self _, hjr⟩
    · have hn : eval.cells.instance_of_value heap v = ok none := by
        cases hv <;> first
          | exact absurd ⟨_, rfl⟩ hx
          | exact given_instance_of_value_other _ _ _ (by assumption) (by intro i h; cases h)
      simp only [hn, bind_ok, spec_ok]
      exact ⟨_, rfl, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new],
        by simp [alloc.vec.Vec.new], fun J h => absurd ⟨J, h⟩ hx⟩

/-- **`World::rows_of_element`** of a ready element `x`: its instance, when it is at a row of the
key, with the list. -/
theorem rows_of_element_spec (hw : WfHeap nodes heap) (hroom : ps.length ≤ heapRoom + 1)
    {s : eval.query.world.Reached} {S0 : Place → Prop} (hs : PlacesOf ps s.reads S0)
    {lid key : Usize} {K : Key} (hK : PathRep heap key.val K) (k : Option Usize) {ρ : Place}
    (hlid : ps[lid.val]? = some ρ) {x : Value} {fs : Slice (Usize × Option eval.outcome.Place)}
    (h1 : fs.val.length ≤ 1) (h2 : ∀ y ∈ fs.val, y.2 = none)
    (h3 : ∀ y ∈ fs.val, ∃ J, x = .inst J ∧ InstanceRep nodes heap y.1.val J)
    (h4 : ∀ J, x = .inst J → ∃ y ∈ fs.val, InstanceRep nodes heap y.1.val J)
    {out : alloc.vec.Vec eval.query.world.Reached} (hout : out.val.length ≤ heapRoom)
    {C : Instance → Place → Prop} (hk : Kids nodes heap ps S0 C out.val) :
    eval.query.world.World.rows_of_element
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRecordBuffer
      QueryTable.directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _)
      W heap s { lid, key, k } fs out () ⦃ r =>
      ∃ out', r = (.Ok (), W, heap, out', ()) ∧ Kids nodes heap ps S0 (fun J σ => C J σ ∨
        (x = .inst J ∧ (∃ y, J.path = K ++ [.position y] ∧ ∀ z, k.map (·.val) = some z → y = z) ∧
          σ = ρ)) out'.val ∧ out'.val.length ≤ out.val.length + 1 ⦄ := by
  have hbig := usize_big
  unfold eval.query.world.World.rows_of_element eval.query.world.World.rows_of_element_loop
  refine spec_bind (Pₘ := fun r => ∃ out', r = (.Ok (), W, out', ()) ∧
    Kids nodes heap ps S0 (fun J σ => C J σ ∨
        (x = .inst J ∧ (∃ y, J.path = K ++ [.position y] ∧ ∀ z, k.map (·.val) = some z → y = z) ∧
          σ = ρ)) out'.val ∧ out'.val.length ≤ out.val.length + 1) ?_ (by
      rintro _ ⟨out', rfl, h⟩
      simp only [uncurry, spec_ok]
      exact ⟨out', rfl, h⟩)
  rcases hfs : fs.val with _ | ⟨y, _ | ⟨z, zs⟩⟩
  · rw [loop.eq_def]
    unfold eval.query.world.World.rows_of_element_loop.body
    have hlt : ¬ (0#usize < Slice.len fs) := by simp [hfs]
    simp only [hlt, ↓reduceIte, bind_ok, spec_ok]
    refine ⟨out, rfl, ⟨fun a ha => ?_, ?_⟩, by omega⟩
    · obtain ⟨J, σ, hC, h⟩ := hk.1 a ha
      exact ⟨J, σ, Or.inl hC, h⟩
    · rintro J σ (hC | ⟨hx, -⟩)
      · exact hk.2 J σ hC
      · obtain ⟨y, hy, -⟩ := h4 J hx
        rw [hfs] at hy
        cases hy
  · obtain ⟨j, o⟩ := y
    have hmem : (j, o) ∈ fs.val := by rw [hfs]; exact List.mem_singleton_self _
    obtain rfl : o = none := h2 _ hmem
    obtain ⟨J, rfl, hJ⟩ := h3 _ hmem
    dsimp only at hJ
    have hstop : ∀ (out' : alloc.vec.Vec eval.query.world.Reached) (j1 : Usize), j1.val = 1 →
        Kids nodes heap ps S0 (fun J' σ => C J' σ ∨ ((Value.inst J) = .inst J' ∧
          (∃ y, J'.path = K ++ [.position y] ∧ ∀ z, k.map (·.val) = some z → y = z) ∧
          σ = ρ)) out'.val → out'.val.length ≤ out.val.length + 1 →
        loop (fun (self1, out1, host, j1) => eval.query.world.World.rows_of_element_loop.body
          plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRecordBuffer
      QueryTable.directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _) heap s
          { lid, key, k } fs self1 out1 host j1) (W, out', (), j1) ⦃ r => ∃ out', r = (.Ok (), W, out', ()) ∧
          Kids nodes heap ps S0 (fun J' σ => C J' σ ∨ ((Value.inst J) = .inst J' ∧
          (∃ y, J'.path = K ++ [.position y] ∧ ∀ z, k.map (·.val) = some z → y = z) ∧
          σ = ρ)) out'.val ∧ out'.val.length ≤ out.val.length + 1 ⦄ := by
      intro out' j1 hj1 h hl
      rw [loop.eq_def]
      unfold eval.query.world.World.rows_of_element_loop.body
      have hlt : ¬ (j1 < Slice.len fs) := by simp [hfs]; omega
      simp only [hlt, ↓reduceIte, bind_ok, spec_ok]
      exact ⟨out', rfl, h, hl⟩
    rw [loop.eq_def]
    refine spec_bind (Pₘ := fun q => ∃ out1 j1, q = cont (W, out1, (), j1) ∧ j1.val = 1 ∧
      Kids nodes heap ps S0 (fun J' σ => C J' σ ∨ ((Value.inst J) = .inst J' ∧
          (∃ y, J'.path = K ++ [.position y] ∧ ∀ z, k.map (·.val) = some z → y = z) ∧
          σ = ρ)) out1.val ∧ out1.val.length ≤ out.val.length + 1) ?_ (by
        rintro _ ⟨out1, j1, rfl, hj1, h, hl⟩
        exact hstop out1 j1 hj1 h hl)
    dsimp only
    unfold eval.query.world.World.rows_of_element_loop.body
    have hlt : 0#usize < Slice.len fs := by simp [hfs]
    have hix : Slice.index_usize fs 0#usize = ok (j, none) := by
      simp [Slice.index_usize, hfs]
    obtain ⟨j1, hj1, hj1v⟩ := usize_add_ok (x := 0#usize) (y := 1#usize) (by simp; omega)
    simp only [hlt, ↓reduceIte, hix, bind_ok, uncurry]
    refine spec_bind (row_at_spec hw hJ hK k) ?_
    intro b hb
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hj1, bind_ok, spec_ok]
      refine ⟨out, j1, rfl, by simpa using hj1v, ⟨fun a ha => ?_, ?_⟩, by omega⟩
      · obtain ⟨J', σ, hC, h⟩ := hk.1 a ha
        exact ⟨J', σ, Or.inl hC, h⟩
      · rintro J' σ (hC | ⟨hx, hp, -⟩)
        · exact hk.2 J' σ hC
        · cases hx
          simpa using hb.mpr hp
    | true =>
      simp only [↓reduceIte,WorldStorage.try_copy_eq,direct_insert_id,
        plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store,Std.bind_assoc,
        uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
      refine spec_bind (hs.copy hroom) ?_
      intro rd hrd
      refine spec_bind (hrd.insert hroom hlid) ?_
      rintro ⟨_, rd1⟩ hrd1
      dsimp only at hrd1
      refine spec_bind (alloc.vec.Vec.push_spec out
        ({ «instance» := j, reads := rd1 } : eval.query.world.Reached) (by omega)) ?_
      intro out1 ho1v
      rw [hj1, bind_ok, spec_ok]
      refine ⟨out1, j1, rfl, by simpa using hj1v, ?_, by rw [ho1v]; simp⟩
      rw [ho1v]
      refine ⟨fun a ha => ?_, ?_⟩
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨J', σ, hC, h⟩ := hk.1 a ha
          exact ⟨J', σ, Or.inl hC, h⟩
        · rw [List.mem_singleton] at ha
          subst ha
          exact ⟨J, ρ, Or.inr ⟨rfl, hb.mp rfl, rfl⟩, hJ, hrd1⟩
      · rintro J' σ (hC | ⟨hx, hp, -⟩)
        · obtain ⟨a, ha, h⟩ := hk.2 J' σ hC
          exact ⟨a, List.mem_append_left _ ha, h⟩
        · cases hx
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hJ⟩
  · rw [hfs] at h1
    simp at h1

/-! ## `row_children` -/

/-- The loop of `row_children` over the elements `els` of the list, all ready: an entry for every
instance among them at a row of the key. -/
theorem row_loop_spec (hw : WfHeap nodes heap) (hroom : ps.length ≤ heapRoom + 1)
    {i : Usize} {is : eval.query.table.IdSet} {S0 : Place → Prop} (hs : PlacesOf ps is S0)
    {lid key : Usize} {K : Key} (hK : PathRep heap key.val K) (k : Option Usize) {ρ : Place}
    (hlid : ps[lid.val]? = some ρ) {r : eval.query.table.Record} {els : List Thunk}
    (hels : List.Forall₂ (fun i t => ThunkRep nodes heap i t) (r.elems.items.val.map (·.val)) els)
    (hrd : ∀ t ∈ els, ∃ x, t = .ready x) :
    eval.query.world.try_row_children_loop
      plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRecordBuffer
      QueryTable.directIds (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _)
      (plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot _) W heap i is k () (alloc.vec.Vec.new _) r lid key none
      0#usize ⦃ q => q.2.1 = W ∧ q.2.2.1 = heap ∧ match q.1 with
        | .Ok out => Kids nodes heap ps S0 (fun J σ => Thunk.ready (.inst J) ∈ els ∧
            (∃ y, J.path = K ++ [.position y] ∧ ∀ z, k.map (·.val) = some z → y = z) ∧ σ = ρ)
            out.val ∧ out.val.length ≤ heapRoom + 1
        | .Err h => h = .Stop .Index ⦄ := by
  have hlen : r.elems.items.val.length = els.length := by
    rw [← hels.length_eq, List.length_map]
  have hmax := alloc.vec.Vec.len_ineq r.elems.items
  unfold eval.query.world.try_row_children_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.query.world.World × eval.heap.Heap × plan.occurrences.Direct ×
      alloc.vec.Vec eval.query.world.Reached × Option eval.query.table.Halt × Usize =>
      els.length - q.2.2.2.2.2.val)
    (inv := fun q => q.1 = W ∧ q.2.1 = heap ∧ q.2.2.2.2.1 = none ∧ q.2.2.2.2.2.val ≤ els.length ∧
      Kids nodes heap ps S0 (fun J σ => Thunk.ready (.inst J) ∈ els.take q.2.2.2.2.2.val ∧
        (∃ y, J.path = K ++ [.position y] ∧ ∀ z, k.map (·.val) = some z → y = z) ∧ σ = ρ)
        q.2.2.2.1.val ∧ q.2.2.2.1.val.length ≤ heapRoom + 1)
  · rintro ⟨W1, heap1, ⟨⟩, out, need, i1⟩ ⟨hW1, hh1, hn1, hi1, hk, hol⟩
    dsimp only at hW1 hh1 hn1 hi1 hk hol ⊢
    subst hW1 hh1 hn1
    unfold eval.query.world.try_row_children_loop.body
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
    by_cases hlt : i1 < alloc.vec.Vec.len r.elems.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i1.val < r.elems.items.val.length := by simpa using hlt
      have hlt2 : i1.val < els.length := by omega
      refine spec_bind (table_room_spec _) ?_
      intro r0 hr0
      cases r0 with
      | Err h =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        exact ⟨trivial, trivial, hr0⟩
      | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hout : out.val.length ≤ heapRoom := by simpa using hr0
      have hj : r.elems.items.val[i1.val]? = some r.elems.items.val[i1.val] :=
        List.getElem?_eq_getElem hlt'
      rw [HeapSpec.vec_index_ok hj, bind_ok]
      obtain ⟨t, ht, htr⟩ := Lemma.Ir.forall₂_getElem? hels
        (show (r.elems.items.val.map (·.val))[i1.val]? = some r.elems.items.val[i1.val].val by
          rw [List.getElem?_map, hj]; rfl)
      obtain ⟨x, rfl⟩ := hrd t (List.mem_of_getElem? ht)
      refine spec_bind (forced_ready_spec htr) ?_
      rintro _ ⟨fs, rfl, h1, h2, h3, h4⟩
      simp only [uncurry]
      have hdv : (alloc.vec.Vec.deref fs).val = fs.val := by simp [alloc.vec.Vec.deref]
      refine spec_bind (rows_of_element_spec (s := { «instance» := i, reads := is }) hw hroom hs
        hK k hlid (by rw [hdv]; exact h1) (by rw [hdv]; exact h2) (by rw [hdv]; exact h3)
        (by rw [hdv]; exact h4) hout hk) ?_
      rintro _ ⟨out', rfl, hk', hol'⟩
      obtain ⟨i5, hi5, hi5v⟩ := usize_add_ok (x := i1) (y := 1#usize) (by simp; omega)
      have hi5' : i5.val = i1.val + 1 := by simpa using hi5v
      simp only [uncurry, bind_ok, hi5, spec_ok]
      refine ⟨⟨trivial, trivial, trivial, by omega, ?_, by omega⟩, by omega⟩
      have hiff : ∀ J σ, ((Thunk.ready (.inst J) ∈ els.take i1.val ∧
          (∃ y, J.path = K ++ [.position y] ∧ ∀ z, k.map (·.val) = some z → y = z) ∧ σ = ρ) ∨
          (x = .inst J ∧ (∃ y, J.path = K ++ [.position y] ∧
            ∀ z, k.map (·.val) = some z → y = z) ∧ σ = ρ)) ↔
          (Thunk.ready (.inst J) ∈ els.take i5.val ∧
          (∃ y, J.path = K ++ [.position y] ∧ ∀ z, k.map (·.val) = some z → y = z) ∧ σ = ρ) := by
        intro J σ
        rw [hi5', List.take_add_one, ht]
        simp only [Option.toList_some, List.mem_append, List.mem_singleton, Thunk.ready.injEq]
        rw [eq_comm (a := x), ← or_and_right]
      refine ⟨fun a ha => ?_, fun J σ h => hk'.2 J σ ((hiff J σ).mpr h)⟩
      obtain ⟨J, σ, hC, h⟩ := hk'.1 a ha
      exact ⟨J, σ, (hiff J σ).mp hC, h⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hie : els.length ≤ i1.val := by
        have : ¬ i1.val < r.elems.items.val.length := by simpa using hlt
        omega
      rw [List.take_of_length_le hie] at hk
      exact ⟨trivial, trivial, hk, hol⟩
  · exact ⟨rfl, rfl, rfl, by simp, Kids.none (by simp), by simp [alloc.vec.Vec.new]⟩

/-- **`World::row_children`**: the rows of the member `l` of an instance at a key, at a position or
at any (`AInstanceAt.row`), when the lists of rows read are lists of one definition. -/
theorem row_children_spec (hS : Setup c c.ann) (A : At nodes c (wide c) R E id.val π pi W heap ps)
    (hfit : Fit heap 32) (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key} {I : Instance}
    {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs)
    {s : eval.query.world.Reached} (hs : InstanceRep nodes heap s.«instance».val I)
    {S0 : Place → Prop} (hr : PlacesOf ps s.reads S0) {l : Usize} {ln : Nat} (hl : NatRep l ln)
    (hT : ∀ D m, c.prog.definitions[I.definition]? = some D → D.member ln = some m →
      (c.widening c.ann).RowsRead I ln m → ∃ dd, m.ty = .list (.inst {dd}) ∨ m.ty = .list (.row dd))
    (k : Option Usize) :
    Lemma.Link.WorldStorage.directRows W heap s l k ⦃ r =>
      Post nodes c (wide c) R E id.val π W heap ps r.1 r.2.1 r.2.2 fun t ps' => Grew nodes heap r.2.2 3 ∧
        SameWalks W r.2.1 ∧
        Kids nodes r.2.2 ps' S0 (RowChild (c.widening c.ann) P I ln (k.map (·.val))) t.val ∧
        t.val.length ≤ heapRoom + 1 ⦄ := by
  have hI := Machine.gvInternAt_of A.exprs
  unfold Lemma.Link.WorldStorage.directRows eval.query.world.try_row_children
  rw [Std.bind_assoc]
  refine spec_bind (try_rows_place_spec hS A (hfit.mono (by omega)) hs hl) ?_
  rintro ⟨res, heap1, ⟨⟩⟩ ⟨o,rfl,hg1, ho⟩
  dsimp only at hg1 ho
  obtain ⟨M1, A1⟩ := A.grew hg1
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases o with
  | none =>
    simp only [uncurry,bind_ok,spec_ok]
    refine ⟨ps, 0, M1, A1.known, hg1.mono (by omega), .refl W, Kids.none ?_,
      by simp [alloc.vec.Vec.new]⟩
    rintro J ρ ⟨D, m, j, hD, hm, hrr, -⟩
    exact ho D m hD hm hrr
  | some p =>
  obtain ⟨D, m, hD, hm, hrr, hp⟩ := ho
  obtain ⟨dd, hty⟩ := hT D m hD hm hrr
  have hleaf := list_leaf hS hi hD hm hrr hty
  simp only [WorldStorage.try_recall_eq,Std.bind_assoc,uncurry,bind_ok]
  refine spec_bind ((recall_same _ _).spec
    (recall_spec A1 hp (below_leaf hnl (Late.goodP_whole.mpr hleaf.1) hleaf.2
      (reach_within hS hi (some _) _ _)))) ?_
  rintro ⟨r, W1⟩ ⟨hr1, hsame1⟩
  cases r with
  | Err h =>
    simp only [bind_ok, uncurry, from_halt, spec_ok]
    exact hr1.err.after M1
  | Ok val =>
  simp only [bind_ok,WorldStorage.try_rule_eq,Std.bind_assoc,uncurry]
  obtain ⟨ps1, k1, M2, K2, hrec⟩ := hr1
  dsimp only at M2 K2 hrec
  have A2 := A1.next M2 K2
  refine spec_bind ((rule_id_same _ _).spec (rule_id_spec A2 hp)) ?_
  rintro ⟨r, W2⟩ ⟨hr2, hsame2⟩
  cases r with
  | Err h =>
    simp only [bind_ok, uncurry, from_halt, spec_ok]
    exact hr2.err.after (M1.trans M2)
  | Ok lid =>
  simp only [bind_ok,Std.bind_assoc,uncurry,
    plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer.extend]
  obtain ⟨ps2, k2, M3, K3, hlid⟩ := hr2
  dsimp only at M3 K3 hlid
  have A3 := A2.next M3 K3
  have hs1 := heapExtends_instance hg1.1 hs
  refine spec_bind (gv_instance_path hs1) ?_
  intro base hbase
  refine spec_bind (Apply.path_push_grew hI (s := .Label l) (g := .label ln)
    hg1.2.1 ((hfit.grew hg1).room (by omega)) hbase hl) ?_
  rintro ⟨key, heap2⟩ ⟨hg2, hkey⟩
  dsimp only at hg2 hkey
  obtain ⟨M4, A4⟩ := A3.grew hg2
  obtain ⟨ts, hts, hels⟩ := hrec.1.2.1
  have hels' := hels.imp fun _ _ h => heapExtends_thunk hg2.1 h
  rw [← hts.1] at hels'
  obtain ⟨fb, hfb, hrq⟩ := rowsRead_given hS hi hD hm hrr
  have hgiven : ∀ t, ElemFrom (c.widening c.ann) ⟨I.frame ln, m.expr⟩ t → ∃ x, t = .ready x := by
    intro t ht
    rw [hfb] at ht
    obtain ⟨x, hx, -⟩ := RKP.given_elem (Φ := I.frame ln) hD hm hrr.1 hrq hty ht
    exact ⟨x, hx⟩
  have hM := ((M1.trans M2).trans M3).trans M4
  refine spec_bind (row_loop_spec (W := W2) (i := s.«instance») (r := val) hg2.2.1
    K3.core.placesRoom ((hr.mono M2.step.places).mono M3.step.places) hkey k hlid hels'
    fun t ht => hgiven t ((Late.elemFrom_whole _).mp ((hrec.2.1.elems t).mpr (Or.inl ht)))) ?_
  rintro ⟨r, W3, heap3, ⟨⟩⟩ ⟨rfl, rfl, hq⟩
  simp only [uncurry,spec_ok]
  dsimp only at hq ⊢
  cases r with
  | Err h =>
    subst hq
    rfl
  | Ok out =>
  obtain ⟨hq, hol⟩ := hq
  refine ⟨ps2, _, hM, A4.known, hg1.trans hg2, hsame1.trans hsame2, ?_, hol⟩
  have hpath := hi.path_eq
  have hiff : ∀ J σ, (Thunk.ready (.inst J) ∈ (R ⟨I.frame ln, m.expr⟩).elems ∧
      (∃ y, J.path = I.path ++ [.label ln] ++ [.position y] ∧
        ∀ z, k.map (·.val) = some z → y = z) ∧ σ = ⟨I.frame ln, m.expr⟩) ↔
      RowChild (c.widening c.ann) P I ln (k.map (·.val)) J σ := by
    intro J σ
    rw [hpath]
    constructor
    · rintro ⟨h1, ⟨y, h2, h3⟩, h4⟩
      exact ⟨D, m, y, hD, hm, hrr, (Late.elemFrom_whole _).mp ((hrec.2.1.elems _).mpr (Or.inl h1)), by simpa using h2, h3, h4⟩
    · rintro ⟨D', m', y, hD', hm', -, h1, h2, h3, h4⟩
      rw [show c.prog.definitions[I.definition]? = some D' from hD'] at hD
      cases hD
      rw [hm] at hm'
      cases hm'
      refine ⟨?_, ⟨y, by simpa using h2, h3⟩, h4⟩
      rcases hrec.2.1.readyCovered (fun h => h) _ ((Late.elemFrom_whole _).mpr h1) with h | ⟨t, ht, hf⟩
      · exact (Lemma.Ir.Value.Rigid.ne_inst h J rfl).elim
      · obtain ⟨x, rfl⟩ := hgiven t ((Late.elemFrom_whole _).mp ((hrec.2.1.elems t).mpr (Or.inl ht)))
        cases hf
        exact ht
  refine ⟨fun a ha => ?_, fun J σ h => hq.2 J σ ((hiff J σ).mpr h)⟩
  obtain ⟨J, σ, hC, h⟩ := hq.1 a ha
  exact ⟨J, σ, (hiff J σ).mp hC, h⟩

end Lemma.Link.WorldEnsure
