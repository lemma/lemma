module
public import Proofs.Query.DirectRecords

public import Proofs.Query.SizeRound
public import Proofs.Query.WorldRounds

/-! The sizes of `World::ensure`: the rounds over the places read late, and their number. Every round but
the last makes the weight of the table larger (`total_lt`), and only made places weigh anything. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.FrameHold
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Ir.Record
open Lemma.Ir.RecordJoin

variable {C : Caps} {ctx : eval.context.Ctx} {w w' : Late.World} {w₀ : World} {S : Start}
  {P I N W L K : Nat} {nodes : List ir.program.Node} {c : Ctx} {id : Usize}
  {π : Place} {pi : eval.outcome.Place} {wd wd' : eval.query.world.World} {heap heap' : eval.heap.Heap}
  {ps ps' : List Place} {D : Place → Prop}

/-! ## The world of the next round -/

theorem grown_inst {made : Place → Prop} (G : Grown w w' made) (hN : Next w w') {A : Annotations}
    {i : Instance} (h : Late.MadeI w A S i) : Late.MadeI w' A S i :=
  h.mono (fun _ h => h) (fun _ h => h) G.ctx (hN.2.2 A) (fun _ _ hn hv =>
    ⟨fun h => hn ((G.changes _).mp h), G.mayOut hv⟩) fun _ _ ⟨o, h1, h2⟩ => ⟨o, G.mayOut h1, h2⟩

theorem grown_frame {made : Place → Prop} (G : Grown w w' made) (hN : Next w w') {A : Annotations}
    {Φ : Frame} (h : Late.MadeF w A S Φ) : Late.MadeF w' A S Φ :=
  h.mono (fun _ h => h) (fun _ h => h) G.ctx (hN.2.2 A) (fun _ _ hn hv =>
    ⟨fun h => hn ((G.changes _).mp h), G.mayOut hv⟩) fun _ _ ⟨o, h1, h2⟩ => ⟨o, G.mayOut h1, h2⟩

/-- A place that a round makes, the next one makes too. -/
theorem grown_made {made : Place → Prop} (G : Grown w w' made) (hN : Next w w') {A : Annotations}
    (h : Late.MadeP w A S π) : Late.MadeP w' A S π :=
  ⟨hN.2.2 A π h.1, h.2.mono (fun _ => grown_inst G hN) fun _ _ _ _ => grown_frame G hN⟩

/-- The table of the next round holds values and elements of made frames. -/
theorem grown_table {made : Place → Prop} (G : Grown w w' made) (hN : Next w w') {A : Annotations}
    (F : FamWorld w A) (T : Late.MadeTable w A S) (hm : ∀ ρ, made ρ → Late.MadeP w A S ρ) :
    Late.MadeTable w' A S := by
  have K := Late.kept_of F.ranked T
  constructor
  · intro ρ o h
    refine HoldO.mono (C := Late.madeCheck w A S) (C' := Late.madeCheck w' A S)
      (fun _ => grown_inst G hN) (fun _ _ _ _ => grown_frame G hN) ?_
    rcases G.out h with h | ⟨h1, h2⟩
    · exact T.out h
    · exact K.out (hm ρ h1) h2
  · intro ρ t h
    refine HoldT.mono (C := Late.madeCheck w A S) (C' := Late.madeCheck w' A S)
      (fun _ => grown_inst G hN) (fun _ _ _ _ => grown_frame G hN) ?_
    rcases G.elem h with h | ⟨h1, h2⟩
    · exact T.elem h
    · exact K.thunk (hm ρ h1) h2

/-! ## The weight of the table -/

theorem sum_filter {α : Type} {f : α → Nat} {q : α → Prop} {b : Nat} (h0 : ∀ x, ¬ q x → f x = 0) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ b) → (xs.map f).sum ≤ (xs.filter (fun x => decide (q x))).length * b
  | [], _ => by simp
  | x :: xs, h => by
    have ih := sum_filter h0 xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    by_cases hq : q x
    · simp only [List.map_cons, List.sum_cons, hq, decide_true, List.filter_cons_of_pos,
        List.length_cons, Nat.succ_mul]
      omega
    · simp only [List.map_cons, List.sum_cons, h0 x hq, hq, decide_false, Bool.false_eq_true,
        not_false_eq_true, List.filter_cons_of_neg]
      omega

/-- The weight of a table is bounded by the made places. -/
theorem total_made (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hn : ps.Nodup)
    (ho : ∀ π o, w.out π o → Late.MadeP w c.ann S π) (he : ∀ π t, w.elem π t → ∃ o, w.out π o) {U T : Nat}
    (hb : Below' U T w ps) : total U w ps ≤ P * (4 * U + 5 + T) := by
  refine (sum_filter (q := fun π => ∃ o, w.out π o) (b := 4 * U + 5 + T) (fun π h => ?_) ps
    fun π hπ => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · exact Late.wt_none (fun o ho => h ⟨o, ho⟩) fun t ht => h (he π t ht)
  · obtain ⟨a, ⟨h1, h2, -⟩, h3, h4⟩ := hb π hπ
    exact (Late.wt_le h1 (fun t ht => ((h2 t).mp ht).2) h3).trans (by omega)
  · refine made_length hs B (hn.sublist List.filter_sublist) fun π hπ => ?_
    obtain ⟨o, h⟩ := of_decide_eq_true (List.mem_filter.mp hπ).2
    exact ho π o h

/-- What the records of the round before hold is below the caps. -/
theorem below_caps (F : FamWorld w c.ann) (hag : Again w) (hcut : w.cut)
    (ho : ∀ π o, w.out π o → Late.MadeP w c.ann S π) (hW : WorldCore nodes c w wd heap ps)
    (hw : Held C ctx wd heap) : Below' (C.insts + C.lists) C.elems w ps := by
  intro π hπ
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hπ
  have hil : i < wd.prev.val.length := by rw [hW.prevLen]; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨a, h1, h2, -⟩ := hW.prev i π _ hi (List.getElem?_eq_getElem hil)
  have h2 := h2 hcut
  have hcap := hw.prev _ (List.getElem_mem hil)
  generalize wd.prev.val[i] = r at h1 hcap
  obtain ⟨rr, relems, rways⟩ := r
  have hother : a.rep.parts.other = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro v hv
    obtain ⟨k1, k2, k3⟩ := h2.1.otherKind v hv
    have hout := (h2.1.other v k1 k2 k3).mpr hv
    rcases value_kind F (ho π _ hout).1 ((hag hcut π).1 _ hout) with h | h | ⟨j, h⟩
    · exact k1 h
    · exact k2 h
    · exact k3 j h
  obtain ⟨h3, ⟨ts, h4, h5⟩, -⟩ := h1
  refine ⟨a, h2, ?_, ?_⟩
  · have hrep := hcap.rep
    have htop := h2.1.topLists
    unfold ARep.size AParts.size
    rw [hother]
    generalize a.rep = b at h3 htop ⊢
    rcases rr with p | v | ⟨f, p⟩ <;> rcases b with q | s | ⟨g, q⟩ <;> try exact h3.elim
    · obtain ⟨-, ⟨is, e1, e2⟩, -⟩ := h3
      have := hrep
      simp only [RepCap, RepIn] at this
      rw [idSetRep_length e1, e2.length_eq] at this
      simp only [ARep.parts, htop q rfl, List.length_nil]
      omega
    · simp [ARep.parts, AParts.empty]
    · obtain ⟨-, ⟨ls, e3, e4⟩, ⟨is, e1, e2⟩, -⟩ := h3
      obtain ⟨t1, t2, -⟩ := hrep
      rw [idSetRep_length e1, e2.length_eq] at t1
      rw [idSetRep_length e3, e4.length_eq] at t2
      simp only [ARep.parts, List.length_nil]
      omega
  · have := hcap.elems
    rw [idSetRep_length h4, h5.length_eq] at this
    exact this

/-! ## The records that a round opens again -/

theorem record_copy_elems (r : eval.query.table.Record) :
    Post (eval.query.table.Record.copy r) fun q => ∀ v ∈ q.elems.items.val, v ∈ r.elems.items.val := by
  rw [Lemma.Link.QueryTable.copy_record]
  refine post_bind (post_true _) fun a _ => post_bind (eval_query_table_IdSet_copy _) fun b hb => ?_
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
    post_bind (post_true _) fun _ _ => post_ok.mpr hb.2

theorem table_record (t : eval.query.table.PlaceTable) (id : Usize) :
    Post (eval.query.table.PlaceTable.record t id) fun r => t.records.val[id.val]? = some r := by
  unfold eval.query.table.PlaceTable.record
  exact Aeneas_Std_alloc_vec_Vec_index _ _

theorem flag_set_false {xs : List Bool} {i j : Nat} (h : (xs.set i false)[j]? = some true) :
    xs[j]? = some true := by
  rw [List.getElem?_set] at h
  split at h
  · split at h <;> cases h
  · exact h

theorem count_set_false (xs : List Bool) (i : Nat) : (xs.set i false).count true ≤ xs.count true := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => cases x <;> simp
    | succ i => have := ih i; simp only [List.set_cons_succ, List.count_cons]; omega

/-- **`World::open_round`** adds nothing, and its records are those of the round. -/
theorem open_round_size (hw : Held C ctx wd heap) (hE : ElemsIn nodes w₀ c.ann S wd heap)
    (hm : ∀ i ∈ wd.made.val, wd.finished.val[i.val]? = some true) :
    Post (eval.query.world.World.open_round Lemma_irEvalQueryWorldRoundBuffer wd ()) fun r => r.1 = .Ok () ∧
      ∃ fin prev later, r.2.1 = { wd with finished := fin, prev := prev, later := later } ∧
        fin.val.length = wd.finished.val.length ∧ fin.val.count true ≤ wd.finished.val.count true ∧
        (∀ i : Nat, fin.val[i]? = some true → wd.finished.val[i]? = some true) ∧
        (∀ q ∈ prev.val, RecCap C heap.cells.val q ∧ ElemsOk nodes w₀ c.ann S heap q) ∧
        ∀ i ∈ later.items.val, i ∈ wd.later.items.val ∨ i ∈ wd.made.val := by
  unfold eval.query.world.World.open_round
  refine post_bind (P := fun x => x.1 = .Ok () ∧ x.2.1.val.length = wd.finished.val.length ∧
    x.2.1.val.count true ≤ wd.finished.val.count true ∧
    (∀ i : Nat, x.2.1.val[i]? = some true → wd.finished.val[i]? = some true) ∧
    (∀ q ∈ x.2.2.1.val, RecCap C heap.cells.val q ∧ ElemsOk nodes w₀ c.ann S heap q) ∧
    ∀ i ∈ x.2.2.2.1.items.val, i ∈ wd.later.items.val ∨ i ∈ wd.made.val) ?_ ?_
  swap
  · rintro ⟨r,v,v1,is,⟨⟩⟩ ⟨hr,h⟩
    change r = _ at hr
    subst r
    exact post_ok.mpr ⟨rfl,v, v1, is, rfl, h⟩
  unfold eval.query.world.World.open_round_loop
  refine post_loop (fun x => x.1.val.length = wd.finished.val.length ∧
    x.1.val.count true ≤ wd.finished.val.count true ∧
    (∀ i : Nat, x.1.val[i]? = some true → wd.finished.val[i]? = some true) ∧
    (∀ q ∈ x.2.1.val, RecCap C heap.cells.val q ∧ ElemsOk nodes w₀ c.ann S heap q) ∧
    ∀ i ∈ x.2.2.1.items.val, i ∈ wd.later.items.val ∨ i ∈ wd.made.val)
    ⟨rfl, Nat.le_refl _, fun _ h => h, fun q hq => ⟨hw.prev q hq, hE.2.2 q hq⟩, fun _ h => .inl h⟩ ?_
  rintro ⟨v3, v4, is1,⟨⟩,i1⟩ ⟨h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 h3 h4 h5
  unfold eval.query.world.World.open_round_loop.body
  dsimp only
  split
  swap
  · exact post_ok.mpr ⟨rfl,h1, h2, h3, h4, h5⟩
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun id hid => ?_
  have hmem := List.mem_of_getElem? hid
  refine post_bind (table_record _ _) fun r hr => ?_
  have hcap := hw.records r (List.mem_of_getElem? hr)
  have hok := hE.2.1 id.val r (hm id hmem) hr
  simp only [Lemma_irEvalQueryWorldRecordBuffer.duplicate,Std.bind_assoc]
  refine post_bind (post_and (eval_query_table_Record_copy r hcap) (record_copy_elems r)) ?_
  rintro r1 ⟨c1, c2⟩
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  by_cases hl4 : id.val < v4.val.length
  swap
  · refine post_bind (P := fun _ => False) ?_ fun _ h => h.elim
    rw [alloc.vec.Vec.index_mut_slice_index]
    unfold alloc.vec.Vec.index_mut_usize
    exact post_bind (Aeneas_Std_alloc_vec_Vec_index v4 id) fun x hx =>
      absurd (List.getElem?_eq_some_iff.mp hx).1 hl4
  by_cases hl3 : id.val < v3.val.length
  swap
  · refine post_bind (post_true _) fun _ _ => ?_
    refine post_bind (P := fun _ => False) ?_ fun _ h => h.elim
    rw [alloc.vec.Vec.index_mut_slice_index]
    unfold alloc.vec.Vec.index_mut_usize
    exact post_bind (Aeneas_Std_alloc_vec_Vec_index v3 id) fun x hx =>
      absurd (List.getElem?_eq_some_iff.mp hx).1 hl3
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hl4), bind_ok]
  dsimp only [uncurry]
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hl3), bind_ok]
  dsimp only [uncurry]
  simp only [Lemma_irEvalQueryWorldRecordBuffer.schedule,Std.bind_assoc]
  refine post_bind (eval_query_table_IdSet_insert is1 id) ?_
  rintro ⟨b, is2⟩ ⟨-, h6⟩
  dsimp only at h6 ⊢
  simp only [uncurry,bind_ok]
  refine post_bind (post_true _) fun i2 _ => post_ok.mpr ⟨?_, ?_, fun i hi => ?_, fun q hq => ?_, fun i hi => ?_⟩
  · rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact h1
  · rw [alloc.vec.Vec.set_val_eq]; exact (count_set_false _ _).trans h2
  · rw [alloc.vec.Vec.set_val_eq] at hi; exact h3 i (flag_set_false hi)
  · rw [alloc.vec.Vec.set_val_eq] at hq
    rcases List.mem_or_eq_of_mem_set hq with hq | rfl
    · exact h4 q hq
    · exact ⟨c1, fun v hv => hok v (c2 v hv)⟩
  · rcases h6 i hi with h | rfl
    · exact h5 i h
    · exact .inr hmem

/-! ## A round over the places read late -/

private theorem Sized.seed_steps {W1 : eval.query.world.World} {heap1 : eval.heap.Heap} {ps1 : List Place}
    (Z1 : Sized C ctx nodes c w w₀ S D W1 heap1 ps1 [])
    (hπ : ps1[id.val]? = some π) (hmπ : Late.MadeP w c.ann S π)
    (hb : W1.finished.val[id.val]? = some false) {ns : eval.query.ways.NeedStack}
    (hns : NeedStackSpec.StackRep ns [id.val]) (P : Nat) :
    Sized C ctx nodes c w w₀ S D {W1 with stack := ns} heap1 ps1 [id.val] ∧
    stepsLeft P { W1 with stack := ns } [id.val] = stepsLeft P W1 [] := by
  obtain ⟨rep,asked⟩ := round_seed Z1.rep Z1.asked hπ hmπ.1 hb hns
  have hnw : ∀ j : Nat, W1.waiting.val[j]? ≠ some true := fun j h => by cases Z1.rep.waits j h
  have e0 : stepsLeft P { W1 with stack := ns } [id.val] = stepsLeft P W1 [] := by
    have h1 : headWaits { W1 with stack := ns } [id.val] = 0 := by
      unfold headWaits
      rw [ite_eq_right]
      rintro ⟨j, -, h⟩
      exact hnw j h
    have h2 : headWaits W1 [] = 0 := by
      unfold headWaits
      rw [ite_eq_right]
      rintro ⟨j, h, -⟩
      cases h
    unfold stepsLeft
    rw [h1, h2]
  refine ⟨⟨rep,asked,Z1.wf,Z1.made,Z1.elems,Z1.held.carry rfl rfl rfl rfl List.prefix_rfl,?_,
    Z1.later⟩,e0⟩
  intro i hi
  simp only [List.mem_singleton] at hi
  subst hi
  exact ⟨π,hπ,hmπ⟩

theorem Sized.seed {W1 : eval.query.world.World} {heap1 : eval.heap.Heap} {ps1 : List Place}
    (Z1 : Sized C ctx nodes c w w₀ S D W1 heap1 ps1 [])
    (hπ : ps1[id.val]? = some π) (hmπ : Late.MadeP w c.ann S π)
    (hb : W1.finished.val[id.val]? = some false) {ns : eval.query.ways.NeedStack}
    (hns : NeedStackSpec.StackRep ns [id.val]) (P k M J : Nat) :
    Sized C ctx nodes c w w₀ S D {W1 with stack := ns} heap1 ps1 [id.val] ∧
    spare w₀ c.ann S P k M J {W1 with stack := ns} ps1 [id.val] =
      spare w₀ c.ann S P k M J W1 ps1 [] ∧
    due w₀ c.ann S P k M J {W1 with stack := ns} heap1 ps1 [id.val] =
      due w₀ c.ann S P k M J W1 heap1 ps1 [] := by
  obtain ⟨Z,e0⟩ := Z1.seed_steps hπ hmπ hb hns P
  have e1 : spare w₀ c.ann S P k M J { W1 with stack := ns } ps1 [id.val] =
      spare w₀ c.ann S P k M J W1 ps1 [] := by
    unfold spare
    rw [e0]
    rfl
  have e2 : due w₀ c.ann S P k M J { W1 with stack := ns } heap1 ps1 [id.val] =
      due w₀ c.ann S P k M J W1 heap1 ps1 [] := by
    unfold due
    rw [e1]
    rfl
  exact ⟨Z,e1,e2⟩

theorem Sized.seed_mode {W1 : eval.query.world.World} {heap1 : eval.heap.Heap} {ps1 : List Place}
    (Z1 : Sized C ctx nodes c w w₀ S D W1 heap1 ps1 [])
    (hπ : ps1[id.val]? = some π) (hmπ : Late.MadeP w c.ann S π)
    (hb : W1.finished.val[id.val]? = some false) {ns : eval.query.ways.NeedStack}
    (hns : NeedStackSpec.StackRep ns [id.val]) (P k M e N : Nat) (mode : RetryMode) :
    Sized C ctx nodes c w w₀ S D {W1 with stack := ns} heap1 ps1 [id.val] ∧
    mode.left w₀ c.ann S C e P N k M {W1 with stack := ns} ps1 [id.val] =
      mode.left w₀ c.ann S C e P N k M W1 ps1 [] ∧
    mode.due w₀ c.ann S C e P N k M {W1 with stack := ns} heap1 ps1 [id.val] =
      mode.due w₀ c.ann S C e P N k M W1 heap1 ps1 [] := by
  obtain ⟨Z,e0⟩ := Z1.seed_steps hπ hmπ hb hns P
  have e1 : mode.left w₀ c.ann S C e P N k M { W1 with stack := ns } ps1 [id.val] =
      mode.left w₀ c.ann S C e P N k M W1 ps1 [] := by
    cases mode with
    | uniform => unfold RetryMode.left spare; rw [e0]; rfl
    | perPlace => unfold RetryMode.left weightedSpare; rw [e0]; rfl
  have e2 : mode.due w₀ c.ann S C e P N k M { W1 with stack := ns } heap1 ps1 [id.val] =
      mode.due w₀ c.ann S C e P N k M W1 heap1 ps1 [] := by
    unfold RetryMode.due
    rw [e1]
    rfl
  exact ⟨Z,e1,e2⟩

theorem round_place_size_priced (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t) (Z : Sized C ctx nodes c w w₀ S D wd heap ps [])
    (hπ : ps[id.val]? = some π) (hmπ : Late.MadeP w c.ann S π)
    (mode : RetryMode) :
    Post (eval.query.world.World.round_place Lemma_irEvalQueryWorldRoundBuffer wd heap id ()) fun r =>
      (OnErr r.1 (Full (mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
          wd heap ps [])) ∧
        Fit C ctx wd heap (mode.left w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
          wd ps []) r.2.1 r.2.2.1) ∧
        ∀ u, r.1 = .Ok u → ∃ ps', Sized C ctx nodes c w w₀ S D r.2.1 r.2.2.1 ps' [] ∧
          mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
            r.2.1 r.2.2.1 ps' [] ≤
          mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K) wd heap ps [] := by
  have hstep : ∀ {wd : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {st : List Nat},
      Sized C ctx nodes c w w₀ S D wd heap ps st → _ :=
    fun Z => round_loop_size_priced hS hrep hδ hag hs B hC he ht Z mode
  generalize stepAdds C e c.requestPaths t P N W K = k at *
  generalize metLen W K = M at *
  unfold eval.query.world.World.round_place
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun b hb => ?_
  cases b with
  | true =>
    exact post_ok.mpr ⟨⟨trivial, (Fit.refl Z.held _).mono (Nat.zero_le _)⟩,
      fun _ _ => ⟨ps, Z, Nat.le_refl _⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold eval.query.world.World.round
    have hbig := usize_big
    have hroom := Z.rep.core.placesRoom
    have hid' : id.val < ps.length := (List.getElem?_eq_some_iff.mp hπ).1
    refine post_bind (post_spec (NeedStackSpec.push_spec Z.rep.stack id (by omega))) ?_
    rintro ⟨rstack,ns,⟨⟩⟩ ⟨hrstack,hns⟩
    dsimp only at hrstack hns
    subst rstack
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨Z0,e1,e2⟩ := Z.seed_mode hπ hmπ hb (ns := ns) (by simpa using hns) P k M e N mode
    refine post_mono (hstep Z0) ?_
    rintro ⟨r, W2, heap2,⟨⟩⟩ ⟨⟨g1, g2⟩, g3⟩
    rw [e1] at g2
    rw [e2] at g1 g3
    exact ⟨⟨g1, g2.caps, g2.cells, g2.size, g2.met, g2.globals⟩, fun u hu => by
      obtain ⟨ps', a1, -, a3⟩ := g3 u hu
      exact ⟨ps', a1, a3⟩⟩

/-- **`World::round_places`** -/
theorem round_places_size_priced (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t) (Z : Sized C ctx nodes c w w₀ S D wd heap ps [])
    (mode : RetryMode) :
    Post (eval.query.world.World.round_places Lemma_irEvalQueryWorldRoundBuffer wd heap ()) fun r =>
      (OnErr r.1 (Full (mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
          wd heap ps [])) ∧
        Fit C ctx wd heap (mode.left w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
          wd ps []) r.2.1 r.2.2.1) ∧
        ∀ u, r.1 = .Ok u → ∃ ps', Sized C ctx nodes c w w₀ S D r.2.1 r.2.2.1 ps' [] ∧
          mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
            r.2.1 r.2.2.1 ps' [] ≤
          mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K) wd heap ps [] := by
  have visit := fun {wd heap ps} {id : Usize} {π : Place}
      (Z : Sized C ctx nodes c w w₀ S D wd heap ps []) (atKey : ps[id.val]? = some π)
      (made : Late.MadeP w c.ann S π) => round_place_size_priced hS hrep hδ hag hs B hC he ht Z atKey made mode
  generalize stepAdds C e c.requestPaths t P N W K = k at *
  generalize metLen W K = M at *
  unfold eval.query.world.World.round_places eval.query.world.World.round_places_loop
  refine post_loop (fun x => ∃ ps1, Sized C ctx nodes c w w₀ S D x.1 x.2.1 ps1 [] ∧
    mode.due w₀ c.ann S C e P N k M x.1 x.2.1 ps1 [] ≤ mode.due w₀ c.ann S C e P N k M wd heap ps [] ∧
      Fit C ctx wd heap (mode.left w₀ c.ann S C e P N k M wd ps []) x.1 x.2.1)
    ⟨ps, Z, Nat.le_refl _, (Fit.refl Z.held _).mono (Nat.zero_le _)⟩ ?_
  rintro ⟨W1, heap1,⟨⟩,i⟩ ⟨ps1, Z1, hm1, f1⟩
  dsimp only at Z1 hm1 f1
  unfold eval.query.world.World.round_places_loop.body
  dsimp only
  split
  swap
  · exact post_ok.mpr ⟨⟨trivial, f1⟩, fun _ _ => ⟨ps1, Z1, hm1⟩⟩
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun id hid => ?_
  obtain ⟨π, hπ, hmπ⟩ := Z1.later id.val (List.mem_map_of_mem (List.mem_of_getElem? hid))
  refine post_bind (visit Z1 hπ hmπ) ?_
  rintro ⟨r, W2, heap2,⟨⟩⟩ ⟨⟨g1, g2⟩, g3⟩
  dsimp only at g1 g2 g3 ⊢
  refine post_branch (fun o hr' => ?_) (fun e hr' => ?_) <;> subst hr'
  · obtain ⟨ps2, Z2, a2⟩ := g3 _ rfl
    have hdue := a2.trans hm1
    refine post_bind (post_true _) fun k1 _ => post_ok.mpr ⟨ps2, Z2, hdue, g2.caps, f1.cells.trans g2.cells, ?_,
      f1.met.trans g2.met, g2.globals.trans f1.globals⟩
    unfold RetryMode.due at hdue
    dsimp only
    omega
  · have y1 := g2.size
    refine post_residual (post_ok.mpr ⟨⟨OnErr.mono g1 fun h => h.mono hm1,
      g2.caps, f1.cells.trans g2.cells, ?_, f1.met.trans g2.met, g2.globals.trans f1.globals⟩, fun _ h => by cases h⟩)
    unfold RetryMode.due at hm1
    dsimp only
    omega

/-! ## `ensure_round` -/

/-- What a round leaves behind, also when it opens the next one. -/
structure Left (nodes : List ir.program.Node) (w : Late.World) (w₀ : World) (A : Annotations) (S : Start)
    (wd : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) : Prop where
  places : PlaceTableRep nodes heap wd.table ps
  made : MadeAll w A S wd ps
  elems : ElemsIn nodes w₀ A S wd heap
  later : ∀ i ∈ wd.later.items.val.map (·.val), ∃ ρ, ps[i]? = some ρ ∧ Late.MadeP w A S ρ
  opened : ∀ i ∈ wd.made.val.map (·.val), ∃ ρ, ps[i]? = some ρ ∧ Late.MadeP w A S ρ

theorem stepsLeft_le (wd : eval.query.world.World) : stepsLeft P wd [] ≤ 3 * P := by
  have h : headWaits wd [] = 0 := by
    unfold headWaits
    rw [ite_eq_right]
    rintro ⟨j, h, -⟩
    cases h
  unfold stepsLeft
  omega

/-- What one round adds, when the rules ask for at most `Q` places together. -/
def roundAdds (C : Caps) (e q t P N W K Q : Nat) : Nat :=
  3 * P * stepAdds C e q t P N W K + P * metLen W K + Q * runLen C e P N

theorem spare_le {A : Annotations} {K0 M J : Nat} (wd : eval.query.world.World) (ps : List Place) :
    spare w₀ A S P K0 M J wd ps [] ≤ 3 * P * K0 + P * M + w₀.asks A S * J := by
  unfold spare
  have h1 := Nat.mul_le_mul_right K0 (stepsLeft_le (P := P) wd)
  have h2 := Nat.mul_le_mul_right M (Nat.sub_le P wd.met.entries.val.length)
  have h3 := Nat.mul_le_mul_right J (Nat.sub_le (w₀.asks A S) (asksDone w₀ A S wd ps))
  omega

/-- **`World::ensure_round`** -/
theorem ensure_round_size_priced (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (Z : Sized C ctx nodes c w w₀ S D { wd with changed := false, made := alloc.vec.Vec.new Usize } heap ps [])
    (mode : RetryMode) :
    Post (eval.query.world.World.ensure_round Lemma_irEvalQueryWorldRoundBuffer wd heap ()) fun r =>
      (OnErr r.1 (Full (mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
          wd heap ps [])) ∧
        Fit C ctx wd heap (mode.left w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
          wd ps []) r.2.1 r.2.2.1) ∧
        ∀ b, r.1 = .Ok b → ∃ ps', Left nodes w w₀ c.ann S r.2.1 r.2.2.1 ps' ∧ (b = false →
          mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
            r.2.1 r.2.2.1 ps' [] ≤
          mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K) wd heap ps []) := by
  unfold eval.query.world.World.ensure_round
  refine post_bind (round_places_size_priced hS hrep hδ hag hs B hC he ht Z mode) ?_
  generalize stepAdds C e c.requestPaths t P N W K = k at *
  generalize metLen W K = M at *
  rintro ⟨r, W1, heap1,⟨⟩⟩ ⟨⟨g1, g2⟩, g3⟩
  dsimp only at g1 g2 g3 ⊢
  have g2 : Fit C ctx wd heap (mode.left w₀ c.ann S C e P N k M wd ps []) W1 heap1 := ⟨g2.caps, g2.cells, g2.size, g2.met, g2.globals⟩
  refine post_branch (fun o hr' => ?_) (fun e hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨⟨g1, g2⟩, fun _ h => by cases h⟩)
  obtain ⟨ps1, Z1, hdue⟩ := g3 _ rfl
  have hmade : ∀ i ∈ W1.made.val.map (·.val), W1.finished.val[i]? = some true := fun i hi => by
    obtain ⟨ρ, h, -⟩ := Z1.rep.making.made i hi
    exact (Z1.rep.making.flags i ρ h).mpr (.inr hi)
  have hopen : ∀ i ∈ W1.made.val.map (·.val), ∃ ρ, ps1[i]? = some ρ ∧ Late.MadeP w c.ann S ρ := fun i hi => by
    obtain ⟨ρ, h, -⟩ := Z1.rep.making.made i hi
    exact ⟨ρ, h, Z1.made i ρ h (hmade i hi)⟩
  cases hch : W1.changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact post_ok.mpr ⟨⟨trivial, g2⟩, fun _ _ => ⟨ps1,
      ⟨Z1.rep.core.table, Z1.made, Z1.elems, Z1.later, hopen⟩, fun _ => hdue⟩⟩
  | true =>
  simp only [↓reduceIte]
  refine post_bind (open_round_size Z1.held Z1.elems fun i hi => hmade _ (List.mem_map_of_mem hi)) ?_
  rintro ⟨r2,W2,⟨⟩⟩ ⟨hr2,fin,prev,later,hW2,h1,h2,h3,h4,h5⟩
  dsimp only at hr2 hW2
  subst r2 W2
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_ok.mpr ⟨⟨trivial, ⟨⟨Z1.held.same, Z1.held.prog, Z1.held.records, fun q hq => (h4 q hq).1,
    h2.trans Z1.held.finished, Z1.held.named⟩, g2.cells, g2.size, g2.met, g2.globals⟩⟩, fun b hb => ⟨ps1, ⟨Z1.rep.core.table,
    fun i ρ hi hf => Z1.made i ρ hi (h3 i hf), ⟨?_, fun i r hf hr => Z1.elems.2.1 i r (h3 i hf) hr,
      fun q hq => (h4 q hq).2⟩, fun i hi => ?_, hopen⟩, fun h => by rw [h] at hb; cases hb⟩⟩
  · dsimp only
    rw [h1]
    exact Z1.elems.1
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rcases h5 j hj with h | h
    · exact Z1.later _ (List.mem_map_of_mem h)
    · exact hopen _ (List.mem_map_of_mem h)

/-! ## `ensure` -/

/-- The places of a table are known. -/
theorem places_unique {t : eval.query.table.PlaceTable}
    (h : PlaceTableRep nodes heap t ps) (h' : PlaceTableRep nodes heap t ps') : ps' = ps := by
  rw [← List.forall₂_eq_eq_eq]
  have h1 := h.1
  have h2 := h'.1
  revert h1 h2
  generalize t.places.val = ts
  intro h1 h2
  clear h h'
  induction h1 generalizing ps' with
  | nil => cases h2; exact .nil
  | cons a _ ih => cases h2 with | cons b h => exact .cons (Lists.placeFun b a) (ih h)

/-- **The world between two calls**, with what the sizes need of it: the finished places are made, the
elements of the records are those of made places, and the values of the table are those of made places. -/
structure Rested (C : Caps) (ctx : eval.context.Ctx) (nodes : List ir.program.Node) (c : Ctx) (w : Late.World)
    (w₀ : World) (S : Start) (wd : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) :
    Prop where
  rep : WorldRep nodes c w wd heap ps
  wf : WfHeap nodes heap
  made : MadeAll w c.ann S wd ps
  elems : ElemsIn nodes w₀ c.ann S wd heap
  held : Held C ctx wd heap
  outs : w.cut → ∀ π o, w.out π o → Late.MadeP w c.ann S π
  table : Late.MadeTable w c.ann S

/-- At a changed pass the new table draws only on the previous records
and places opened by this pass. This applies also to the new late reads. -/
theorem Rested.next_pass (R : Rested C ctx nodes c w w₀ S wd heap ps)
    (stage : Stage c w) (cut : w.cut) (next : Next w w')
    (growth : Grown w w' fun ρ => ∃ i ∈ wd'.made.val.map (·.val), ps'[i]? = some ρ)
    (rep : WorldRep nodes c w' wd' heap' ps') (wf : WfHeap nodes heap')
    (left : Left nodes w w₀ c.ann S wd' heap' ps') (cap : Held C ctx wd' heap') :
    Rested C ctx nodes c w' w₀ S wd' heap' ps' ∧
    ∀ i ∈ wd'.later.items.val.map (·.val), ∃ ρ, ps'[i]? = some ρ ∧ Late.MadeP w' c.ann S ρ := by
  have more : ∀ σ, Late.MadeP w c.ann S σ → Late.MadeP w' c.ann S σ :=
    fun _ => grown_made growth next
  have opened : ∀ ρ, (∃ i ∈ wd'.made.val.map (·.val), ps'[i]? = some ρ) → Late.MadeP w c.ann S ρ := by
    rintro ρ ⟨i,hi,hρ⟩
    obtain ⟨σ,pos,made⟩ := left.opened i hi
    cases hρ.symm.trans pos
    exact made
  refine ⟨⟨rep,wf,fun i ρ hi hf => more ρ (left.made i ρ hi hf),left.elems,cap,?_,
    grown_table growth next stage.fam R.table opened⟩,
    fun i hi => (left.later i hi).imp fun ρ h => ⟨h.1,more ρ h.2⟩⟩
  intro _ ρ o out
  rcases growth.out out with old | new
  · exact more ρ (R.outs cut ρ o old)
  · exact more ρ (opened ρ new.1)

/-- What `World::ensure` adds. -/
def ensureLen (C : Caps) (e q t P N W K Q : Nat) : Nat :=
  1 + (1 + P * (4 * (C.insts + C.lists) + 5 + C.elems)) * roundAdds C e q t P N W K Q

/-- `World::id` leaves what a world may still add. -/
private theorem id_nonincreasing
    (f : eval.query.world.World → List Place → Nat)
    (keep : ∀ {wd' ps'}, stepsLeft P wd' [] ≤ stepsLeft P wd [] →
      wd.met.entries.val.length ≤ wd'.met.entries.val.length → ps <+: ps' →
      Keeps wd wd' → f wd' ps' ≤ f wd ps)
    (hW : WorldCore nodes c w wd heap ps)
    (hp : PlaceRep nodes heap pi π) :
    Post (eval.query.world.World.id wd pi) fun r => ∀ ps1, PlaceTableRep nodes heap r.2.table ps1 →
      f r.2 ps1 ≤ f wd ps := by
  refine post_mono (post_and (post_spec (WorldId.world_id_core hW hp)) (id_keeps wd pi)) ?_
  rintro ⟨r, W1⟩ ⟨⟨ps1, added, hpre, hlen, hW1, he, hfi, hwt, -, hask, -, hr⟩, hk⟩ ps2 h2
  dsimp only at hW1 he hfi hwt hk h2 ⊢
  obtain rfl := places_unique hW1.table h2
  refine keep (le_of_eq ?_) (le_of_eq (by rw [he])) hpre hk
  unfold stepsLeft headWaits
  rw [hfi, hwt, count_app_false, count_app_false]
  simp

theorem id_spare {K0 M J : Nat} {A : Annotations} (hW : WorldCore nodes c w wd heap ps)
    (hp : PlaceRep nodes heap pi π) :
    Post (eval.query.world.World.id wd pi) fun r => ∀ ps1, PlaceTableRep nodes heap r.2.table ps1 →
      spare w₀ A S P K0 M J r.2 ps1 [] ≤ spare w₀ A S P K0 M J wd ps [] :=
  id_nonincreasing (P := P) (fun u xs => spare w₀ A S P K0 M J u xs []) spare_keeps hW hp

theorem id_weighted {K0 M e N : Nat} {A : Annotations} (hW : WorldCore nodes c w wd heap ps)
    (hp : PlaceRep nodes heap pi π) :
    Post (eval.query.world.World.id wd pi) fun r => ∀ ps1, PlaceTableRep nodes heap r.2.table ps1 →
      weightedSpare w₀ A S C e P N K0 M r.2 ps1 [] ≤ weightedSpare w₀ A S C e P N K0 M wd ps [] :=
  id_nonincreasing (P := P) (fun u xs => weightedSpare w₀ A S C e P N K0 M u xs []) weightedSpare_keeps hW hp

noncomputable def RetryMode.round (mode : RetryMode) (w₀ : World) (A : Annotations)
    (S : Start) (C : Caps) (e q t P N W K : Nat) : Nat :=
  3 * P * stepAdds C e q t P N W K + P * metLen W K + mode.total w₀ A S C e P N

noncomputable def RetryMode.ensure (mode : RetryMode) (w₀ : World) (A : Annotations)
    (S : Start) (C : Caps) (e q t P N W K : Nat) : Nat :=
  1 + (1 + P * (4 * (C.insts + C.lists) + 5 + C.elems)) * mode.round w₀ A S C e q t P N W K

theorem RetryMode.left_le (mode : RetryMode) {A : Annotations} {e q t : Nat}
    (wd : eval.query.world.World) (ps : List Place) :
    mode.left w₀ A S C e P N (stepAdds C e q t P N W K) (metLen W K) wd ps [] ≤
      mode.round w₀ A S C e q t P N W K := by
  cases mode
  · exact spare_le wd ps
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (stepsLeft_le wd))
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _))) (Nat.sub_le _ _)

theorem RetryMode.id_left (mode : RetryMode) {K0 M e N : Nat} {A : Annotations} (hW : WorldCore nodes c w wd heap ps)
    (hp : PlaceRep nodes heap pi π) :
    Post (eval.query.world.World.id wd pi) fun r => ∀ ps1, PlaceTableRep nodes heap r.2.table ps1 →
      mode.left w₀ A S C e P N K0 M r.2 ps1 [] ≤ mode.left w₀ A S C e P N K0 M wd ps [] :=
  id_nonincreasing (P := P) (fun u xs => mode.left w₀ A S C e P N K0 M u xs []) mode.keeps hW hp

/-- **`World::ensure`** of a made place. -/
theorem ensure_size_priced {n : Nat} (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (hseen : ∀ w' D, Stage c w' → Next w w' → Calm c n w' D → Late.MadeTable w' c.ann S →
      Seen w' w₀ c.ann S)
    (R : Rested C ctx nodes c w w₀ S wd heap ps) (hcalm : Calm c n w (Done wd ps))
    (hp : PlaceRep nodes heap pi π) (hm : Late.MadeP w c.ann S π)
    (mode : RetryMode) :
    Post (eval.query.world.World.ensure wd heap pi) fun r =>
      (OnErr r.1 (Full (held wd heap + mode.ensure w₀ c.ann S C e c.requestPaths t P N W K)) ∧
        Fit C ctx wd heap (mode.ensure w₀ c.ann S C e c.requestPaths t P N W K) r.2.1 r.2.2) ∧
        (¬ w.cut → OnErr r.1 (Full (mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
          wd heap ps [] + 1))) ∧
        ∀ id, r.1 = .Ok id → ∃ w' ps', Stage c w' ∧ Next w w' ∧ Rested C ctx nodes c w' w₀ S r.2.1 r.2.2 ps' ∧
          Calm c n w' (Done r.2.1 ps') ∧ HStep nodes wd heap ps r.2.1 r.2.2 ps' ∧
          ps'[id.val]? = some π ∧ r.2.1.finished.val[id.val]? = some true ∧
          (∀ σ, Late.MadeP w c.ann S σ → Late.MadeP w' c.ann S σ) ∧
          (¬ w.cut → mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
              r.2.1 r.2.2 ps' [] ≤
            mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K) wd heap ps [] + 1) := by
  unfold eval.query.world.World.ensure
  refine post_bind (P := fun r =>
      (OnErr r.1 (Full (held wd heap + mode.ensure w₀ c.ann S C e c.requestPaths t P N W K)) ∧
        Fit C ctx wd heap (mode.ensure w₀ c.ann S C e c.requestPaths t P N W K) r.2.1 r.2.2.1) ∧
        (¬ w.cut → OnErr r.1 (Full (mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
          wd heap ps [] + 1))) ∧
        ∀ id, r.1 = .Ok id → ∃ w' ps', Stage c w' ∧ Next w w' ∧ Rested C ctx nodes c w' w₀ S r.2.1 r.2.2.1 ps' ∧
          Calm c n w' (Done r.2.1 ps') ∧ HStep nodes wd heap ps r.2.1 r.2.2.1 ps' ∧
          ps'[id.val]? = some π ∧ r.2.1.finished.val[id.val]? = some true ∧
          (∀ σ, Late.MadeP w c.ann S σ → Late.MadeP w' c.ann S σ) ∧
          (¬ w.cut → mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
              r.2.1 r.2.2.1 ps' [] ≤
            mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K) wd heap ps [] + 1)) ?_ ?_
  swap
  · rintro ⟨r,t,g,⟨⟩⟩ h
    exact post_ok.mpr h
  unfold eval.query.world.World.try_ensure
  rw [WorldStorage.try_id_eq,Std.bind_assoc]
  have hT : TableIn (ElemsOk nodes w₀ c.ann S heap) wd :=
    ⟨by rw [R.rep.table.2.2.1, R.rep.table.1.length_eq], R.elems⟩
  refine post_bind (post_and (post_spec (world_id_rep R.rep R.wf hp))
    (post_and (eval_query_world_World_id R.held pi) (post_and (id_recs elemsOk_empty hT pi)
      (mode.id_left (C := C) (e := e) (N := N) (K0 := stepAdds C e c.requestPaths t P N W K) (M := metLen W K)
        (w₀ := w₀) (A := c.ann) (S := S) (P := P) R.rep.toWorldCore hp)))) ?_
  rintro ⟨r, W1⟩ ⟨⟨ps1, hW1, hst1, hdone, hr⟩, ⟨e1, z1⟩, hT1, hsp⟩
  dsimp only at hW1 hst1 hdone hr e1 z1 hT1 hsp ⊢
  simp only [uncurry,bind_ok]
  replace hsp := hsp ps1 hW1.table
  have hdue : mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
      W1 heap ps1 [] ≤ mode.due w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
        wd heap ps [] + 1 := by
    have := z1.size
    unfold RetryMode.due
    omega
  have hone : 1 ≤ mode.ensure w₀ c.ann S C e c.requestPaths t P N W K := by unfold RetryMode.ensure; omega
  refine post_branch (fun id hr' => ?_) (fun e hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨⟨OnErr.mono e1 fun h => h.mono (by omega), z1.mono hone⟩,
      fun _ => OnErr.mono e1 fun h => h.mono (by unfold RetryMode.due; omega), fun _ h => by cases h⟩)
  dsimp only at hr
  have hM1 : MadeAll w c.ann S W1 ps1 := fun i ρ hi hf => by
    have h : Done W1 ps1 ρ := ⟨i, hi, hf⟩
    rw [hdone] at h
    obtain ⟨j, h1, h2⟩ := h
    exact R.made j ρ h1 h2
  have R1 : Rested C ctx nodes c w w₀ S W1 heap ps1 :=
    ⟨hW1, R.wf, hM1, hT1.2, z1.caps, R.outs, R.table⟩
  have hC1 : Calm c n w (Done W1 ps1) := by rw [hdone]; exact hcalm
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun b hb => ?_
  cases b with
  | true =>
    simp only [↓reduceIte]
    refine post_ok.mpr ⟨⟨trivial, z1.mono hone⟩, fun _ => trivial, fun id' h => ?_⟩
    cases h
    exact ⟨w, ps1, hS, .refl w, R1, hC1, hst1, hr, hb, fun _ h => h, fun _ => hdue⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine post_bind (post_true _) fun o _ => post_bind (post_true _) fun _ _ => ?_
  have hbig := usize_big
  rw [direct_new_ids,Std.bind_assoc]
  refine post_bind (post_spec idSet_new_spec) fun is his => ?_
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    Lemma_irEvalQueryWorldRecordBuffer.schedule,Std.bind_assoc]
  refine post_bind (post_spec (idSet_insert_spec his id (by simp; omega))) ?_
  rintro ⟨b, is1⟩ ⟨-, his1⟩
  dsimp only at his1 ⊢
  simp only [List.not_mem_nil, ↓reduceIte, List.nil_append] at his1
  set C0 := Done W1 ps1 with hC0
  have hW2 : WorldRep nodes c w { W1 with later := is1 } heap ps1 :=
    { hW1 with
      later := ⟨_, his1, fun i hi => ⟨π, by rw [List.mem_singleton.mp hi]; exact hr, hm.1⟩⟩ }
  unfold eval.query.world.World.try_ensure_loop
  set M := P * (4 * (C.insts + C.lists) + 5 + C.elems) with hMdef
  have hlen : mode.ensure w₀ c.ann S C e c.requestPaths t P N W K =
    1 + (1 + M) * mode.round w₀ c.ann S C e c.requestPaths t P N W K := rfl
  rw [hlen]
  have hround : ∀ {w1 : Late.World} {D : Place → Prop} {wd : eval.query.world.World}
      {heap : eval.heap.Heap} {ps : List Place}, Stage c w1 → Again w1 → Seen w1 w₀ c.ann S →
      Sized C ctx nodes c w1 w₀ S D { wd with changed := false, made := alloc.vec.Vec.new Usize } heap ps [] → _ :=
    fun h1 h2 h3 Z => ensure_round_size_priced h1 hrep hδ h2 h3 B hC he ht Z mode
  have hsl : ∀ wd ps, mode.left w₀ c.ann S C e P N (stepAdds C e c.requestPaths t P N W K) (metLen W K)
      wd ps [] ≤ mode.round w₀ c.ann S C e c.requestPaths t P N W K := fun wd ps => mode.left_le wd ps
  clear hlen hone hsp
  generalize stepAdds C e c.requestPaths t P N W K = K0 at *
  generalize metLen W K = M0 at *
  generalize mode.round w₀ c.ann S C e c.requestPaths t P N W K = k at *
  refine post_loop (fun x => ∃ w1 ps2 m, Stage c w1 ∧ Next w w1 ∧ Rested C ctx nodes c w1 w₀ S x.1 x.2.1 ps2 ∧
      (∀ i ∈ x.1.later.items.val.map (·.val), ∃ ρ, ps2[i]? = some ρ ∧ Late.MadeP w1 c.ann S ρ) ∧
      HStep nodes wd heap ps x.1 x.2.1 ps2 ∧ ps2[id.val]? = some π ∧
      (∀ σ, Late.MadeP w c.ann S σ → Late.MadeP w1 c.ann S σ) ∧ Fit C ctx wd heap (1 + m * k) x.1 x.2.1 ∧
      (¬ w.cut → mode.due w₀ c.ann S C e P N K0 M0 x.1 x.2.1 ps2 [] ≤ mode.due w₀ c.ann S C e P N K0 M0 wd heap ps [] + 1) ∧
      ((x.2.2.2 = false ∧ m ≤ 1 + M ∧ Calm c n w1 (Done x.1 ps2) ∧ x.1.finished.val[id.val]? = some true) ∨
        (x.2.2.2 = true ∧ (w1.cut → m ≤ total (C.insts + C.lists) w1 ps2) ∧ (¬ w1.cut → m = 0) ∧
          Calm c n w1 C0 ∧ (∀ σ, C0 σ → σ ∈ ps2) ∧
          (∀ (i : Nat) (σ : Place), ps2[i]? = some σ → (x.1.finished.val[i]? = some true ↔ C0 σ)) ∧
          id.val ∈ x.1.later.items.val.map (·.val)))) ?_ ?_
  · refine ⟨w, ps1, 0, hS, .refl w, ⟨hW2, R.wf, hM1, hT1.2, z1.caps.carry rfl rfl rfl rfl List.prefix_rfl,
      R.outs, R.table⟩, fun i hi => ?_, ⟨hst1.heap, hst1.wf, hst1.ctx, hst1.kind, hst1.places, hst1.ways,
      hst1.finished⟩, hr, fun _ h => h, ⟨z1.caps.carry rfl rfl rfl rfl List.prefix_rfl, z1.cells,
      z1.size.trans (by omega), z1.met, z1.globals⟩, fun _ => hdue, Or.inr ⟨rfl, fun _ => Nat.zero_le _, fun _ => rfl, hC1,
      fun σ ⟨i, h, _⟩ => List.mem_of_getElem? h, fun i σ hi => ⟨fun h => ⟨i, hi, h⟩, fun ⟨j, hj, h⟩ => ?_⟩, ?_⟩⟩
    · dsimp only at hi
      rw [his1.1, List.mem_singleton] at hi
      exact ⟨π, by rw [hi]; exact hr, hm⟩
    · have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hW1.table.2.1).mp
        (hi.trans hj.symm)
      exact this ▸ h
    · show _ ∈ is1.items.val.map (·.val)
      rw [his1.1]; simp
  rintro ⟨W2, heap2,⟨⟩,more⟩ ⟨w1, ps2, m, hS1, hN, R2, hlat2, hst2, hr2, hmono, f2, hdue2, hcase⟩
  dsimp only at R2 hlat2 hst2 f2 hdue2 hcase ⊢
  unfold eval.query.world.World.try_ensure_loop.body
  rcases hcase with ⟨rfl, hm2, hC2, hf2⟩ | ⟨rfl, hmt, hm0, hC2, hold, hfl, hin⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine post_ok.mpr ⟨⟨trivial, f2.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hm2) _)⟩, fun _ => trivial,
      fun id' h => ?_⟩
    cases h
    exact ⟨w1, ps2, hS1, hN, R2, hC2, hst2, hr2, hf2, hmono, hdue2⟩
  simp only [↓reduceIte]
  have hs1 := hseen w1 C0 hS1 hN hC2 R2.table
  have hmM : m ≤ M := by
    by_cases hcut : w1.cut
    · exact (hmt hcut).trans (total_made hs1 B R2.rep.table.2.1 (R2.outs hcut) (R2.rep.lateElem hcut)
        (below_caps hS1.fam hC2.again hcut (R2.outs hcut) R2.rep.toWorldCore R2.held))
    · rw [hm0 hcut]; exact Nat.zero_le _
  obtain ⟨Q0, hask0⟩ := round_start R2.rep hfl hold
  have Z0 : Sized C ctx nodes c w1 w₀ S C0 { W2 with changed := false, made := alloc.vec.Vec.new Usize }
      heap2 ps2 [] :=
    ⟨Q0, hask0, R2.wf, R2.made, R2.elems, R2.held.carry rfl rfl rfl rfl List.prefix_rfl,
      fun i hi => (by cases hi), hlat2⟩
  refine post_bind (post_and (post_spec (ensure_round_spec hS1 hrep hδ R2.rep hC2 hfl hold R2.wf))
    (hround hS1 hC2.again hs1 Z0)) ?_
  rintro ⟨r2, W3, heap3,⟨⟩⟩ ⟨hr3, ⟨e3, z3⟩, hleft⟩
  dsimp only at hr3 e3 z3 hleft ⊢
  have hle : m * k + k ≤ (1 + M) * k := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have y2 := f2.size
  have hsl2 := hsl W2 ps2
  have z3 := z3.mono hsl2
  have f3 : Fit C ctx wd heap (1 + (m + 1) * k) W3 heap3 := by
    refine (f2.trans z3).mono ?_
    rw [Nat.succ_mul]; omega
  refine post_branch (fun more' hr' => ?_) (fun e hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨⟨OnErr.mono e3 fun h => h.mono (by unfold RetryMode.due; omega),
      f3.mono (by rw [Nat.succ_mul]; omega)⟩, fun hc => OnErr.mono e3 fun h => h.mono (hdue2 hc),
      fun _ h => by cases h⟩)
  obtain ⟨w2, ps3, hS2, hN2, hW3, hst3, hlat, hno, hyes⟩ := hr3
  have hr3 := QueryWays.pre_get hst3.places hr2
  obtain ⟨ps', L3, hdue3⟩ := hleft _ rfl
  obtain rfl := places_unique hW3.table L3.places
  cases more' with
  | false =>
    obtain ⟨rfl, hC3, hall⟩ := hno rfl
    exact post_ok.mpr ⟨w2, ps', m + 1, hS2, hN, ⟨hW3, hst3.wf, L3.made, L3.elems, z3.caps, R2.outs, R2.table⟩,
      L3.later, hst2.trans hst3, hr3, hmono, f3, fun hc => (hdue3 rfl).trans (hdue2 hc), Or.inl ⟨rfl, by omega, hC3, hall _ (hlat _ hin)⟩⟩
  | true =>
    obtain ⟨hcut, hC3, hold3, hfl3, htot, G⟩ := hyes rfl
    have htot := htot _ _ (below_caps hS1.fam hC2.again hcut (R2.outs hcut) R2.rep.toWorldCore R2.held)
    have hgm : ∀ σ, Late.MadeP w1 c.ann S σ → Late.MadeP w2 c.ann S σ := fun _ => grown_made G hN2
    obtain ⟨rest,later⟩ := R2.next_pass hS1 hcut hN2 G hW3 hst3.wf L3 z3.caps
    refine post_ok.mpr ⟨w2, ps', m + 1, hS2, hN.trans hN2, rest, later,
      hst2.trans hst3, hr3, fun σ h => hgm σ (hmono σ h), f3, fun hc => ?_, Or.inr ⟨rfl, fun _ => ?_,
      fun h => absurd (hN2.2.1 hcut) h, hC3, hold3, hfl3, hlat _ hin⟩⟩
    · cases hN.1 hc
      exact absurd hcut hc
    · have := hmt hcut
      omega

/-! Uniform specializations preserve the existing bounds and callers. -/

theorem round_place_size (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t) (Z : Sized C ctx nodes c w w₀ S D wd heap ps [])
    (hπ : ps[id.val]? = some π) (hmπ : Late.MadeP w c.ann S π) :
    Post (eval.query.world.World.round_place Lemma_irEvalQueryWorldRoundBuffer wd heap id ()) fun r =>
      (OnErr r.1 (Full (due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
          wd heap ps [])) ∧
        Fit C ctx wd heap (spare w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
          wd ps []) r.2.1 r.2.2.1) ∧
        ∀ u, r.1 = .Ok u → ∃ ps', Sized C ctx nodes c w w₀ S D r.2.1 r.2.2.1 ps' [] ∧
          due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
            r.2.1 r.2.2.1 ps' [] ≤
          due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N) wd heap ps [] :=
  round_place_size_priced hS hrep hδ hag hs B hC he ht Z hπ hmπ .uniform

theorem round_places_size (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t) (Z : Sized C ctx nodes c w w₀ S D wd heap ps []) :
    Post (eval.query.world.World.round_places Lemma_irEvalQueryWorldRoundBuffer wd heap ()) fun r =>
      (OnErr r.1 (Full (due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
          wd heap ps [])) ∧
        Fit C ctx wd heap (spare w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
          wd ps []) r.2.1 r.2.2.1) ∧
        ∀ u, r.1 = .Ok u → ∃ ps', Sized C ctx nodes c w w₀ S D r.2.1 r.2.2.1 ps' [] ∧
          due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
            r.2.1 r.2.2.1 ps' [] ≤
          due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N) wd heap ps [] :=
  round_places_size_priced hS hrep hδ hag hs B hC he ht Z .uniform

theorem ensure_round_size (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    (hs : Seen w w₀ c.ann S) (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (Z : Sized C ctx nodes c w w₀ S D { wd with changed := false, made := alloc.vec.Vec.new Usize } heap ps []) :
    Post (eval.query.world.World.ensure_round Lemma_irEvalQueryWorldRoundBuffer wd heap ()) fun r =>
      (OnErr r.1 (Full (due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
          wd heap ps [])) ∧
        Fit C ctx wd heap (spare w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
          wd ps []) r.2.1 r.2.2.1) ∧
        ∀ b, r.1 = .Ok b → ∃ ps', Left nodes w w₀ c.ann S r.2.1 r.2.2.1 ps' ∧ (b = false →
          due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
            r.2.1 r.2.2.1 ps' [] ≤
          due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N) wd heap ps []) :=
  ensure_round_size_priced hS hrep hδ hag hs B hC he ht Z .uniform

theorem ensure_size {n : Nat} (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust)
    (B : Bounds w₀ c.ann S P I N W L K) (hC : CapsOf C P I (w₀.forms c.ann S) L (w₀.elems c.ann S)) {e t : Nat}
    (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t)
    (hseen : ∀ w' D, Stage c w' → Next w w' → Calm c n w' D → Late.MadeTable w' c.ann S →
      Seen w' w₀ c.ann S)
    (R : Rested C ctx nodes c w w₀ S wd heap ps) (hcalm : Calm c n w (Done wd ps))
    (hp : PlaceRep nodes heap pi π) (hm : Late.MadeP w c.ann S π) :
    Post (eval.query.world.World.ensure wd heap pi) fun r =>
      (OnErr r.1 (Full (held wd heap + ensureLen C e c.requestPaths t P N W K (w₀.asks c.ann S))) ∧
        Fit C ctx wd heap (ensureLen C e c.requestPaths t P N W K (w₀.asks c.ann S)) r.2.1 r.2.2) ∧
        (¬ w.cut → OnErr r.1 (Full (due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
          wd heap ps [] + 1))) ∧
        ∀ id, r.1 = .Ok id → ∃ w' ps', Stage c w' ∧ Next w w' ∧ Rested C ctx nodes c w' w₀ S r.2.1 r.2.2 ps' ∧
          Calm c n w' (Done r.2.1 ps') ∧ HStep nodes wd heap ps r.2.1 r.2.2 ps' ∧
          ps'[id.val]? = some π ∧ r.2.1.finished.val[id.val]? = some true ∧
          (∀ σ, Late.MadeP w c.ann S σ → Late.MadeP w' c.ann S σ) ∧
          (¬ w.cut → due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N)
              r.2.1 r.2.2 ps' [] ≤
            due w₀ c.ann S P (stepAdds C e c.requestPaths t P N W K) (metLen W K) (runLen C e P N) wd heap ps [] + 1) :=
  ensure_size_priced hS hrep hδ B hC he ht hseen R hcalm hp hm .uniform

end Lemma.Size
