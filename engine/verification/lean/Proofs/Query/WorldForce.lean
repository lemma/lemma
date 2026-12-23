module

public import Proofs.Query.ComputeDefs
public import Proofs.Query.WalkDirect
public import Proofs.Query.RustOutcome
public import Proofs.Apply.Cells
public import Proofs.Steps.StepBinder
public import Proofs.CommonRust

/-! **The elements of a list that may be present** (`world.rs`): what forcing each of them may give
(`force_rep`, `by_elements`), after every pending one has its record (`elements_known`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.QueryDepthW.Family
open Lemma.Ir.RecordJoin Lemma.Ir.Record
open plan.occurrences.Direct.Insts

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {R E : Place → ARec} {id : Usize} {π : Place}
  {pi : eval.outcome.Place} {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-! ## Small functions -/

theorem exprRep_binder_inv {i : Nat} {x : Expr} {u : Usize} (hx : ExprRep nodes i x)
    (hn : nodes[i]? = some (.Binder u)) : ∃ k, x = .binder k ∧ NatRep u k := by
  cases hx <;> simp_all

theorem exprRep_binder_node {i k : Nat} (hx : ExprRep nodes i (.binder k)) :
    ∃ u, nodes[i]? = some (.Binder u) ∧ NatRep u k := by
  cases hx
  exact ⟨_, ‹_›, ‹_›⟩

/-- **`is_element`**: whether the place is an element binder (`Place.IsElement`). -/
theorem is_element_spec {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {p : eval.outcome.Place}
    {π : Place} (hN : ctx.program.exprs.nodes.val = nodes) (hw : WfHeap nodes heap)
    (hp : PlaceRep nodes heap p π) :
    eval.query.astep.is_element ctx heap p ⦃ b => (b = true ↔ π.IsElement) ⦄ := by
  obtain ⟨hf, hx⟩ := hp
  obtain ⟨n, hn⟩ := Lemma.Link.ExprRep.node hx
  unfold eval.query.astep.is_element
  rw [s1_node_index ctx p n (hN ▸ hn), bind_ok]
  have hnot : (∀ u, n ≠ .Binder u) → ¬ π.IsElement := by
    rintro hne ⟨k, hk, -⟩
    rw [hk] at hx
    obtain ⟨u, hu, -⟩ := exprRep_binder_node hx
    rw [hu] at hn
    cases hn
    exact hne u rfl
  cases n with
  | Binder u =>
    obtain ⟨k, hk, hku⟩ := exprRep_binder_inv hx hn
    obtain ⟨r, run, bound⟩ := spec_imp_exists
      (s1_frame_binding_loop hw.2.1 p.frame.val hf p.frame 0#usize u rfl (by simp))
    simp only [show (0#usize : Usize).val = 0 from rfl,Nat.sub_zero] at bound
    simp only [eval.cells.frame_binding, run, bind_ok]
    have hu : u.val = k := hku.1
    cases atK : π.frame.bound[u.val]? with
    | none =>
      simp only [atK] at bound
      subst bound
      simp [spec_ok,Place.IsElement,hk,Frame.positions,← hu,List.getElem?_map,atK]
    | some x =>
      simp only [atK] at bound
      obtain ⟨b,rfl,_,pos⟩ := bound
      simp only [spec_ok,Place.IsElement,hk,Frame.positions,Expr.binder.injEq,exists_eq_left',
        ← hu,List.getElem?_map,atK,Option.map_some,Option.some.injEq,decide_eq_true_eq]
      rw [← pos.1]
      constructor
      · intro h; rw [h]; rfl
      · intro h0; exact usize_ext (by simpa using h0)
  | _ =>
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact hnot (fun u h => (nomatch h))

/-- **`pending_place`**: the place of a pending thunk, none for a ready one. -/
theorem pending_place_spec {heap : eval.heap.Heap} {t : Usize} {τ : Thunk}
    (ht : ThunkRep nodes heap t.val τ) :
    eval.query.world.pending_place heap t ⦃ o => (∀ v, τ = .ready v → o = none) ∧
      ∀ x Ψ, τ = .pending x Ψ → ∃ p, o = some p ∧ PlaceRep nodes heap p ⟨Ψ, x⟩ ⦄ := by
  unfold eval.query.world.pending_place
  cases ht with
  | ready hc hv =>
    rw [given_index_cell heap t _ hc, bind_ok, spec_ok]
    exact ⟨fun _ _ => rfl, fun _ _ h => (nomatch h)⟩
  | pending hc he hf =>
    rw [given_index_cell heap t _ hc, bind_ok, spec_ok]
    refine ⟨fun _ h => (nomatch h), fun x Ψ h => ?_⟩
    cases h
    exact ⟨_, rfl, hf, he⟩

/-- `eqvV` decides the equality of the ids of values. -/
theorem eqvV_iff {heap : eval.heap.Heap} (hw : WfHeap nodes heap) :
    ∀ (i j : Usize) (x y : Value), ValueRep nodes heap i.val x → ValueRep nodes heap j.val y →
      (eqvV x y = true ↔ i = j) := by
  intro i j x y hx hy
  simp only [eqvV, decide_eq_true_eq]
  constructor
  · rintro rfl
    exact usize_ext (valueRep_inj hw _ _ _ hx hy)
  · rintro rfl
    exact valueRep_fun' _ _ _ hx hy

/-- The rep `Top(Parts::empty())` stands for `topR`. -/
theorem top_empty_rep {heap : eval.heap.Heap} {p : eval.query.table.Parts}
    (hp : PartsRep nodes heap p AParts.empty) : RepRep nodes heap (.Top p) topR := hp

/-- **`Rep::join`** of a rep that stands for `A` but for the order of its parts. -/
theorem RepOf.join (hw : WfHeap nodes heap) (hfit : Fit heap 64) {a b : eval.query.table.Rep}
    {A B : ARep} (ha : RepOf nodes heap a A) (hb : RepRep nodes heap b B) :
    eval.query.table.Rep.join a b ⦃ r => RepOf nodes heap r (ARep.join eqvV A B) ⦄ := by
  obtain ⟨C, hC, hCA⟩ := ha
  have h1 := repRep_size hC
  have h2 := repRep_size hb
  have h3 := usize_big
  unfold Fit at hfit
  refine spec_mono (rep_join_spec eqvV (eqvV_iff hw) hC hb (by omega)) ?_
  rintro r ⟨D, hD, hDs⟩
  exact ⟨D, hD, hDs.trans' (hCA.join' eqvV (ARep.Same.refl _))⟩

/-- The join with `Top` of no parts. -/
theorem RepOf.join_top (hw : WfHeap nodes heap) (hfit : Fit heap 64) {a : eval.query.table.Rep}
    {A : ARep} (ha : RepOf nodes heap a A) {p : eval.query.table.Parts}
    (hp : PartsRep nodes heap p AParts.empty) :
    eval.query.table.Rep.join a (.Top p) ⦃ r => RepOf nodes heap r (ARep.join eqvV A topR) ⦄ :=
  ha.join hw hfit (top_empty_rep hp)

/-- The place of a pending element of a list that a place which is no leaf needs is below it. -/
theorem below_elem {w : Late.World} {A : Annotations} (H : Late.RankedWorld w A) {lp : Place}
    (hnl : ¬ LeafW w π) (hl : Late.GoodP w A lp ∧ μ w A lp < μ w A π)
    (hW : Late.Within w A π lp) {e : Expr} {Ψ : Frame} (ht : w.Tight lp) (h : Late.ElemFrom w lp (.pending e Ψ)) : Below w A π ⟨Ψ, e⟩ := by
  obtain ⟨h1, h2⟩ := H.elem hl.1 h
  replace h2 := h2 ht
  exact below_of_mu hnl ⟨h1, h2.trans_lt hl.2⟩ (hW.trans (Late.within_elem H hl.1 h))

/-! ## `force_rep` -/

theorem ofOutcome_eq (v : Value) : ARep.ofOutcome (.val v) = RecordJoin.ofOutcome (.val v) := by
  unfold ARep.ofOutcome RecordJoin.ofOutcome
  by_cases hr : v.Rigid
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    cases v <;> simp [partsOf, Value.IsListLike, Value.asList?]

/-- What `force_rep` gives for a thunk: what forcing it may give, and its place, whose record is
exact. -/
def ForceOk (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : Late.World) (R : Place → ARec)
    (τ : Thunk) (t : eval.query.table.Rep × Option eval.outcome.Place) : Prop :=
  RepRep nodes heap t.1 (forceRep R τ) ∧
    match τ with
    | .ready _ => t.2 = none
    | .pending e Ψ => ∃ p, t.2 = some p ∧ PlaceRep nodes heap p ⟨Ψ, e⟩ ∧
        Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)

/-- **`World::force_rep`**. -/
theorem force_rep_spec (A : At nodes c w R E id.val π pi W heap ps) {t : Usize} {τ : Thunk}
    (ht : ThunkRep nodes heap t.val τ)
    (hb : ∀ e Ψ, τ = .pending e Ψ → Below w c.ann π ⟨Ψ, e⟩) :
    eval.query.world.World.force_rep Lemma_irEvalQueryWorldRecordBuffer directIds W heap t () ⦃ r =>
      r.2.2.1 = heap ∧
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun x _ =>
        ForceOk nodes heap w R τ x ⦄ := by
  unfold eval.query.world.World.force_rep
  cases ht with
  | ready hc hv =>
    rw [given_index_cell heap t _ hc, bind_ok]
    simp only
    obtain ⟨r,eq,hr⟩ := spec_imp_exists (rep_of_outcome_spec A.known.wf (.val hv))
    have he := direct_copy_result (call := eval.query.table.Rep.try_of_outcome directIds heap _ ()) eq
    simp only [he,bind_ok,uncurry,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
    refine (spec_ok _).mpr ⟨rfl, A.ok ⟨?_, rfl⟩⟩
    simp only [forceRep]
    rw [← ofOutcome_eq]
    exact hr
  | @pending i e f x Ψ hc he hf =>
    rw [given_index_cell heap t _ hc, bind_ok]
    simp only
    have hp : PlaceRep nodes heap { frame := f, expr := e } ⟨Ψ, x⟩ := ⟨hf, he⟩
    simp only [WorldStorage.try_recall_eq,Std.bind_assoc,uncurry,bind_ok]
    refine spec_bind (recall_spec A hp (hb x Ψ rfl)) ?_
    rintro ⟨r, W1⟩ hr
    cases r with
    | Err h =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      exact ⟨trivial, hr.err⟩
    | Ok r =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      obtain ⟨ps1, n, M, K, h1, h2⟩ := hr
      exact ⟨trivial, ps1, n, M, K, h1.1, _, rfl, hp, h2.1⟩

/-! ## `elements_known` -/

/-- Places needed first: the first of them in the result, the others wanted. -/
theorem post_need {W1 : eval.query.world.World} {heap1 : eval.heap.Heap} {ps1 : List Place} {n : Nat}
    {id : Nat} (M : Move nodes c w id W heap ps W1 heap1 ps1 n) {q : eval.outcome.Place}
    {v : alloc.vec.Vec eval.outcome.Place} (hlen : v.val.length + 1 ≤ Usize.max)
    (hnd : (q :: v.val).Nodup)
    (hneed : ∀ x ∈ q :: v.val, NeedOf nodes c w W1 heap1 ps1 π x)
    (hasked : ∀ a : alloc.vec.Vec eval.outcome.Place, W1.asked.val[id]? = some a →
      a.val.Nodup ∧ ∀ p ∈ a.val, Finished nodes W1 heap1 ps1 p ∨ p ∈ q :: v.val) {T : Type}
    {Q : T → List Place → Prop} :
    Post nodes c w R E id π W heap ps (.Err (.Need q)) { W1 with wanted := v } heap1 Q :=
  ⟨ps1, n, ⟨{ M.step with core := { M.step.core with } }, M.finished, M.records, M.asked, M.laterIn, M.grown⟩, hlen, hnd,
    hneed, hasked⟩

/-- The places after the first of some. -/
theorem rest_ok {v : alloc.vec.Vec eval.outcome.Place} {q : eval.outcome.Place}
    {l : List eval.outcome.Place} (h : v.val = q :: l) :
    ∃ s, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice eval.outcome.Place) v
        { start := 1#usize } = ok s ∧
      ∃ r, alloc.slice.Slice.to_vec eval.outcome.Place.Insts.CoreCloneClone s = ok r ∧
        r.val = l := by
  refine ⟨Slice.drop v.slice 1#usize, ?_, ?_⟩
  · simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    split
    · rfl
    · rename_i hb
      exfalso
      apply hb
      show (1#usize).val ≤ v.val.length
      simp [h]
  · obtain ⟨r, hr, hrv⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec
      eval.outcome.Place.Insts.CoreCloneClone (Slice.drop v.slice 1#usize) (fun x _ => rfl))
    refine ⟨r, hr, ?_⟩
    have := congrArg Slice.val hrv
    show r.slice.val = _
    rw [← this]
    have hd : (Slice.drop v.slice 1#usize).val = v.val.drop 1 := by simp [Slice.drop, alloc.vec.Vec.val]
    rw [hd]
    rw [h]; rfl

/-- **`World::elements_known`**: the world with the pending elements of a list in its table, or
those that are not finished as the places needed first. -/
theorem elements_known_spec (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 64)
    {s : eval.query.table.IdSet} {D : Thunk → Prop} (hs : ThunksOf nodes heap s D)
    (hb : ∀ e Ψ, D (.pending e Ψ) → Below w c.ann π ⟨Ψ, e⟩) :
    eval.query.world.World.elements_known Lemma_irEvalQueryWorldRunBuffer W heap s () ⦃ r =>
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ _ => True ⦄ := by
  have hslen := hs.length
  obtain ⟨xs, hxs, hxt, hxE⟩ := hs
  have hbig := usize_big
  unfold Fit at hfit
  unfold eval.query.world.World.elements_known eval.query.world.World.elements_known_loop
  apply loop.spec_decr_nat
    (measure := fun x => s.items.val.length - x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val)
    (inv := fun x => ∃ (W1 : eval.query.world.World) (miss : alloc.vec.Vec eval.outcome.Place)
      (i : Usize) (ps1 : List Place) (n : Nat),
      x = (W1.ctx.program, W1.ctx.annotations, W1.ctx.tables, W1.ctx.request, W1.kind, W1.table,
        W1.finished, W1.waiting, W1.prev, W1.changed, W1.later, W1.made, W1.asked, W1.wanted, W1.runs,
        W1.gives, W1.stack, W1.paths, W1.named, W1.met, W1.ways, W1.walk_index, W1.walks, W1.globals,
        W1.global_sets, (), miss, i) ∧ i.val ≤ s.items.val.length ∧ miss.val.length ≤ i.val ∧
      Move nodes c w id.val W heap ps W1 heap ps1 n ∧ Known nodes c w R E id.val W1 heap ps1 ∧
      (∀ q ∈ miss.val, NeedOf nodes c w W1 heap ps1 π q) ∧ miss.val.Nodup ∧
      ∀ q ∈ miss.val, ∃ (j : Nat) (x : Usize) (e : _) (Ψ : _), j < i.val ∧ s.items.val[j]? = some x ∧
        ThunkRep nodes heap x.val (.pending e Ψ) ∧ PlaceRep nodes heap q ⟨Ψ, e⟩)
  · rintro x ⟨W1, miss, i, ps1, n, rfl, hi, hml, M, K, hneed, hmn, hfrom⟩
    have A1 := A.next M K
    unfold eval.query.world.World.elements_known_loop.body
    dsimp only
    by_cases hlt : i < alloc.vec.Vec.len s.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < s.items.val.length := by simpa using hlt
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨i5, hi5, hi5v⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
        (by simp; omega))
      have hmem : s.items.val[i.val].val ∈ xs := by
        rw [← hxs.1]
        exact List.mem_map.mpr ⟨_, List.getElem_mem hlt', rfl⟩
      obtain ⟨τ, hτ⟩ := hxt _ hmem
      refine spec_bind (pending_place_spec hτ) ?_
      rintro o ⟨ho1, ho2⟩
      cases τ with
      | ready v =>
        rw [ho1 v rfl]
        simp only [hi5, bind_ok, spec_ok]
        refine ⟨⟨W1, miss, i5, ps1, n, rfl, by simp at hi5v; omega, by simp at hi5v; omega, M, K,
          hneed, hmn, fun q hq => (hfrom q hq).imp fun j => Exists.imp fun _ => Exists.imp fun _ =>
            Exists.imp fun _ h => ⟨by simp at hi5v; omega, h.2⟩⟩, by simp at hi5v; omega⟩
      | pending e Ψ =>
        obtain ⟨p, rfl, hp⟩ := ho2 e Ψ rfl
        have hbel := hb e Ψ ((hxE _).mpr ⟨_, hmem, hτ⟩)
        simp only
        simp only [Lemma_irPlanTypingSlot.store, WorldStorage.try_rule_eq,
          Std.bind_assoc,uncurry,bind_ok]
        refine spec_bind (rule_id_spec A1 hp) ?_
        rintro ⟨r, W2⟩ hr
        cases r with
        | Err h =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
          exact hr.err.after M
        | Ok j =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          obtain ⟨ps2, m, M2, K2, hj⟩ := hr
          dsimp only at M2 K2 hj
          have hjl : j.val < W2.finished.val.length := by
            rw [K2.core.finishedLen]; exact (List.getElem?_eq_some_iff.mp hj).1
          obtain ⟨b, hb1⟩ : ∃ b, W2.finished.val[j.val]? = some b :=
            ⟨_, List.getElem?_eq_getElem hjl⟩
          rw [vec_index_ok hb1, bind_ok]
          have hneed2 : ∀ q ∈ miss.val, NeedOf nodes c w W2 heap ps2 π q := fun q hq =>
            (hneed q hq).move K.core M2
          cases b with
          | true =>
            simp only [↓reduceIte, hi5, bind_ok, spec_ok]
            exact ⟨⟨W2, miss, i5, ps2, n + m, rfl, by simp at hi5v; omega, by simp at hi5v; omega,
              M.trans M2, K2, hneed2, hmn, fun q hq => (hfrom q hq).imp fun j => Exists.imp fun _ =>
                Exists.imp fun _ => Exists.imp fun _ h => ⟨by simp at hi5v; omega, h.2⟩⟩,
              by simp at hi5v; omega⟩
          | false =>
            obtain ⟨m1, hm1, hm1v⟩ := spec_imp_exists (alloc.vec.Vec.push_spec miss p (by omega))
            simp only [Bool.false_eq_true, ↓reduceIte, hm1, eval.query.astep.lists.allocated, hi5, bind_ok, spec_ok]
            refine ⟨⟨W2, m1, i5, ps2, n + m, rfl, by simp at hi5v; omega, by
              rw [hm1v]; simp at hi5v ⊢; omega, M.trans M2, K2, fun q hq => ?_, ?_, fun q hq => ?_⟩, by
              simp at hi5v; omega⟩
            rotate_left
            · rw [hm1v]
              refine List.nodup_append.mpr ⟨hmn, List.nodup_singleton _, ?_⟩
              rintro a ha b hb rfl
              rw [List.mem_singleton] at hb
              subst hb
              obtain ⟨k, x, e', Ψ', hk, hx, ht, hp'⟩ := hfrom _ ha
              cases Lists.placeFun hp hp'
              have he := A.known.wf.2.2.2.2.1 _ _ _ ht hτ
              have hki := (hxs.2.1.getElem?_inj (i := k) (j := i.val)
                (by rw [← hxs.1, List.length_map]; omega)).mp (by
                  rw [← hxs.1, List.getElem?_map, List.getElem?_map, hx, List.getElem?_eq_getElem hlt']
                  simp [he])
              omega
            · rw [hm1v] at hq
              rcases List.mem_append.mp hq with hq | hq
              · exact (hfrom q hq).imp fun j => Exists.imp fun _ => Exists.imp fun _ =>
                  Exists.imp fun _ h => ⟨by simp at hi5v; omega, h.2⟩
              · rw [List.mem_singleton] at hq
                subst hq
                exact ⟨i.val, _, e, Ψ, by simp at hi5v; omega, List.getElem?_eq_getElem hlt', hτ, hp⟩
            rw [hm1v] at hq
            rcases List.mem_append.mp hq with hq | hq
            · exact hneed2 q hq
            · rw [List.mem_singleton] at hq
              subst hq
              refine ⟨_, hp, hbel.1, hbel.2.1, fun k hk => ?_, hbel.2.2⟩
              rw [(K2.core.table.2.1.getElem?_inj (List.getElem?_eq_some_iff.mp hj).1).mp
                (hj.trans hk.symm)] at hb1
              exact hb1
    · simp only [hlt, ↓reduceIte]
      cases hm : miss.val with
      | nil =>
        have he : alloc.vec.Vec.is_empty miss = ok true := by simp [alloc.vec.Vec.is_empty, hm]
        rw [he, bind_ok]
        simp only [↓reduceIte, spec_ok]
        exact ⟨ps1, n, M, K, trivial⟩
      | cons q l =>
        have he : alloc.vec.Vec.is_empty miss = ok false := by simp [alloc.vec.Vec.is_empty, hm]
        rw [he, bind_ok]
        obtain ⟨sl, hsl, v, hv, hvl⟩ := rest_ok hm
        rw [vec_index_ok (u := 0#usize) (x := q) (by simp [hm])]
        simp only [Bool.false_eq_true, ↓reduceIte, hsl, hv, bind_ok, spec_ok,uncurry,
          Lemma_irEvalQueryWorldRunBuffer.snapshot,
          eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
        have hlv : miss.val.length = v.val.length + 1 := by rw [hm, hvl]; rfl
        refine post_need (W1 := W1) M (by omega) (by rw [hvl, ← hm]; exact hmn) (fun x hx => hneed x ?_) fun a ha =>
          ⟨(K.asked a ha).1, fun p hp => Or.inl ((K.asked a ha).2 p hp)⟩
        rw [hm, ← hvl]
        exact hx
  · exact ⟨W, _, _, ps, 0, rfl, by simp, by simp [alloc.vec.Vec.new], A.refl, A.known, by
      simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new]⟩

/-! ## `by_elements` -/

/-- A set of the thunks of a list. -/
theorem thunksOf_list {s : eval.query.table.IdSet} {xs : List Nat} {ts : List Thunk}
    (hs : IdSetRep s xs) (hts : List.Forall₂ (fun i t => ThunkRep nodes heap i t) xs ts) :
    ThunksOf nodes heap s (· ∈ ts) := by
  refine ⟨xs, hs, fun x hx => ?_, fun t => ?_⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨t, -, h⟩ := Lemma.Ir.forall₂_getElem? hts hk
    exact ⟨t, h⟩
  · constructor
    · intro ht
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ht
      obtain ⟨x, hx, h⟩ := Lemma.Link.forall₂_getElem?' hts hk
      exact ⟨x, List.mem_of_getElem? hx, h⟩
    · rintro ⟨x, hx, h⟩
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      obtain ⟨t', ht', h'⟩ := Lemma.Ir.forall₂_getElem? hts hk
      rw [Lists.thunkFun h _ h']
      exact List.mem_of_getElem? ht'

/-- **`World::late_rep`**: what forcing a thunk may give, for a pending one as the round before
found. -/
theorem late_rep_spec (A : At nodes c w R E id.val π pi W heap ps) (hc : w.cut) {t : Usize}
    {τ : Thunk} (ht : ThunkRep nodes heap t.val τ)
    (hg : ∀ e Ψ, τ = .pending e Ψ → Near w c.ann π ⟨Ψ, e⟩) :
    eval.query.world.World.late_rep Lemma_irEvalQueryWorldRecordBuffer directIds W heap t () ⦃ r =>
      r.2.2.1 = heap ∧
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun x _ =>
        RepRep nodes heap x (forceRep E τ) ⦄ := by
  unfold eval.query.world.World.late_rep
  cases ht with
  | ready hc' hv =>
    rw [given_index_cell heap t _ hc', bind_ok]
    simp only
    obtain ⟨r,eq,hr⟩ := spec_imp_exists (rep_of_outcome_spec A.known.wf (.val hv))
    have he := direct_copy_result (call := eval.query.table.Rep.try_of_outcome directIds heap _ ()) eq
    simp only [he,bind_ok,uncurry,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
    refine (spec_ok _).mpr ⟨rfl, A.ok ?_⟩
    simp only [forceRep]
    rw [← ofOutcome_eq]
    exact hr
  | @pending i e f x Ψ hc' he hf =>
    rw [given_index_cell heap t _ hc', bind_ok]
    simp only
    have hp : PlaceRep nodes heap { frame := f, expr := e } ⟨Ψ, x⟩ := ⟨hf, he⟩
    simp only [WorldStorage.try_late_eq,Std.bind_assoc,uncurry,bind_ok]
    refine spec_bind (late_spec A hc hp (hg _ _ rfl)) ?_
    rintro ⟨r, W1⟩ hr
    cases r with
    | Err h =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
      exact ⟨trivial, hr.err⟩
    | Ok r =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      obtain ⟨ps1, n, M, K, h1, -⟩ := hr
      exact ⟨trivial, ps1, n, M, K, h1.1.1⟩

/-- **`World::late_outcomes`**: the rep joined with what forcing each of some thunks may give, as the
round before found. -/
theorem late_outcomes_spec (A : At nodes c w R E id.val π pi W heap ps) (hc : w.cut)
    (hfit : Fit heap 16) {s : eval.query.table.IdSet} {xs : List Nat} {els : List Thunk}
    (hts : IdSetRep s xs) (htf : List.Forall₂ (fun i t => ThunkRep nodes heap i t) xs els)
    (hg : ∀ e Ψ, Thunk.pending e Ψ ∈ els → Near w c.ann π ⟨Ψ, e⟩)
    {rep : eval.query.table.Rep} {B : ARep} (hB : RepOf nodes heap rep B) :
    eval.query.world.World.late_outcomes Lemma_irEvalQueryWorldRecordBuffer directIds W heap s rep () ⦃ r => r.2.2.1 = heap ∧
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ _ =>
        RepOf nodes heap r.2.2.2.1 (joinForced E els B) ⦄ := by
  have hfit' : Fit heap 64 := by unfold Fit at hfit ⊢; omega
  have hlen := (thunksOf_list hts htf).length
  have hbig := usize_big
  unfold Fit at hfit
  have hel : els.length = s.items.val.length := by
    rw [← htf.length_eq, ← hts.1]; simp
  unfold eval.query.world.World.late_outcomes eval.query.world.World.late_outcomes_loop
  apply loop.spec_decr_nat
    (measure := fun x => s.items.val.length - x.2.2.2.2.val)
    (inv := fun x => ∃ ps1 n, x.2.1 = heap ∧ x.2.2.2.2.val ≤ s.items.val.length ∧
      Move nodes c w id.val W heap ps x.1 heap ps1 n ∧ Known nodes c w R E id.val x.1 heap ps1 ∧
      RepOf nodes heap x.2.2.1 (joinForced E (els.take x.2.2.2.2.val) B))
  · rintro ⟨W1, heap1, rep1, ⟨⟩, i⟩ ⟨ps1, n, hh, hi, M, K, hrep⟩
    dsimp only at hh hi M K hrep ⊢
    subst hh
    have A1 := A.next M K
    unfold eval.query.world.World.late_outcomes_loop.body
    dsimp only
    by_cases hlt : i < alloc.vec.Vec.len s.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < s.items.val.length := by simpa using hlt
      have hiel : i.val < els.length := by omega
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨i3, hi3, hi3v⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
        (by simp; omega))
      have hi3' : i3.val = i.val + 1 := by simpa using hi3v
      have hti : xs[i.val]? = some s.items.val[i.val].val := by
        rw [← hts.1, List.getElem?_map, List.getElem?_eq_getElem hlt']; rfl
      obtain ⟨τ, hτe, hτ⟩ := Lemma.Ir.forall₂_getElem? htf hti
      have hτe' : els[i.val] = τ := by
        rw [List.getElem?_eq_getElem hiel] at hτe; exact Option.some.inj hτe
      have htake : els.take i3.val = els.take i.val ++ [τ] := by
        rw [hi3', List.take_succ_eq_append_getElem hiel, hτe']
      refine spec_bind (late_rep_spec A1 hc hτ fun e Ψ h => hg e Ψ (h ▸ List.mem_of_getElem? hτe)) ?_
      rintro ⟨r, W2, heap2, ⟨⟩⟩ ⟨hh2, hr2⟩
      dsimp only at hh2 hr2
      subst hh2
      simp only [uncurry]
      cases r with
      | Err h =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        exact ⟨trivial, hr2.err.after M⟩
      | Ok x =>
        obtain ⟨ps2, m, M2, K2, hf1⟩ := hr2
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨rep2,eq,hrep2⟩ := spec_imp_exists (hrep.join A.known.wf hfit' hf1)
        have join := direct_copy_result (call := eval.query.table.Rep.try_join directIds rep1 _ ()) eq
        simp only [join,uncurry,bind_ok,eval.query.astep.lists.allocated]
        rw [← joinForced_snoc, ← htake] at hrep2
        simp only [hi3, bind_ok, spec_ok]
        exact ⟨⟨ps2, _, trivial, by omega, M.trans M2, K2, hrep2⟩, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : els.length ≤ i.val := by
        have : ¬ i.val < s.items.val.length := by simpa using hlt
        omega
      rw [List.take_of_length_le hge] at hrep
      exact ⟨trivial, ps1, n, M, K, hrep⟩
  · exact ⟨ps, 0, rfl, by simp, A.refl, A.known, by simpa [joinForced] using hB⟩

/-- **`World::by_elements`**: the rep joined with what forcing each element of a list may give, and
the places of the pending ones among the reads. -/
theorem by_elements_spec (A : At nodes c w R E id.val π pi W heap ps) (hfit : Fit heap 16)
    {lr : eval.query.table.Record} {ρ : Place}
    (hl : RecAt nodes heap ps W.ways w ρ lr (R ρ))
    (hgd : ∀ e Ψ, Thunk.pending e Ψ ∈ (R ρ).elems → Near w c.ann π ⟨Ψ, e⟩)
    (hb : ¬ w.cut → ∀ e Ψ, Thunk.pending e Ψ ∈ (R ρ).elems → Below w c.ann π ⟨Ψ, e⟩)
    {rep : eval.query.table.Rep} {B : ARep} (hB : RepOf nodes heap rep B)
    {reads : eval.query.table.IdSet} {S : Place → Prop} (hr : PlacesOf ps reads S) :
    eval.query.world.World.by_elements Lemma_irEvalQueryWorldRunBuffer directIds W heap lr rep reads () ⦃ r => r.2.2.1 = heap ∧
      Post nodes c w R E id.val π W heap ps r.1 r.2.1 heap fun _ ps' =>
        RepOf nodes heap r.2.2.2.1 (joinForced E (R ρ).elems B) ∧
        PlacesOf ps' r.2.2.2.2.1 (fun σ => S σ ∨ ¬ w.cut ∧ σ ∈ pendingPlaces (R ρ).elems) ∧
        (¬ w.cut → ∀ e Ψ, Thunk.pending e Ψ ∈ (R ρ).elems →
          Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩)) ⦄ := by
  have hfit' : Fit heap 64 := by unfold Fit at hfit ⊢; omega
  obtain ⟨⟨-, ⟨ts, hts, htf⟩, -⟩, -⟩ := hl
  have hT : ThunksOf nodes heap lr.elems (· ∈ (R ρ).elems) := thunksOf_list hts htf
  have hlen := hT.length
  have hbig := usize_big
  unfold Fit at hfit
  have hel : (R ρ).elems.length = lr.elems.items.val.length := by
    rw [← htf.length_eq, ← hts.1]; simp
  unfold eval.query.world.World.by_elements
  rw [Lemma.Link.QueryGraph.kind_eq', bind_ok]
  by_cases hc : w.cut
  · simp only [A.known.core.kind.mpr hc, decide_true, ↓reduceIte]
    refine spec_bind (late_outcomes_spec A hc (by unfold Fit; omega) hts htf hgd hB) ?_
    rintro ⟨r0, W0, heap0, rep0, ⟨⟩⟩ ⟨hh, hr0⟩
    simp only [uncurry, spec_ok]
    refine ⟨hh, ?_⟩
    cases r0 with
    | Err h => exact hr0.err
    | Ok u =>
      obtain ⟨ps0, n0, M0, K0, h0⟩ := hr0
      exact ⟨ps0, n0, M0, K0, h0, (hr.mono M0.step.places).congr fun σ => by simp [hc],
        fun h => absurd hc h⟩
  have hkind : ¬ W.kind = .Accepting := fun h => hc (A.known.core.kind.mp h)
  simp only [hkind, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hER := (A.known.table.same hc).symm
  subst hER
  replace hb := hb hc
  refine spec_bind (elements_known_spec A hfit' hT hb) ?_
  rintro ⟨r0, W0, ⟨⟩⟩ hr0
  simp only [uncurry]
  cases r0 with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact ⟨trivial, hr0.err⟩
  | Ok u =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨ps0, n0, M0, K0, -⟩ := hr0
  dsimp only at M0 K0
  unfold eval.query.world.World.by_elements_loop
  apply loop.spec_decr_nat
    (measure := fun x => lr.elems.items.val.length - x.2.2.2.2.2.val)
    (inv := fun x => ∃ ps1 n, x.2.1 = heap ∧ x.2.2.2.2.2.val ≤ lr.elems.items.val.length ∧
      Move nodes c w id.val W heap ps x.1 heap ps1 n ∧ Known nodes c w R R id.val x.1 heap ps1 ∧
      RepOf nodes heap x.2.2.1 (joinForced R ((R ρ).elems.take x.2.2.2.2.2.val) B) ∧
      PlacesOf ps1 x.2.2.2.1
        (fun σ => S σ ∨ σ ∈ pendingPlaces ((R ρ).elems.take x.2.2.2.2.2.val)) ∧
      ∀ e Ψ, Thunk.pending e Ψ ∈ (R ρ).elems.take x.2.2.2.2.2.val →
        Late.ARec.Rep w ⟨Ψ, e⟩ (R ⟨Ψ, e⟩))
  · rintro ⟨W1, heap1, rep1, reads1, ⟨⟩, i⟩ ⟨ps1, n, hh, hi, M, K, hrep, hreads, hex⟩
    dsimp only at hh hi M K hrep hreads hex ⊢
    subst hh
    have A1 := A.next M K
    unfold eval.query.world.World.by_elements_loop.body
    dsimp only
    by_cases hlt : i < alloc.vec.Vec.len lr.elems.items
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < lr.elems.items.val.length := by simpa using hlt
      have hiel : i.val < (R ρ).elems.length := by omega
      rw [vec_index_ok (List.getElem?_eq_getElem hlt'), bind_ok]
      obtain ⟨i3, hi3, hi3v⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
        (by simp; omega))
      have hi3' : i3.val = i.val + 1 := by simpa using hi3v
      have hti : ts[i.val]? = some lr.elems.items.val[i.val].val := by
        rw [← hts.1, List.getElem?_map, List.getElem?_eq_getElem hlt']; rfl
      obtain ⟨τ, hτe, hτ⟩ := Lemma.Ir.forall₂_getElem? htf hti
      have hτe' : (R ρ).elems[i.val] = τ := by
        rw [List.getElem?_eq_getElem hiel] at hτe; exact Option.some.inj hτe
      have hmem : τ ∈ (R ρ).elems := List.mem_of_getElem? hτe
      have htake : (R ρ).elems.take i3.val = (R ρ).elems.take i.val ++ [τ] := by
        rw [hi3', List.take_succ_eq_append_getElem hiel, hτe']
      refine spec_bind (force_rep_spec A1 hτ fun e Ψ h => hb e Ψ (h ▸ hmem)) ?_
      rintro ⟨r, W2, heap2, ⟨⟩⟩ ⟨hh2, hr2⟩
      dsimp only at hh2 hr2
      subst hh2
      simp only [uncurry]
      cases r with
      | Err h =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
        exact ⟨trivial, hr2.err.after M⟩
      | Ok x =>
        obtain ⟨r1, p⟩ := x
        obtain ⟨ps2, m, M2, K2, hf1, hf2⟩ := hr2
        dsimp only at hf1
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨rep2,eq,hrep2⟩ := spec_imp_exists (hrep.join A.known.wf hfit' hf1)
        have join := direct_copy_result (call := eval.query.table.Rep.try_join directIds rep1 _ ()) eq
        simp only [join,uncurry,bind_ok,eval.query.astep.lists.allocated]
        rw [← joinForced_snoc, ← htake] at hrep2
        have A2 := A1.next M2 K2
        cases τ with
        | ready v =>
          dsimp only at hf2
          subst hf2
          simp only [hi3, bind_ok, spec_ok]
          refine ⟨⟨ps2, _, trivial, by omega, M.trans M2, K2, hrep2,
            (hreads.mono M2.step.places).congr fun σ => ?_, fun e Ψ he => ?_⟩, by omega⟩
          · rw [htake, pendingPlaces_snoc]; simp [pendingPlace]
          · rw [htake] at he
            simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at he
            exact hex e Ψ he
        | pending e Ψ =>
          dsimp only at hf2
          obtain ⟨q, rfl, hq, hqR⟩ := hf2
          simp only
          simp only [WorldStorage.try_rule_eq,Std.bind_assoc,uncurry,bind_ok]
          refine spec_bind (rule_id_spec A2 hq) ?_
          rintro ⟨r2, W3⟩ hr3
          cases r2 with
          | Err h =>
            simp only [bind_ok, from_halt, spec_ok]
            exact ⟨trivial, (hr3.err.after M2).after M⟩
          | Ok j =>
            obtain ⟨ps3, k, M3, K3, hj⟩ := hr3
            dsimp only at M3 K3 hj
            simp only [bind_ok]
            simp only [direct_insert_id,Std.bind_assoc,uncurry,bind_ok]
            refine spec_bind (((hreads.mono M2.step.places).mono M3.step.places).insert
              K3.core.placesRoom hj) ?_
            rintro ⟨b, reads2⟩ hreads2
            simp only [hi3, bind_ok, spec_ok]
            refine ⟨⟨ps3, _, trivial, by omega, (M.trans M2).trans M3, K3, hrep2,
              hreads2.congr fun σ => ?_, fun e' Ψ' he => ?_⟩, by omega⟩
            · rw [htake, pendingPlaces_snoc]; simp [pendingPlace, or_assoc]
            · rw [htake] at he
              simp only [List.mem_append, List.mem_singleton, Thunk.pending.injEq] at he
              rcases he with he | ⟨rfl, rfl⟩
              · exact hex e' Ψ' he
              · exact hqR
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : (R ρ).elems.length ≤ i.val := by
        have : ¬ i.val < lr.elems.items.val.length := by simpa using hlt
        omega
      rw [List.take_of_length_le hge] at hrep hreads hex
      exact ⟨trivial, ps1, n, M, K, hrep, hreads.congr fun σ => by simp [hc], fun _ => hex⟩
  · refine ⟨ps0, n0, rfl, by simp, M0, K0, ?_, (hr.mono M0.step.places).congr fun σ => ?_, ?_⟩
    · simpa [joinForced] using hB
    · simp [pendingPlaces]
    · simp

end Lemma.Link.WorldEnsure
