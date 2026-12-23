module

public import Proofs.Query.GlobalChildren
public import Proofs.Query.GlobalCalm
public import Proofs.Query.WorldWide

/-! **The global walk** (`World::try_global_walk`, `world.rs`): `global_step` runs `try_global_children`
again until every record it needs is finished, `try_global_steps` adds the children of an instance to the
walk, and the walk meets every instance that `AInstanceAt` reaches through definitions that lead to a
unit (`WalkInv`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.Globals

open Lemma.plan.occurrences.Direct.Insts

private theorem use_step {α : Type} {P : α → Prop} {x : Result α} (y : Result α)
    (h : x = y) (hy : y ⦃ r => P r ⦄) : x ⦃ r => P r ⦄ := h.symm ▸ hy

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Link.QueryTable Lemma.Link.WorldEnsure
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank Lemma.Ir.Closure Lemma.Ir.Hnf
open Lemma.Link.PathsSpec
open Lemma.Link.QueryWorld (slice_index_usize_ok)

variable {nodes : List ir.program.Node} {c : Ctx} {W : eval.query.world.World}
  {heap : eval.heap.Heap} {ps : List Place}

/-! ## One instance -/

/-- A list of flags that keeps the flags set and sets one more has more of them set. -/
theorem count_true_lt : ∀ {xs ys : List Bool},
    (∀ i : Nat, xs[i]? = some true → ys[i]? = some true) →
    ∀ {j : Nat}, ys[j]? = some true → xs[j]? ≠ some true → xs.count true < ys.count true := by
  have hle : ∀ {xs ys : List Bool}, (∀ i : Nat, xs[i]? = some true → ys[i]? = some true) →
      xs.count true ≤ ys.count true := by
    intro xs
    induction xs with
    | nil => intro ys _; simp
    | cons a xs ih =>
      intro ys h
      cases ys with
      | nil =>
        have hno : ∀ x ∈ a :: xs, x ≠ true := by
          rintro x hx rfl
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
          simpa using h i hi
        rw [List.count_eq_zero.mpr fun hx => hno true hx rfl]
        simp
      | cons b ys =>
        have h1 := ih (ys := ys) fun i hi => by simpa using h (i + 1) (by simpa using hi)
        have h2 := h 0
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
        simp only [List.count_cons]
        cases a <;> cases b <;> simp_all
        omega
  intro xs
  induction xs with
  | nil =>
    intro ys _ j hj _
    simp only [List.count_nil]
    exact List.count_pos_iff.mpr (List.mem_of_getElem? hj)
  | cons a xs ih =>
    intro ys h j hj hx
    cases ys with
    | nil => simp at hj
    | cons b ys =>
      have h' : ∀ i : Nat, xs[i]? = some true → ys[i]? = some true :=
        fun i hi => by simpa using h (i + 1) (by simpa using hi)
      have h1 := hle h'
      have h2 := h 0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
      simp only [List.count_cons]
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj hx
        cases a <;> simp_all
      | succ j =>
        have h3 := ih h' (by simpa using hj) (by simpa using hx)
        cases a <;> cases b <;> simp_all

/-- The unfinished places that a world may still get. -/
def left (W : eval.query.world.World) : Nat := Usize.max - W.finished.val.count true

/-- The world after a rule of `compute` at a place, when no place waits or is asked for. -/
theorem idle_after {id : Usize} {W' : eval.query.world.World}
    {heap' : eval.heap.Heap} {ps' : List Place} {n : Nat} (hW : WorldRep nodes c (wide c) W heap ps)
    (M : Move nodes c (wide c) id.val W heap ps W' heap' ps' n) (hc : Idle W') :
    WorldRep nodes c (wide c) W' heap' ps' ∧ HStep nodes W heap ps W' heap' ps' := by
  refine ⟨{ M.step.core with idle := ⟨fun b hb => ?_, by rw [M.step.stack]; exact hW.idle.2.1,
    hc.1, hc.2⟩ }, ⟨M.step.heap, M.step.wf, M.step.ctx, M.step.kind, M.step.places, M.step.ways,
    fun i hi => by rw [M.finished]; exact getElem?_padded hi⟩⟩
  rw [M.step.waiting] at hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hW.idle.1 b hb
  · exact (List.mem_replicate.mp hb).2

/-- What a step of the walk at the instance `I` gives. -/
def Stepped (nodes : List ir.program.Node) (c : Ctx) (d l : Nat) (heap : eval.heap.Heap)
    (ps : List Place) (I : Instance) (children : List eval.query.world.Reached)
    (mine : eval.query.table.IdSet) : Prop :=
  PlacesOf ps mine (Own (c.widening c.ann) d l I) ∧
    Kids nodes heap ps (fun _ => False) (GChild (c.widening c.ann) d l I) children ∧
    children.length ≤ Usize.max / 2 + 2 ^ 22

/-- **`World::global_step`**: the children and the own places of a reached instance, or a stop for
the indices. -/
theorem global_step_spec (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap)
    {id : Usize} {π : Place} {pi : eval.outcome.Place} (hπ : ps[id.val]? = some π)
    (hpi : PlaceRep nodes heap pi π) (hg : GoodP (c.widening c.ann) c.ann π)
    (hnl : ¬ LeafW (c.widening c.ann) π) {P : Key}
    {I : Instance} {rs : List Place} (hi : AInstanceAt (c.widening c.ann) P I rs) {i : Usize}
    (hI : InstanceRep nodes heap i.val I) {d l : Nat}
    {units : Slice (Usize × Usize × Usize)} (hu : UnitsOk c d l units.val)
    {leads : Slice Bool} (hL : LeadsOk c d l leads.val) :
    eval.query.world.World.global_step Lemma_irEvalQueryWorldRoundBuffer W heap i units leads () ⦃ r => match r.1 with
      | .Ok t => ∃ ps', WorldRep nodes c (wide c) r.2.1 r.2.2.1 ps' ∧ HStep nodes W heap ps r.2.1 r.2.2.1 ps' ∧
          Stepped nodes c d l r.2.2.1 ps' I t.1.val t.2
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.world.World.global_step eval.query.world.World.global_step_loop
  apply loop.spec_decr_nat
    (measure := fun x => left x.1 + if x.2.2.2.isNone then 1 else 0)
    (inv := fun x => ∃ ps', WorldRep nodes c (wide c) x.1 x.2.1 ps' ∧
      HStep nodes W heap ps x.1 x.2.1 ps' ∧
      ∀ t, x.2.2.2 = some t → Stepped nodes c d l x.2.1 ps' I t.1.val t.2)
  · rintro ⟨W1, heap1, ⟨⟩, out⟩ ⟨ps1, hW1, hst, ho⟩
    dsimp only at hW1 hst ho ⊢
    unfold eval.query.world.World.global_step_loop.body
    simp only [direct_new_ids, Std.bind_assoc, uncurry, bind_ok,
      Lemma.Link.QueryWorld.branch_ok']
    cases out with
    | some t =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        spec_ok]
      exact ⟨ps1, hW1, hst, ho t rfl⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      have hk1 : W1.kind = .Widening := hst.kind.trans hkind
      obtain ⟨R, E, K⟩ := exists_known hW1.toWorldCore hst.wf hW1.idle.2.2.1 (id := id.val)
        fun v hv => by
          rw [hW1.idle.2.2.2 v (List.mem_of_getElem? hv)]
          simp
      have A : At nodes c (wide c) R E id.val π pi W1 heap1 ps1 :=
        ⟨K, QueryWays.pre_get hst.places hπ, wide_good hg, heapExtends_place hst.heap hpi⟩
      refine spec_bind idSet_new_spec ?_
      intro s0 hs0
      have hcalm := global_children_calm W1 heap1 i units leads s0 ⟨hW1.idle.2.2.1, hW1.idle.2.2.2⟩
      refine spec_bind (hcalm.spec (global_children_spec hS hrep A hnl hi
        (heapExtends_instance hst.heap hI) hu hL (PlacesOf.empty hs0))) ?_
      rintro ⟨r, W2, heap2, mine, ⟨⟩⟩ ⟨hr, hc⟩
      dsimp only at hc
      simp only [uncurry]
      cases r with
      | Ok children =>
        simp only [spec_ok]
        obtain ⟨ps2, n, M, K2, h1, h2, h3⟩ := hr
        dsimp only at M h1 h2 h3
        obtain ⟨hW2, hst2⟩ := idle_after hW1 M hc
        refine ⟨⟨ps2, hW2, hst.trans hst2, ?_⟩, ?_⟩
        · rintro t ⟨⟩
          exact ⟨h1, h2, h3⟩
        · have hcnt : W1.finished.val.count true ≤ W2.finished.val.count true := by
            rw [M.finished, List.count_append]; omega
          simp only [left, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
          omega
      | Err h =>
      cases h with
      | Stop s =>
        simp only [spec_ok]
        exact hr
      | Need q =>
        obtain ⟨ps2, n, M, -, -, hneed, -⟩ := hr
        dsimp only at M hneed
        obtain ⟨hW2, hst2⟩ := idle_after hW1 M hc
        obtain ⟨ρ, hp, hgρ, -, hunf, -⟩ := hneed q List.mem_cons_self
        simp only
        simp only [try_ensure_direct, Std.bind_assoc,uncurry,bind_ok]
        refine spec_bind (ensure_wide_spec hS hrep hδ hW2 hst2.wf hp hgρ) ?_
        rintro ⟨r, W3, heap3⟩ hr
        simp only
        cases r with
        | Err s =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WorldId.from_err,
            spec_ok]
          exact hr
        | Ok i3 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
          obtain ⟨ps3, hW3, hst3, hi3, hf3⟩ := hr
          dsimp only at hW3 hst3 hi3 hf3
          refine ⟨⟨ps3, hW3, (hst.trans hst2).trans hst3, by simp⟩, ?_⟩
          have h1 := count_true_lt hst3.finished hf3 (by
            intro h
            have hl : i3.val < ps2.length := by
              rw [← hW2.finishedLen]; exact (List.getElem?_eq_some_iff.mp h).1
            rw [hunf i3.val (QueryWays.pre_get_lt hst3.places hl hi3)] at h
            simp at h)
          have hcnt : W1.finished.val.count true ≤ W2.finished.val.count true := by
            rw [M.finished, List.count_append]; omega
          have hmax : W3.finished.val.count true ≤ Usize.max :=
            List.count_le_length.trans (alloc.vec.Vec.len_ineq W3.finished)
          simp only [left, Option.isNone_none, ↓reduceIte]
          omega
  · exact ⟨ps, hW, ⟨heapExtends_refl _, hwf, rfl, rfl, List.prefix_refl _, List.prefix_refl _,
      fun _ h => h⟩, by simp⟩

/-! ## The instances met -/

/-- The index of the instances met: each once, with its position. -/
def Indexed (ix : eval.table.KeyTable) (insts : List Usize) : Prop :=
  IxRep { table := some ix } insts

theorem Indexed.get {ix : eval.table.KeyTable} {insts : List Usize} (h : Indexed ix insts)
    (p : Usize) : eval.table.KeyTable.get ix (p, 0#usize, 0#usize) ⦃ r => match r with
      | none => p ∉ insts
      | some i => insts[i.val]? = some p ⦄ := by
  have := ix_get h p
  unfold eval.paths.PathIndex.get at this
  exact this

theorem Indexed.insert {ix : eval.table.KeyTable} {insts : List Usize} (h : Indexed ix insts)
    (p v : Usize) (hp : p ∉ insts) (hroom : insts.length + 1 ≤ Usize.max)
    (hv : v.val = insts.length) :
    eval.table.KeyTable.insert ix (p, 0#usize, 0#usize) v ⦃ r => Indexed r.2 (insts ++ [p]) ⦄ := by
  have := ix_insert h p v hp hroom hv
  unfold eval.paths.PathIndex.insert at this
  simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
    bind_ok] at this
  obtain ⟨⟨b, t⟩, h1, h2⟩ := spec_imp_exists this
  obtain ⟨⟨b1, t1⟩, h3, h4⟩ := (bind_eq_ok ..).mp h1
  rw [h3, spec_ok]
  simp only [uncurry] at h4
  have e : (b1, ({ table := some t1 } : eval.paths.PathIndex)) = (b, t) := by simpa using h4
  cases e
  exact h2.2

/-- The step `e` from the instance at `k` to the child `a`. -/
def StepTo (ps : List Place) (k : Usize) (insts : List Usize) (e : StepE)
    (a : eval.query.world.Reached) : Prop :=
  e.1 = k ∧ insts[e.2.1.val]? = some a.«instance» ∧ PlacesOf ps e.2.2 (Reads ps a.reads)

/-- **`try_global_steps`**: a step to every child, and the children not met before. -/
theorem global_steps_spec (hps : ps.length ≤ heapRoom + 1) (k : Usize)
    (children : Slice eval.query.world.Reached) (gw : eval.query.world.GlobalWalk) {N : Nat}
    (hN : N ≤ Usize.max) (hix : Indexed gw.index gw.insts.val)
    (h1 : ∀ x ∈ gw.insts.val, x.val < N)
    (h2 : ∀ a ∈ children.val, a.«instance».val < N ∧ ReadsOk ps a.reads)
    (hroom : gw.steps.val.length + children.val.length ≤ Usize.max) :
    eval.query.world.try_global_steps Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _)
      k children gw () ⦃ res => res.1 = .Ok () ∧ res.2.1.own = gw.own ∧
      Indexed res.2.1.index res.2.1.insts.val ∧ gw.insts.val <+: res.2.1.insts.val ∧
      (∀ x ∈ res.2.1.insts.val, x ∈ gw.insts.val ∨ ∃ a ∈ children.val, x = a.«instance») ∧
      ∃ new, res.2.1.steps.val = gw.steps.val ++ new ∧
        List.Forall₂ (StepTo ps k res.2.1.insts.val) new children.val ⦄ := by
  have hcmax := children.property
  unfold eval.query.world.try_global_steps eval.query.world.try_global_steps_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.world.GlobalWalk × Unit × Usize => children.val.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ children.val.length ∧ x.1.own = gw.own ∧
      Indexed x.1.index x.1.insts.val ∧ gw.insts.val <+: x.1.insts.val ∧
      (∀ y ∈ x.1.insts.val, y ∈ gw.insts.val ∨ ∃ a ∈ children.val, y = a.«instance») ∧
      ∃ new, x.1.steps.val = gw.steps.val ++ new ∧
        List.Forall₂ (StepTo ps k x.1.insts.val) new (children.val.take x.2.2.val))
  · rintro ⟨g, ⟨⟩, j⟩ ⟨hj, hown, hig, hpre, hfrom, new, hsteps, hnew⟩
    dsimp only at hj hown hig hpre hfrom hsteps hnew ⊢
    unfold eval.query.world.try_global_steps_loop.body
    by_cases hlt : j < Slice.len children
    · simp only [hlt, ↓reduceIte]
      have hlt' : j.val < children.val.length := by simpa using hlt
      obtain ⟨a, ha⟩ : ∃ a, children.val[j.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt'⟩
      have hamem := List.mem_of_getElem? ha
      rw [slice_index_usize_ok _ _ ha, bind_ok]
      refine spec_bind (hig.get a.«instance») ?_
      intro o ho
      let index : Result (alloc.vec.Vec Usize × eval.table.KeyTable × Usize) :=
        match o with
        | some x => ok (g.insts,g.index,x)
        | none =>
          let x := alloc.vec.Vec.len g.insts
          Std.bind (g.index.insert (a.«instance»,0#usize,0#usize) x) fun pair =>
            Std.bind (alloc.vec.Vec.push g.insts a.«instance») fun instances =>
              ok (instances,pair.2,x)
      let finish := fun (q : alloc.vec.Vec Usize × eval.table.KeyTable × Usize) =>
        Std.bind a.reads.copy fun reads =>
          Std.bind (alloc.vec.Vec.push g.steps (k,q.2.2,reads)) fun steps =>
            Std.bind (j + 1#usize) fun j' =>
              ok (cont ({g with insts := q.1, index := q.2.1, steps}, (), j') :
                ControlFlow (eval.query.world.GlobalWalk × Unit × Usize)
                  (core.result.Result Unit eval.storage.Stop × eval.query.world.GlobalWalk × Unit))
      refine use_step (Std.bind index finish) ?_ ?_
      · have cp := WorldStorage.try_copy_eq a.reads
        unfold QueryTable.directIds at cp
        cases o <;> simp only [index, finish, cp, Lemma_irEvalTableIndexBuffer.remember,
          Lemma_irEvalTableIndexBuffer, Lemma_irPlanTypingSlot.store, Lemma_irPlanTypingSlot,
          Std.bind_assoc, uncurry, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      refine spec_bind (Pₘ := fun q => Indexed q.2.1 q.1.val ∧ g.insts.val <+: q.1.val ∧
        (∀ y ∈ q.1.val, y ∈ gw.insts.val ∨ ∃ a ∈ children.val, y = a.«instance») ∧
        q.1.val[q.2.2.val]? = some a.«instance») ?_ ?_
      · unfold index
        cases o with
        | some x => rw [spec_ok]; exact ⟨hig, List.prefix_refl _, hfrom, ho⟩
        | none =>
          dsimp only at ho ⊢
          have hnd : ((g.insts.val ++ [a.«instance»]).map (·.val)).Nodup := by
            refine (List.Nodup.map (fun _ _ h => UScalar.eq_of_val_eq h)) ?_
            rw [List.nodup_append]
            exact ⟨hig.nodup, by simp, by
              rintro x hx y hy rfl
              rw [List.mem_singleton] at hy
              subst hy
              exact ho hx⟩
          have hlen := nodup_lt_length hnd (n := N) (by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            rcases List.mem_append.mp hy with hy | hy
            · rcases hfrom y hy with h | ⟨b, hb, rfl⟩
              · exact h1 y h
              · exact (h2 b hb).1
            · rw [List.mem_singleton.mp hy]; exact (h2 a hamem).1)
          rw [List.length_map, List.length_append, List.length_singleton] at hlen
          refine spec_bind (hig.insert _ _ ho (by omega) (by simp)) ?_
          rintro ⟨_, t1⟩ ht1
          obtain ⟨v1, hv1, hv1v⟩ := Lemma.Link.gv_push_ok g.insts a.«instance» (by omega)
          simp only
          rw [hv1, bind_ok, spec_ok]
          dsimp only at ht1 ⊢
          rw [hv1v]
          refine ⟨ht1, List.prefix_append _ _, fun y hy => ?_, by simp⟩
          rcases List.mem_append.mp hy with hy | hy
          · exact hfrom y hy
          · exact Or.inr ⟨a, hamem, List.mem_singleton.mp hy⟩
      · rintro ⟨v, kt, x⟩ ⟨q1, q2, q3, q4⟩
        dsimp only [finish] at q1 q2 q3 q4 ⊢
        refine spec_bind ((h2 a hamem).2.places.copy hps) ?_
        intro rd hrd
        have hnl := hnew.length_eq
        rw [List.length_take] at hnl
        have hsl := congrArg List.length hsteps
        rw [List.length_append] at hsl
        obtain ⟨v2, hv2, hv2v⟩ := Lemma.Link.gv_push_ok g.steps (k, x, rd) (by omega)
        rw [hv2,bind_ok]
        obtain ⟨j2, hj2, hj2v⟩ := usize_add_ok (x := j) (y := 1#usize) (by simp; omega)
        have hj2' : j2.val = j.val + 1 := by simpa using hj2v
        rw [hj2, bind_ok, spec_ok]
        dsimp only
        refine ⟨⟨by omega, hown, q1, hpre.trans q2, q3, new ++ [(k, x, rd)],
          by rw [hv2v, hsteps, List.append_assoc], ?_⟩, by omega⟩
        rw [hj2', List.take_add_one, ha]
        refine List.rel_append (hnew.imp fun e b h => ⟨h.1, QueryWays.pre_get q2 h.2.1, h.2.2⟩)
          (List.Forall₂.cons ⟨rfl, q4, hrd⟩ .nil)
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : children.val.length ≤ j.val := by simpa using hlt
      rw [List.take_of_length_le hge] at hnew
      exact ⟨trivial,hown, hig, hpre, hfrom, new, hsteps, hnew⟩
  · exact ⟨by simp, rfl, hix, List.prefix_refl _, fun y hy => Or.inl hy, [], by simp, by simp⟩

/-! ## The walk -/

/-- The place that the step to a child reads is the only one. -/
theorem gchild_unique {w : World} {d l : Nat} {I J : Instance} {ρ ρ' : Place}
    (h : GChild w d l I J ρ) (h' : GChild w d l I J ρ') : ρ' = ρ := by
  rcases h with ⟨n, f, -, -, la, e, he, -, hp, rfl⟩ | ⟨lab, f, -, -, D, m, j, hD, hm, -, -, hp, -, rfl⟩
  · rcases h' with ⟨n', f', -, -, la', e', he', -, hp', rfl⟩ | ⟨lab', f', -, -, D', m', j', -, -, -, -, hp', -, rfl⟩
    · rw [hp] at hp'
      have hs := List.append_cancel_left hp'
      simp only [List.cons.injEq, Segment.application.injEq, and_true] at hs
      subst hs
      rw [he] at he'
      cases he'
      rfl
    · rw [hp] at hp'
      have hs := List.append_cancel_left hp'
      simp at hs
  · rcases h' with ⟨n', f', -, -, la', e', he', -, hp', rfl⟩ | ⟨lab', f', -, -, D', m', j', hD', hm', -, -, hp', -, rfl⟩
    · rw [hp] at hp'
      have hs := List.append_cancel_left hp'
      simp at hs
    · rw [hp] at hp'
      have hs := List.append_cancel_left hp'
      simp only [List.cons.injEq, Segment.label.injEq] at hs
      obtain ⟨rfl, -⟩ := hs
      rw [hD] at hD'
      cases hD'
      rw [hm] at hm'
      cases hm'
      rfl

/-- **The walk so far**, `k` instances of it done: every instance met is one that `AInstanceAt`
reaches, the root first; every instance done has its own places, and a step to every child, and
every step is one to a child. -/
structure WalkInv (nodes : List ir.program.Node) (c : Ctx) (d l : Nat) (heap : eval.heap.Heap)
    (ps : List Place) (gw : eval.query.world.GlobalWalk) (k : Nat) : Prop where
  index : Indexed gw.index gw.insts.val
  insts : ∀ x ∈ gw.insts.val, ∃ κ I rs, AInstanceAt (c.widening c.ann) κ I rs ∧
    InstanceRep nodes heap x.val I
  root : ∃ x, gw.insts.val[0]? = some x ∧ InstanceRep nodes heap x.val (.mk c.prog.root [] [])
  done : gw.own.val.length = k
  own : ∀ (j : Nat) s, gw.own.val[j]? = some s → ∃ x I, gw.insts.val[j]? = some x ∧
    InstanceRep nodes heap x.val I ∧ PlacesOf ps s (Own (c.widening c.ann) d l I)
  sound : ∀ e ∈ gw.steps.val, ∃ x y I J ρ, gw.insts.val[e.1.val]? = some x ∧
    gw.insts.val[e.2.1.val]? = some y ∧ InstanceRep nodes heap x.val I ∧
    InstanceRep nodes heap y.val J ∧ GChild (c.widening c.ann) d l I J ρ ∧
    PlacesOf ps e.2.2 (· = ρ)
  complete : ∀ (j : Nat) x I J ρ, j < k → gw.insts.val[j]? = some x →
    InstanceRep nodes heap x.val I → GChild (c.widening c.ann) d l I J ρ →
    ∃ e ∈ gw.steps.val, e.1.val = j ∧ PlacesOf ps e.2.2 (· = ρ) ∧
      ∃ y, gw.insts.val[e.2.1.val]? = some y ∧ InstanceRep nodes heap y.val J

/-- **`World::try_global_walk`**: a walk with every instance done, or a stop for the indices. -/
theorem global_walk_spec (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hW : WorldRep nodes c (wide c) W heap ps) (hkind : W.kind = .Widening) (hwf : WfHeap nodes heap)
    {id : Usize} {π : Place} {pi : eval.outcome.Place} (hπ : ps[id.val]? = some π)
    (hpi : PlaceRep nodes heap pi π) (hg : GoodP (c.widening c.ann) c.ann π)
    (hnl : ¬ LeafW (c.widening c.ann) π) {d l : Nat}
    {units : Slice (Usize × Usize × Usize)} (hu : UnitsOk c d l units.val)
    {leads : Slice Bool} (hL : LeadsOk c d l leads.val) {gw : eval.query.world.GlobalWalk}
    (hgw : WalkInv nodes c d l heap ps gw 0) :
    eval.query.world.World.try_global_walk Lemma_irEvalQueryWorldRoundBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) W heap units leads gw () ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', WorldRep nodes c (wide c) r.2.1 r.2.2.1 ps' ∧
          HStep nodes W heap ps r.2.1 r.2.2.1 ps' ∧
          WalkInv nodes c d l r.2.2.1 ps' r.2.2.2.1 r.2.2.2.1.insts.val.length
      | .Err s => s = .Index ⦄ := by
  have hbig := usize_big
  unfold eval.query.world.World.try_global_walk eval.query.world.World.try_global_walk_loop
  apply loop.spec_decr_nat
    (measure := fun x => Usize.max - x.2.2.2.2.val)
    (inv := fun x => ∃ ps', WorldRep nodes c (wide c) x.1 x.2.1 ps' ∧
      HStep nodes W heap ps x.1 x.2.1 ps' ∧
      WalkInv nodes c d l x.2.1 ps' x.2.2.1 x.2.2.2.2.val ∧
      x.2.2.2.2.val ≤ x.2.2.1.insts.val.length)
  · rintro ⟨W1, heap1, g, ⟨⟩, k⟩ ⟨ps1, hW1, hst, V, hkl⟩
    dsimp only at hW1 hst V hkl ⊢
    unfold eval.query.world.World.try_global_walk_loop.body
    have himax := alloc.vec.Vec.len_ineq g.insts
    by_cases hlt : k < alloc.vec.Vec.len g.insts
    · simp only [hlt, ↓reduceIte]
      have hlt' : k.val < g.insts.val.length := by simpa using hlt
      refine spec_bind (Machine.room_spec _) ?_
      intro r0 hr0
      cases r0 with
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, WorldId.from_err, spec_ok]
        exact hr0.1
      | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      have hsl : g.steps.val.length ≤ heapRoom := by simpa using hr0
      obtain ⟨x, hx⟩ : ∃ x, g.insts.val[k.val]? = some x := ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [HeapSpec.vec_index_ok hx, bind_ok]
      obtain ⟨κ, I, rs, hi, hI⟩ := V.insts x (List.mem_of_getElem? hx)
      refine spec_bind (global_step_spec hS hrep hδ hW1 (hst.kind.trans hkind) hst.wf
        (QueryWays.pre_get hst.places hπ) (heapExtends_place hst.heap hpi) hg hnl hi hI hu hL) ?_
      rintro ⟨r, W2, heap2, ⟨⟩⟩ hr
      simp only [uncurry]
      cases r with
      | Err s =>
        simp only [bind_ok, WorldId.from_err, spec_ok]
        exact hr
      | Ok t =>
      obtain ⟨children, mine⟩ := t
      simp only [bind_ok]
      obtain ⟨ps2, hW2, hst2, hown, hkids, hcl⟩ := hr
      dsimp only at hW2 hst2 hown hkids hcl
      obtain ⟨o1, ho1, ho1v⟩ := Lemma.Link.gv_push_ok g.own mine (by rw [V.done]; omega)
      simp only [Lemma_irPlanTypingSlot, Lemma_irPlanTypingSlot.store, Std.bind_assoc,
        uncurry, bind_ok]
      rw [ho1, bind_ok]
      have hdv : (alloc.vec.Vec.deref children).val = children.val := by
        simp [alloc.vec.Vec.deref]
      have hcell : ∀ {i : Nat} {J : Instance}, InstanceRep nodes heap2 i J →
          i < heap2.cells.val.length := by
        intro i J h
        cases h
        exact (List.getElem?_eq_some_iff.mp (by assumption)).1
      refine spec_bind (global_steps_spec hW2.placesRoom k (alloc.vec.Vec.deref children)
        { g with own := o1 } (alloc.vec.Vec.len_ineq heap2.cells) V.index (fun y hy => ?_)
        (by
          rw [hdv]
          intro a ha
          obtain ⟨J, ρ, -, h2, h3⟩ := hkids.1 a ha
          exact ⟨hcell h2, _, h3⟩) (by rw [hdv]; dsimp only; omega)) ?_
      · obtain ⟨_, J, _, -, hJ⟩ := V.insts y hy
        exact hcell (heapExtends_instance hst2.heap hJ)
      rintro ⟨res, g1, ⟨⟩⟩ ⟨hs, e1, hix1, hpre, hfrom, new, hsteps, hnew⟩
      dsimp only at hs
      subst res
      simp only [uncurry, bind_ok]
      rw [hdv] at hfrom hnew
      dsimp only at e1 hpre hfrom hsteps
      obtain ⟨k2, hk2, hk2v⟩ := usize_add_ok (x := k) (y := 1#usize) (by simp; omega)
      have hk2' : k2.val = k.val + 1 := by simpa using hk2v
      rw [hk2, bind_ok, spec_ok]
      dsimp only
      have hI2 := heapExtends_instance hst2.heap hI
      have hfun : ∀ {i : Nat} {J J' : Instance}, InstanceRep nodes heap2 i J →
          InstanceRep nodes heap2 i J' → J = J' := fun h h' => Lists.instanceFun h _ h'
      -- an entry of a child, by its step
      have hentry : ∀ a ∈ children.val, ∃ J ρ, GChild (c.widening c.ann) d l I J ρ ∧
          InstanceRep nodes heap2 a.«instance».val J ∧
          ∀ e, StepTo ps2 k g1.insts.val e a → PlacesOf ps2 e.2.2 (· = ρ) := by
        intro a ha
        obtain ⟨J, ρ, h1, h2, h3⟩ := hkids.1 a ha
        refine ⟨J, ρ, h1, h2, fun e he => he.2.2.congr fun σ => ?_⟩
        rw [h3.reads σ, false_or]
      refine ⟨⟨ps2, hW2, hst.trans hst2, ?_, by have := hpre.length_le; omega⟩, by omega⟩
      refine ⟨hix1, fun y hy => ?_, ?_, ?_, fun j s hj => ?_, fun e he => ?_,
        fun j x' I' J ρ hj hx' hI' hC => ?_⟩
      · rcases hfrom y hy with h | ⟨a, ha, rfl⟩
        · obtain ⟨κ', J, rs', h1, h2⟩ := V.insts y h
          exact ⟨κ', J, rs', h1, heapExtends_instance hst2.heap h2⟩
        · obtain ⟨J, ρ, h1, h2, -⟩ := hentry a ha
          exact ⟨_, J, _, h1.reach (planned_of hS) hS.intake hi, h2⟩
      · obtain ⟨y, h1, h2⟩ := V.root
        exact ⟨y, QueryWays.pre_get hpre h1, heapExtends_instance hst2.heap h2⟩
      · rw [e1, ho1v, List.length_append, V.done, List.length_singleton, hk2']
      · rw [e1, ho1v] at hj
        by_cases h : j < g.own.val.length
        · rw [List.getElem?_append_left h] at hj
          obtain ⟨y, J, h1, h2, h3⟩ := V.own j s hj
          exact ⟨y, J, QueryWays.pre_get hpre h1, heapExtends_instance hst2.heap h2,
            h3.mono hst2.places⟩
        · rw [List.getElem?_append_right (by omega)] at hj
          have hj0 : j - g.own.val.length = 0 := by
            have := (List.getElem?_eq_some_iff.mp hj).1
            simpa using this
          rw [hj0] at hj
          have hjk : j = k.val := by rw [← V.done]; omega
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj hjk
          exact ⟨x, I, QueryWays.pre_get hpre hx, hI2, hown⟩
      · rw [hsteps] at he
        rcases List.mem_append.mp he with he | he
        · obtain ⟨x', y, I', J, ρ, h1, h2, h3, h4, h5, h6⟩ := V.sound e he
          exact ⟨x', y, I', J, ρ, QueryWays.pre_get hpre h1, QueryWays.pre_get hpre h2,
            heapExtends_instance hst2.heap h3, heapExtends_instance hst2.heap h4, h5,
            h6.mono hst2.places⟩
        · obtain ⟨n, hn⟩ := List.getElem?_of_mem he
          obtain ⟨a, ha, hs⟩ := Lemma.Ir.forall₂_getElem? hnew hn
          obtain ⟨J, ρ, h1, h2, h3⟩ := hentry a (List.mem_of_getElem? ha)
          exact ⟨x, _, I, J, ρ, by rw [hs.1]; exact QueryWays.pre_get hpre hx, hs.2.1, hI2, h2, h1,
            h3 e hs⟩
      · by_cases h : j < k.val
        · obtain ⟨x0, hx0⟩ : ∃ x0, g.insts.val[j]? = some x0 :=
            ⟨_, List.getElem?_eq_getElem (by omega)⟩
          have e2 := QueryWays.pre_get hpre hx0
          rw [hx'] at e2
          cases e2
          obtain ⟨_, I0, _, -, hI0⟩ := V.insts x' (List.mem_of_getElem? hx0)
          have e3 := hfun (heapExtends_instance hst2.heap hI0) hI'
          subst e3
          obtain ⟨e, he, h1, h2, y, h3, h4⟩ := V.complete j x' I0 J ρ h hx0 hI0 hC
          exact ⟨e, by rw [hsteps]; exact List.mem_append_left _ he, h1, h2.mono hst2.places, y,
            QueryWays.pre_get hpre h3, heapExtends_instance hst2.heap h4⟩
        · have hjk : j = k.val := by omega
          subst hjk
          have e2 := QueryWays.pre_get hpre hx
          rw [hx'] at e2
          cases e2
          have e3 := hfun hI2 hI'
          subst e3
          obtain ⟨a, ha, h1⟩ := hkids.2 J ρ hC
          obtain ⟨n, hn⟩ := List.getElem?_of_mem ha
          obtain ⟨e, he, hs⟩ := Lemma.Link.forall₂_getElem?' hnew hn
          obtain ⟨J', ρ', h2, h3, h4⟩ := hentry a ha
          have e4 := hfun h3 h1
          subst e4
          have e5 := gchild_unique hC h2
          subst e5
          exact ⟨e, by rw [hsteps]; exact List.mem_append_right _ (List.mem_of_getElem? he),
            by rw [hs.1], h4 e hs, _, hs.2.1, h1⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hge : g.insts.val.length ≤ k.val := by simpa using hlt
      refine ⟨ps1, hW1, hst, ?_⟩
      rw [show g.insts.val.length = k.val by omega]
      exact V
  · exact ⟨ps, hW, ⟨heapExtends_refl _, hwf, rfl, rfl, List.prefix_refl _, List.prefix_refl _,
      fun _ h => h⟩, hgw, by simp⟩

end Lemma.Link.Globals
