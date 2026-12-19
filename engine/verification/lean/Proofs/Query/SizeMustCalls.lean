module

public import Proofs.Query.SizeWide
public import Proofs.Query.RustMustParts
import all Aeneas.Data.List.List

/-! The sizes of the calls of `must` (`machine.rs`) that run no rule: reading the set of a place adds the
place to the table, and the rule of a form reads at most as many sets as its expression has parts. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

variable {C : Caps} {ctx : eval.context.Ctx} {w : eval.query.world.World} {h : eval.heap.Heap}

/-- **`Musts::get`** -/
theorem eval_query_machine_Musts_get (hw : Held C ctx w h) (ms : eval.query.machine.Musts)
    (q : eval.outcome.Place) :
    Post (eval.query.machine.Musts.get ms w q) fun r =>
      OnStop r.1 (Full (held w h + 1)) ∧ Fit C ctx w h 1 r.2.2 h := by
  unfold eval.query.machine.Musts.get
  world_auto

/-- What a loop that a call may stop keeps: why it stopped. -/
def NeedOr (need : Option eval.query.table.Halt) (P : Prop) : Prop := ∀ e, need = some e → StopOf e P

/-- Closes what a round of a loop over a world that a call may stop keeps. -/
macro "need_end" : tactic => `(tactic| (
  refine ⟨?_, ?_⟩
  all_goals try refine And.intro ?_ ?_
  all_goals first
    | (size_arith; done)
    | (intro _ h; cases h; done)
    | (intro e he; cases he; refine StopOf.mono (by assumption) ?_; intro f; refine Full.mono f ?_; size_arith; done)
    | (refine ⟨by post_prem, by prefix_chain, ?_, ?_, by globals_chain⟩ <;> (size_arith; done))))

/-- **`Musts::union_of`** -/
theorem eval_query_machine_Musts_union_of (hw : Held C ctx w h) (ms : eval.query.machine.Musts)
    (qs : Slice eval.outcome.Place) :
    Post (eval.query.machine.Musts.union_of ms w qs) fun r =>
      OnStop r.1 (Full (held w h + qs.val.length)) ∧ Fit C ctx w h qs.val.length r.2.2 h := by
  unfold eval.query.machine.Musts.union_of eval.query.machine.Musts.union_of_loop
  refine post_bind (post_true _) fun acc _ => ?_
  refine post_bind (P := fun q => match q with
    | (_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, _, need) =>
      NeedOr need (Full (held w h + qs.val.length)) ∧ Fit C ctx w h qs.val.length { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k, table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is, made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1, named := np, met := mm, ways := w1, walk_index := pi, walks := v6, globals := kt, global_sets := v7 } h) ?_ ?_
  · refine post_loop (fun q => match q with
      | (_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, _, need, j) =>
        j.val ≤ qs.val.length ∧ NeedOr need (Full (held w h + qs.val.length)) ∧
          Fit C ctx w h j.val { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k, table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is, made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1, named := np, met := mm, ways := w1, walk_index := pi, walks := v6, globals := kt, global_sets := v7 } h) ⟨Nat.zero_le _, (fun _ h => by cases h), .refl hw _⟩ ?_
    rintro ⟨_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, acc, need, j⟩ ⟨hj, hn, hf⟩
    dsimp only at hf ⊢
    have hw1 := hf.caps
    unfold eval.query.machine.Musts.union_of_loop.body
    cases need with
    | some x => exact post_ok.mpr ⟨hn, hf.mono hj⟩
    | none => size_walk <;> need_end
  · rintro ⟨_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, acc, need⟩ ⟨hn, hf⟩
    cases need with
    | some x => exact post_ok.mpr ⟨hn x rfl, hf⟩
    | none => exact post_ok.mpr ⟨trivial, hf⟩

/-- **`Musts::inter_of`** -/
theorem eval_query_machine_Musts_inter_of (hw : Held C ctx w h) (ms : eval.query.machine.Musts)
    (qs : Slice eval.outcome.Place) :
    Post (eval.query.machine.Musts.inter_of ms w qs) fun r =>
      OnStop r.1 (Full (held w h + qs.val.length)) ∧ Fit C ctx w h qs.val.length r.2.2 h := by
  unfold eval.query.machine.Musts.inter_of eval.query.machine.Musts.inter_of_loop
  refine post_bind (P := fun q => match q with
    | (_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, _, need) =>
      NeedOr need (Full (held w h + qs.val.length)) ∧ Fit C ctx w h qs.val.length { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k, table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is, made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1, named := np, met := mm, ways := w1, walk_index := pi, walks := v6, globals := kt, global_sets := v7 } h) ?_ ?_
  · refine post_loop (fun q => match q with
      | (_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, _, need, j) =>
        j.val ≤ qs.val.length ∧ NeedOr need (Full (held w h + qs.val.length)) ∧
          Fit C ctx w h j.val { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k, table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is, made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1, named := np, met := mm, ways := w1, walk_index := pi, walks := v6, globals := kt, global_sets := v7 } h) ⟨Nat.zero_le _, (fun _ h => by cases h), .refl hw _⟩ ?_
    rintro ⟨_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, acc, need, j⟩ ⟨hj, hn, hf⟩
    dsimp only at hf ⊢
    have hw1 := hf.caps
    unfold eval.query.machine.Musts.inter_of_loop.body
    cases need with
    | some x => exact post_ok.mpr ⟨hn, hf.mono hj⟩
    | none => size_walk <;> need_end
  · rintro ⟨_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, acc, need⟩ ⟨hn, hf⟩
    cases need with
    | some x => exact post_ok.mpr ⟨hn x rfl, hf⟩
    | none => exact post_ok.mpr ⟨trivial, hf⟩

theorem eval_query_machine_Musts_branch_set (hw : Held C ctx w h) (ms : eval.query.machine.Musts)
    (f : Usize) (b : ir.program.Branch) (rest : eval.query.machine.KeySet) :
    Post (eval.query.machine.Musts.branch_set ms w f b rest) fun r =>
      OnStop r.1 (Full (held w h + 2)) ∧ Fit C ctx w h 2 r.2.2 h := by
  unfold eval.query.machine.Musts.branch_set
  world_auto

theorem eval_query_machine_Musts_choose_set_loop (hw : Held C ctx w h) (ms : eval.query.machine.Musts)
    (f : Usize) (bs : Slice ir.program.Branch) (acc : eval.query.machine.KeySet) :
    Post (eval.query.machine.Musts.choose_set_loop ms w f bs acc none 0#usize) fun q => match q with
      | (_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, _, need) =>
        NeedOr need (Full (held w h + bs.val.length * 2)) ∧ Fit C ctx w h (bs.val.length * 2) { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k, table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is, made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1, named := np, met := mm, ways := w1, walk_index := pi, walks := v6, globals := kt, global_sets := v7 } h := by
  unfold eval.query.machine.Musts.choose_set_loop
  refine post_loop (fun q => q.2.2.2.2.val ≤ bs.val.length ∧
    NeedOr q.2.2.2.1 (Full (held w h + bs.val.length * 2)) ∧
      Fit C ctx w h (q.2.2.2.2.val * 2) q.2.1 h) ⟨Nat.zero_le _, (fun _ h => by cases h), .refl hw _⟩ ?_
  rintro ⟨ms1, w1, v, need, j⟩ ⟨hj, hn, hf⟩
  dsimp only at hj hn hf ⊢
  have hw1 := hf.caps
  unfold eval.query.machine.Musts.choose_set_loop.body
  cases need with
  | some x => exact post_ok.mpr ⟨hn, hf.mono (by omega)⟩
  | none => size_walk <;> need_end

/-- **`Musts::choose_set`** -/
theorem eval_query_machine_Musts_choose_set (hw : Held C ctx w h) (ms : eval.query.machine.Musts)
    (f d : Usize) (bs : Slice ir.program.Branch) :
    Post (eval.query.machine.Musts.choose_set ms w f d bs) fun r =>
      OnStop r.1 (Full (held w h + (1 + bs.val.length * 2))) ∧ Fit C ctx w h (1 + bs.val.length * 2) r.2.2 h := by
  unfold eval.query.machine.Musts.choose_set
  refine post_bind (eval_query_machine_Musts_get hw ms _) ?_
  rintro ⟨r, ms1, w1⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  refine post_branch (fun v hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨h1.mono fun f => f.mono (by omega), h2.mono (by omega)⟩)
  refine post_bind (eval_query_machine_Musts_choose_set_loop h2.caps ms1 f bs v) ?_
  rintro ⟨_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, acc, need⟩ ⟨hn, hf⟩
  have e := h2.size
  cases need with
  | some x => exact post_ok.mpr ⟨(hn x rfl).mono fun f => f.mono (by omega), h2.trans hf⟩
  | none => exact post_ok.mpr ⟨trivial, h2.trans hf⟩

/-- **`Musts::lacking`** -/
theorem eval_query_machine_Musts_lacking (hw : Held C ctx w h) (ms : eval.query.machine.Musts)
    (qs : Slice eval.outcome.Place) :
    Post (eval.query.machine.Musts.lacking ms w qs) fun r =>
      OnStop r.1 (Full (held w h + qs.val.length)) ∧ OnOk r.1 (fun v => v.val.length ≤ qs.val.length) ∧
        Fit C ctx w h qs.val.length r.2.2 h := by
  unfold eval.query.machine.Musts.lacking eval.query.machine.Musts.lacking_loop
  refine post_loop (fun x => x.2.2.2.val ≤ qs.val.length ∧ x.2.2.1.val.length ≤ x.2.2.2.val ∧
    Fit C ctx w h x.2.2.2.val x.2.1 h) ⟨Nat.zero_le _, Nat.zero_le _, .refl hw _⟩ ?_
  rintro ⟨ms1, w1, out, j⟩ ⟨hj, ho, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.machine.Musts.lacking_loop.body]
  world_auto

theorem eval_query_machine_insts_of {n i l : Nat} (h : eval.heap.Heap) (r : eval.query.table.Rep)
    (hr : RepIn n h.cells.val i l r) :
    Post (eval.query.machine.insts_of h r) fun v => v.val.length ≤ i := by
  unfold eval.query.machine.insts_of
  cases r with
  | Top p =>
    unfold eval.query.machine.insts_of_loop0
    refine post_loop (fun x => x.1.val.length ≤ x.2.val ∧ x.2.val ≤ p.insts.items.val.length)
      ⟨by simp, by simp⟩ ?_
    rintro ⟨v, k⟩ ⟨h1, h2⟩
    have hr : p.insts.items.val.length ≤ i := hr
    simp only [eval.query.machine.insts_of_loop0.body]
    size_auto
  | Single v => exact post_ok.mpr (by simp)
  | Plain f p =>
    unfold eval.query.machine.insts_of_loop1
    refine post_loop (fun x => x.1.val.length ≤ x.2.val ∧ x.2.val ≤ p.insts.items.val.length)
      ⟨by simp, by simp⟩ ?_
    rintro ⟨v, k⟩ ⟨h1, h2⟩
    have hr : p.insts.items.val.length ≤ i := hr.1
    simp only [eval.query.machine.insts_of_loop1.body]
    size_auto

/-- `member_places` -/
theorem eval_query_machine_member_places (c : eval.context.Ctx) (h : eval.heap.Heap) (js : Slice Usize)
    (l : Usize) :
    Post (eval.query.machine.member_places c h js l) fun r =>
      OnStop r.1 (Full (h.cells.val.length + js.val.length)) ∧ OnOk r.1 (fun v => v.val.length ≤ js.val.length) ∧
        Grew h js.val.length r.2 := by
  unfold eval.query.machine.member_places eval.query.machine.member_places_loop
  refine post_loop (fun x => x.2.2.val ≤ js.val.length ∧ x.2.1.val.length ≤ x.2.2.val ∧
    Grew h x.2.2.val x.1) ⟨Nat.zero_le _, Nat.zero_le _, .refl h⟩ ?_
  rintro ⟨h1, out, j⟩ ⟨hj, ho, hg⟩
  simp only [eval.query.machine.member_places_loop.body, eval.query.machine.add_member]
  size_auto

/-- What the rule of the form of an expression reads at most, the instances of an operand left out. -/
def formLen : ir.program.Node → Nat
  | .And es | .Or es => es.val.length
  | .Choose _ bs _ => 1 + bs.val.length * 2
  | _ => 2

/-- **`Musts::form_set`**, but for a projection. -/
theorem form_set_size (hw : Held C ctx w h) (ms : eval.query.machine.Musts) (p : eval.outcome.Place)
    (wanted : alloc.vec.Vec eval.outcome.Place) {n : ir.program.Node}
    (hn : w.ctx.program.exprs.nodes.val[p.expr.val]? = some n) (hp : ∀ e l ds ty, n ≠ .Project e l ds ty) :
    Post (eval.query.machine.Musts.form_set ms w h p wanted) fun r =>
      OnStop r.1 (Full (held w h + formLen n)) ∧ Fit C ctx w h (formLen n) r.2.2.1 r.2.2.2.1 ∧
        r.2.2.2.2 = wanted := by
  unfold eval.query.machine.Musts.form_set
  refine post_bind (post_true _) fun inst _ => ?_
  rw [Lemma.Link.HeapSpec.vec_index_ok hn, bind_ok]
  cases n with
  | Project e l ds ty => exact absurd rfl (hp e l ds ty)
  | _ => simp only [formLen]; world_auto

/-! ## No call but `World::ensure` finishes a place -/

theorem id_count (w : eval.query.world.World) (p : eval.outcome.Place) :
    Post (eval.query.world.World.id w p) fun r => r.2.finished.val.count true = w.finished.val.count true := by
  unfold eval.query.world.World.id
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun r0 _ => ?_
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr rfl)
  refine post_bind (post_true _) ?_
  rintro ⟨id, pt⟩ -
  unfold eval.query.world.World.id_loop
  refine post_bind (P := fun x => x.1.val.count true = w.finished.val.count true) ?_
    fun ⟨v, v1, v2, v3⟩ h => post_ok.mpr h
  refine post_loop (fun x => x.1.val.count true = w.finished.val.count true) rfl ?_
  rintro ⟨v, v1, v2, v3⟩ h
  simp only [eval.query.world.World.id_loop.body]
  size_walk
  · rename_i _ _ _ _ a ha _ _ _ _ _ _ _ _
    simp only [ha, List.count_append]
    simpa using h
  · exact h

theorem get_count (w : eval.query.world.World) (ms : eval.query.machine.Musts) (q : eval.outcome.Place) :
    Post (eval.query.machine.Musts.get ms w q) fun r =>
      r.2.2.finished.val.count true = w.finished.val.count true := by
  unfold eval.query.machine.Musts.get eval.query.world.World.rule_id
  refine post_bind (P := fun r => r.2.finished.val.count true = w.finished.val.count true)
    (post_bind (id_count w q) ?_) ?_
  · rintro ⟨r, W1⟩ h
    cases r <;> exact post_ok.mpr h
  rintro ⟨r, W1⟩ h
  dsimp only at h ⊢
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr h)
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => ?_
  split
  · exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => post_ok.mpr h
  refine post_bind (post_true _) fun _ _ => ?_
  split
  · refine post_bind (post_true _) fun _ _ => ?_
    split
    · exact post_bind (post_true _) fun ⟨_, _⟩ _ => post_bind (post_true _) fun _ _ =>
        post_bind (post_true _) fun _ _ => post_ok.mpr h
    · exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
        post_bind (post_true _) fun _ _ => post_fail
  · exact post_ok.mpr h

theorem union_of_count (w : eval.query.world.World) (ms : eval.query.machine.Musts) (qs : Slice eval.outcome.Place) :
    Post (eval.query.machine.Musts.union_of ms w qs) fun r =>
      r.2.2.finished.val.count true = w.finished.val.count true := by
  unfold eval.query.machine.Musts.union_of eval.query.machine.Musts.union_of_loop
  refine post_bind (post_true _) fun acc _ => ?_
  refine post_bind (P := fun q => match q with
    | (_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, _, _) => v.val.count true = w.finished.val.count true) ?_ ?_
  · refine post_loop (fun q => match q with
      | (_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, _, _, _) => v.val.count true = w.finished.val.count true) rfl ?_
    rintro ⟨_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, acc, need, j⟩ hf
    dsimp only at hf ⊢
    unfold eval.query.machine.Musts.union_of_loop.body
    cases need with
    | some x => exact post_ok.mpr hf
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      split
      · refine post_bind (post_true _) fun q _ => post_bind (get_count _ _ _) ?_
        rintro ⟨r1, ms1, W1⟩ h1
        exact post_bind (post_true _) fun ⟨acc1, need1⟩ _ => post_bind (post_true _) fun _ _ =>
          post_ok.mpr (h1.trans hf)
      · exact post_ok.mpr hf
  · rintro ⟨_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, acc, need⟩ hf
    cases need <;> exact post_ok.mpr hf

theorem inter_of_count (w : eval.query.world.World) (ms : eval.query.machine.Musts) (qs : Slice eval.outcome.Place) :
    Post (eval.query.machine.Musts.inter_of ms w qs) fun r =>
      r.2.2.finished.val.count true = w.finished.val.count true := by
  unfold eval.query.machine.Musts.inter_of eval.query.machine.Musts.inter_of_loop
  refine post_bind (P := fun q => match q with
    | (_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, _, _) => v.val.count true = w.finished.val.count true) ?_ ?_
  · refine post_loop (fun q => match q with
      | (_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, _, _, _) => v.val.count true = w.finished.val.count true) rfl ?_
    rintro ⟨_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, acc, need, j⟩ hf
    dsimp only at hf ⊢
    unfold eval.query.machine.Musts.inter_of_loop.body
    cases need with
    | some x => exact post_ok.mpr hf
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte]
      split
      · refine post_bind (post_true _) fun q _ => post_bind (get_count _ _ _) ?_
        rintro ⟨r1, ms1, W1⟩ h1
        exact post_bind (post_true _) fun ⟨acc1, need1⟩ _ => post_bind (post_true _) fun _ _ =>
          post_ok.mpr (h1.trans hf)
      · exact post_ok.mpr hf
  · rintro ⟨_, p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, mm, w1, pi, v6, kt, v7, acc, need⟩ hf
    cases need <;> exact post_ok.mpr hf

theorem lacking_count (w : eval.query.world.World) (ms : eval.query.machine.Musts) (qs : Slice eval.outcome.Place) :
    Post (eval.query.machine.Musts.lacking ms w qs) fun r =>
      r.2.2.finished.val.count true = w.finished.val.count true := by
  unfold eval.query.machine.Musts.lacking eval.query.machine.Musts.lacking_loop
  refine post_loop (fun x => x.2.1.finished.val.count true = w.finished.val.count true) rfl ?_
  rintro ⟨ms1, w1, out, j⟩ h
  dsimp only at h ⊢
  unfold eval.query.machine.Musts.lacking_loop.body
  dsimp only
  split
  · refine post_bind (post_true _) fun q _ => post_bind (get_count _ _ _) ?_
    rintro ⟨r1, ms1, W1⟩ h1
    have h1 := h1.trans h
    cases r1 with
    | Ok k => exact post_bind (post_true _) fun _ _ => post_ok.mpr h1
    | Err e =>
      cases e with
      | Need q => exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => post_ok.mpr h1
      | Stop s => exact post_ok.mpr h1
  · exact post_ok.mpr h

/-- `push_needs` -/
theorem eval_query_machine_push_needs (hw : Held C ctx w h) (q : eval.outcome.Place)
    (more : Slice eval.outcome.Place) (st : alloc.vec.Vec Usize) :
    Post (eval.query.machine.push_needs w q more st) fun r =>
      OnErr r.1 (Full (held w h + (more.val.length + 1))) ∧ Fit C ctx w h (more.val.length + 1) r.2.1 h ∧
        r.2.2.val.length ≤ st.val.length + (more.val.length + 1) := by
  unfold eval.query.machine.push_needs eval.query.machine.push_needs_loop
  refine post_loop (fun x => ∃ i, i + x.2.2.val = more.val.length ∧ Fit C ctx w h i x.1 h ∧
    x.2.1.val.length ≤ st.val.length + i) ⟨0, by simp, .refl hw _, Nat.le_refl _⟩ ?_
  rintro ⟨w1, s1, k⟩ ⟨i, hi, hf, hs⟩
  have hw1 := hf.caps
  have e1 := hf.size
  dsimp only at hi hf hs e1 ⊢
  unfold eval.query.machine.push_needs_loop.body
  split
  · refine post_bind (post_spec (Usize.sub_spec (by scalar_tac))) fun k1 hk => ?_
    refine post_bind (post_true _) fun p _ => post_bind (eval_query_world_World_id hw1 p) ?_
    rintro ⟨r, W1⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    refine post_branch (fun id hr => ?_) (fun e hr => ?_) <;> subst hr
    · refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun s2 h3 => post_ok.mpr ⟨i + 1, ?_, hf.trans h2, ?_⟩
      · have := hk.1; scalar_tac
      · simp only [h3, List.length_append, List.length_singleton]; omega
    · exact post_residual (post_ok.mpr ⟨Full.mono h1 (by omega), (hf.trans h2).mono (by omega), by dsimp only; omega⟩)
  · refine post_bind (eval_query_world_World_id hw1 q) ?_
    rintro ⟨r, W1⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    refine post_branch (fun id hr => ?_) (fun e hr => ?_) <;> subst hr
    · refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun s2 h3 => post_ok.mpr ⟨trivial, (hf.trans h2).mono (by omega), ?_⟩
      simp only [h3, List.length_append, List.length_singleton]; omega
    · exact post_residual (post_ok.mpr ⟨Full.mono h1 (by omega), (hf.trans h2).mono (by omega), by dsimp only; omega⟩)

theorem push_needs_count (w : eval.query.world.World) (q : eval.outcome.Place) (more : Slice eval.outcome.Place)
    (st : alloc.vec.Vec Usize) :
    Post (eval.query.machine.push_needs w q more st) fun r =>
      r.2.1.finished.val.count true = w.finished.val.count true := by
  unfold eval.query.machine.push_needs eval.query.machine.push_needs_loop
  refine post_loop (fun x => x.1.finished.val.count true = w.finished.val.count true) rfl ?_
  rintro ⟨w1, s1, k⟩ h
  dsimp only at h ⊢
  unfold eval.query.machine.push_needs_loop.body
  split
  · refine post_bind (post_true _) fun k1 _ => post_bind (post_true _) fun p _ =>
      post_bind (id_count w1 p) ?_
    rintro ⟨r, W1⟩ h1
    refine post_branch (fun id hr => ?_) (fun e hr => ?_) <;> subst hr
    · exact post_bind (post_true _) fun _ _ => post_ok.mpr (h1.trans h)
    · exact post_residual (post_ok.mpr (h1.trans h))
  · refine post_bind (id_count w1 q) ?_
    rintro ⟨r, W1⟩ h1
    refine post_branch (fun id hr => ?_) (fun e hr => ?_) <;> subst hr
    · exact post_bind (post_true _) fun _ _ => post_ok.mpr (h1.trans h)
    · exact post_residual (post_ok.mpr (h1.trans h))

end Lemma.Size
