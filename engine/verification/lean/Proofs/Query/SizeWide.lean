module
public import Proofs.Query.ClosureFollow
public import Proofs.Query.DirectWorld

public import Proofs.Bounds.Round
public import Proofs.Query.WorldWide
public import Proofs.Query.GlobalReads

/-! The sizes of the calls that `close` makes in the world of the requests that widen the request. A call of
`World::ensure` adds something only when its place is not finished yet, and then a made place more is
finished. So what a world holds is counted with what the places that are not finished may still add
(`owed`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Ir.Record

/-- What a world of `P` places may still add for each step of a round (`step`), for each path of the request that it
meets (`path`) and for each retry at its own consumer. -/
structure Rate where
  step : Nat
  path : Nat
  caps : Caps
  parts : Nat
  runs : Nat

variable {C : Caps} {ctx : eval.context.Ctx} {S : Start} {P b : Nat} {rt : Rate} {nodes : List ir.program.Node} {c : Ctx}
  {π : Place} {pi : eval.outcome.Place} {wd wd' : eval.query.world.World} {heap heap' : eval.heap.Heap}
  {ps ps' : List Place}

/-- The widening world between two calls. -/
abbrev Rest (C : Caps) (ctx : eval.context.Ctx) (nodes : List ir.program.Node) (c : Ctx) (S : Start)
    (wd : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) : Prop :=
  Rested C ctx nodes c (wide c) (c.widening c.ann) S wd heap ps

/-- What the widening world holds, and what it may still add in a round. -/
noncomputable abbrev wideDue (c : Ctx) (S : Start) (P : Nat) (rt : Rate) (wd : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) : Nat :=
  held wd heap + weightedSpare (c.widening c.ann) c.ann S rt.caps rt.parts P rt.runs rt.step rt.path wd ps []

/-- What a world holds and may still add: what a round may add, and `b` for each made place that is not
finished. -/
noncomputable def owed (c : Ctx) (S : Start) (P : Nat) (rt : Rate) (b : Nat) (wd : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) : Nat :=
  wideDue c S P rt wd heap ps + (P - wd.finished.val.count true) * b

theorem held_le_owed (wd : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) :
    held wd heap ≤ owed c S P rt b wd heap ps := by
  unfold owed wideDue; omega

/-- What a call of `World::ensure` keeps (`HStep`): it records no global reads. -/
structure GStep (nodes : List ir.program.Node) (wd : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (wd' : eval.query.world.World) (heap' : eval.heap.Heap) (ps' : List Place) : Prop
    extends HStep nodes wd heap ps wd' heap' ps' where
  globals : wd'.globals = wd.globals

theorem GStep.trans {wd'' : eval.query.world.World} {heap'' : eval.heap.Heap} {ps'' : List Place}
    (a : GStep nodes wd heap ps wd' heap' ps') (b : GStep nodes wd' heap' ps' wd'' heap'' ps'') :
    GStep nodes wd heap ps wd'' heap'' ps'' :=
  ⟨a.toHStep.trans b.toHStep, b.globals.trans a.globals⟩

theorem GStep.refl (R : Rest C ctx nodes c S wd heap ps) : GStep nodes wd heap ps wd heap ps :=
  ⟨⟨heapExtends_refl _, R.wf, rfl, rfl, List.prefix_refl _, List.prefix_refl _, fun _ h => h⟩, rfl⟩

/-- What the calls in the widening world need: the bounds of what is made, and what one call of
`World::ensure` adds. -/
structure WideEnv (C : Caps) (ctx : eval.context.Ctx) (nodes : List ir.program.Node) (c : Ctx) (S : Start)
    (P : Nat) (rt : Rate) (b : Nat) : Prop where
  setup : Setup c c.ann
  rep : c.Fits
  step : c.δ = δRust
  table : Late.MadeTable (wide c) c.ann S
  places : ∀ {gs : List Place}, gs.Nodup → (∀ ρ ∈ gs, Late.MadeP (wide c) c.ann S ρ) → gs.length ≤ P
  insts : ∀ {is : List Instance}, is.Nodup → (∀ i ∈ is, Late.MadeI (wide c) c.ann S i) → is.length ≤ C.walk
  one : 1 ≤ b
  ensure : ∀ {wd : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {pi : eval.outcome.Place} {π : Place}, Rest C ctx nodes c S wd heap ps → PlaceRep nodes heap pi π →
    Late.MadeP (wide c) c.ann S π →
    Post (eval.query.world.World.ensure wd heap pi) fun r =>
      OnErr r.1 (Full (wideDue c S P rt wd heap ps + 1)) ∧
        ∀ id, r.1 = .Ok id → ∃ ps', Rest C ctx nodes c S r.2.1 r.2.2 ps' ∧
          GStep nodes wd heap ps r.2.1 r.2.2 ps' ∧ ps'[id.val]? = some π ∧
          r.2.1.finished.val[id.val]? = some true ∧
          wideDue c S P rt r.2.1 r.2.2 ps' ≤ wideDue c S P rt wd heap ps + 1

theorem wideEnv {P I N W L K e t : Nat} (hS : Setup c c.ann) (hrep : c.Fits) (hδ : c.δ = δRust)
    (hs : Seen (wide c) (c.widening c.ann) c.ann S) (B : Bounds (c.widening c.ann) c.ann S P I N W L K)
    (hC : CapsOf C P I ((c.widening c.ann).forms c.ann S) L
      ((c.widening c.ann).elems c.ann S)) (he : NodesWithin nodes c.prog junctionLen e)
    (ht : ∀ k rv, c.req k = some rv → rv.cost ≤ t) :
    WideEnv C ctx nodes c S P ⟨stepAdds C e c.requestPaths t P N W K, metLen W K, C, e, N⟩ 1 where
  setup := hS
  rep := hrep
  step := hδ
  table := hs.table
  places := made_length hs B
  insts {is} hn h := by
    refine le_trans ?_ hC.walk
    rw [← List.toFinset_card_of_nodup hn, ← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (fun a ha => hs.inst (h a (by simpa using ha))) B.insts.1).trans B.insts.2
  one := Nat.le_refl _
  ensure {wd heap ps pi π} R hp hm := by
    refine post_mono (ensure_weighted (n := 0) (stage_wide hS) hrep hδ B hC he ht (fun w' D _ hN _ _ => ?_) R
      wide_calm hp hm) ?_
    · obtain rfl := hN.1 _root_.id
      exact hs
    · rintro ⟨r, W1, heap1⟩ ⟨⟨-, hf⟩, h1, h2⟩
      refine ⟨h1 _root_.id, fun id h => ?_⟩
      obtain ⟨w', ps', -, hN, h3, -, h4, h5, h6, -, h7⟩ := h2 id h
      obtain rfl := hN.1 _root_.id
      exact ⟨ps', h3, ⟨h4, hf.globals⟩, h5, h6, h7 _root_.id⟩

/-- The finished places and one more made place are made places. -/
theorem made_room {w : Late.World} {X : Place → Prop}
    (places : ∀ {gs : List Place}, gs.Nodup → (∀ ρ ∈ gs, X ρ) → gs.length ≤ P)
    (rep : WorldRep nodes c w wd heap ps)
    (made : ∀ (i : Nat) (ρ : Place), ps[i]? = some ρ → wd.finished.val[i]? = some true → X ρ) (hm : X π)
    (hf : ∀ i : Nat, ps[i]? = some π → wd.finished.val[i]? ≠ some true) :
    wd.finished.val.count true + 1 ≤ P := by
  have hl := rep.finishedLen
  rw [← flags_filter ps wd.finished.val (by omega)]
  set gs := ((ps.zip wd.finished.val).filter (·.2)).map (·.1) with hgs
  have hmem : ∀ ρ ∈ gs, ∃ i : Nat, ps[i]? = some ρ ∧ wd.finished.val[i]? = some true := by
    intro ρ hρ
    obtain ⟨⟨σ, x⟩, hx, rfl⟩ := List.mem_map.mp hρ
    obtain ⟨hx, hb⟩ := List.mem_filter.mp hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
    dsimp only at hb h1 h2 ⊢
    subst hb
    exact ⟨i, h1, h2⟩
  have hnd : gs.Nodup := by
    refine rep.table.2.1.sublist ((List.Sublist.map _ List.filter_sublist).trans ?_)
    rw [List.map_fst_zip hl.ge]
  have := places (gs := π :: gs) (List.nodup_cons.mpr ⟨fun h => ?_, hnd⟩) fun ρ hρ => ?_
  · simpa using this
  · obtain ⟨i, h1, h2⟩ := hmem π h
    exact hf i h1 h2
  · rcases List.mem_cons.mp hρ with rfl | hρ
    · exact hm
    · obtain ⟨i, h1, h2⟩ := hmem ρ hρ
      exact made i ρ h1 h2

theorem Rested.room (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    (hm : Late.MadeP (wide c) c.ann S π)
    (hf : ∀ i : Nat, ps[i]? = some π → wd.finished.val[i]? ≠ some true) :
    wd.finished.val.count true + 1 ≤ P :=
  made_room (fun h1 h2 => V.places h1 h2) R.rep R.made hm hf

/-- `World::id` adds nothing, or the place to the table. -/
theorem id_held (wd : eval.query.world.World) (heap : eval.heap.Heap) (p : eval.outcome.Place) :
    Post (eval.query.world.World.id wd p) fun r => OnErr r.1 (Full (held wd heap)) ∧
      (held r.2 heap = held wd heap ∨ r.2.table.places.val = wd.table.places.val ++ [p]) := by
  rw [Lemma.Link.WorldStorage.id_eq]
  refine post_bind (eval_query_table_PlaceTable_len _) fun n hn => post_bind (eval_storage_room _) fun r0 h0 => ?_
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr ⟨Full.mono h0 (by unfold held; omega), .inl rfl⟩)
  refine post_bind (add_recs wd.table p) ?_
  rintro ⟨id, pt⟩ hpt
  dsimp only at hpt ⊢
  refine post_bind (post_true _) ?_
  rintro ⟨v, v1, v2, v3⟩ -
  refine post_ok.mpr ⟨trivial, ?_⟩
  rcases hpt with rfl | ⟨x, -, -, h⟩
  · exact .inl rfl
  · exact .inr h

/-- `World::ensure` of a finished place adds nothing. -/
theorem ensure_finished {w : Late.World} (rep : WorldRep nodes c w wd heap ps) (hp : PlaceRep nodes heap pi π) {i : Nat}
    (hi : ps[i]? = some π) (hf : wd.finished.val[i]? = some true) :
    Post (eval.query.world.World.ensure wd heap pi) fun r => OnErr r.1 (Full (held wd heap)) ∧
      held r.2.1 r.2.2 = held wd heap ∧ r.2.1.finished.val.count true = wd.finished.val.count true ∧
        ∀ ps1, PlaceTableRep nodes r.2.2 r.2.1.table ps1 →
          weightedSpare (c.widening c.ann) c.ann S rt.caps rt.parts P rt.runs rt.step rt.path r.2.1 ps1 [] ≤
            weightedSpare (c.widening c.ann) c.ann S rt.caps rt.parts P rt.runs rt.step rt.path wd ps [] := by
  unfold eval.query.world.World.ensure
  refine post_bind (P := fun r => OnErr r.1 (Full (held wd heap)) ∧
      held r.2.1 r.2.2.1 = held wd heap ∧ r.2.1.finished.val.count true = wd.finished.val.count true ∧
        ∀ ps1, PlaceTableRep nodes r.2.2.1 r.2.1.table ps1 →
          weightedSpare (c.widening c.ann) c.ann S rt.caps rt.parts P rt.runs rt.step rt.path r.2.1 ps1 [] ≤
            weightedSpare (c.widening c.ann) c.ann S rt.caps rt.parts P rt.runs rt.step rt.path wd ps []) ?_ ?_
  swap
  · rintro ⟨r,t,g,⟨⟩⟩ h
    exact post_ok.mpr h
  unfold eval.query.world.World.try_ensure
  simp only [WorldStorage.try_id_eq,Std.bind_assoc,uncurry,bind_ok]
  refine post_bind (post_and (post_spec (WorldId.world_id_core rep.toWorldCore hp)) (post_and (id_held wd heap pi)
    (id_weighted (K0 := rt.step) (M := rt.path) (C := rt.caps) (e := rt.parts) (N := rt.runs) (w₀ := c.widening c.ann) (A := c.ann) (S := S) (P := P)
      rep.toWorldCore hp))) ?_
  rintro ⟨r, W1⟩ ⟨⟨ps1, added, hpre, hlen, hW1, he, hfi, hwt, -, hask, -, hr⟩, ⟨h1, h2⟩, hsp⟩
  dsimp only at hW1 he hfi hr h1 h2 hsp ⊢
  have hcnt : W1.finished.val.count true = wd.finished.val.count true := by
    rw [hfi]; exact count_app_false _ _
  have h2 : held W1 heap = held wd heap := by
    rcases h2 with h | h
    · exact h
    exfalso
    have hl : wd.table.places.val.length = ps.length := rep.table.1.length_eq
    have e1 : W1.table.places.val[ps.length]? = some pi := by rw [h, ← hl]; simp
    obtain ⟨σ, h3, h4⟩ := Lemma.Ir.forall₂_getElem? hW1.table.1 e1
    obtain rfl := Lists.placeFun h4 hp
    have h5 := QueryWays.pre_get hpre hi
    have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp h5).1 hW1.table.2.1).mp (h5.trans h3.symm)
    have := (List.getElem?_eq_some_iff.mp hi).1
    omega
  refine post_branch (fun id hr' => ?_) (fun e hr' => ?_) <;> subst hr'
  swap
  · exact post_residual (post_ok.mpr ⟨h1, h2, hcnt, hsp⟩)
  dsimp only at hr
  refine post_bind (Aeneas_Std_alloc_vec_Vec_index _ _) fun b hb => ?_
  have h5 := QueryWays.pre_get hpre hi
  have e := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp h5).1 hW1.table.2.1).mp (h5.trans hr.symm)
  subst e
  have hb' : b = true := by
    rw [hfi, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1, hf] at hb
    exact (Option.some.inj hb).symm
  subst hb'
  exact post_ok.mpr ⟨trivial, h2, hcnt, hsp⟩

/-- **`World::ensure`** in the widening world: what it adds is owed already. -/
theorem ensure_owed (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    (hp : PlaceRep nodes heap pi π) (hm : Late.MadeP (wide c) c.ann S π) :
    Post (eval.query.world.World.ensure wd heap pi) fun r => OnErr r.1 (Full (owed c S P rt b wd heap ps)) ∧
        ∀ id, r.1 = .Ok id → ∃ ps', Rest C ctx nodes c S r.2.1 r.2.2 ps' ∧
          owed c S P rt b r.2.1 r.2.2 ps' ≤ owed c S P rt b wd heap ps ∧ GStep nodes wd heap ps r.2.1 r.2.2 ps' ∧
          ps'[id.val]? = some π ∧ r.2.1.finished.val[id.val]? = some true ∧
          ((∀ i : Nat, ps[i]? = some π → wd.finished.val[i]? ≠ some true) →
            wd.finished.val.count true < r.2.1.finished.val.count true) := by
  by_cases h : ∃ i : Nat, ps[i]? = some π ∧ wd.finished.val[i]? = some true
  · obtain ⟨i, hi, hf⟩ := h
    refine post_mono (post_and (ensure_finished (S := S) (P := P) (rt := rt) R.rep hp hi hf) (V.ensure R hp hm)) ?_
    rintro ⟨r, W1, heap1⟩ ⟨⟨h1, h2, h3, hsp⟩, -, h4⟩
    dsimp only at h1 h2 h3 h4 hsp ⊢
    refine ⟨OnErr.mono h1 fun h => h.mono (held_le_owed _ _ _), fun id hid => ?_⟩
    obtain ⟨ps', g1, g2, g3, g4, -⟩ := h4 id hid
    have := hsp ps' g1.rep.table
    exact ⟨ps', g1, by unfold owed wideDue; rw [h2, h3]; omega, g2, g3, g4, fun h => absurd hf (h i hi)⟩
  · have h : ∀ i : Nat, ps[i]? = some π → wd.finished.val[i]? ≠ some true := fun i h1 h2 => h ⟨i, h1, h2⟩
    have hroom := Rested.room V R hm h
    have hb : b ≤ (P - wd.finished.val.count true) * b := Nat.le_mul_of_pos_left _ (by omega)
    have hone := V.one
    refine post_mono (V.ensure R hp hm) ?_
    rintro ⟨r, W1, heap1⟩ ⟨h1, h4⟩
    dsimp only at h1 h4 ⊢
    refine ⟨OnErr.mono h1 fun h => h.mono (by unfold owed; omega), fun id hid => ?_⟩
    obtain ⟨ps', g1, g2, g3, g4, g5⟩ := h4 id hid
    have hlt : wd.finished.val.count true < W1.finished.val.count true := by
      refine Globals.count_true_lt g2.finished g4 fun h5 => ?_
      have hl : id.val < ps.length := by
        rw [← R.rep.finishedLen]; exact (List.getElem?_eq_some_iff.mp h5).1
      exact h id.val (QueryWays.pre_get_lt g2.places hl g3) h5
    have hle : (P - W1.finished.val.count true) * b + b ≤ (P - wd.finished.val.count true) * b := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    exact ⟨ps', g1, by unfold owed; omega, g2, g3, g4, fun _ => hlt⟩

/-- What `record` gives of a record. -/
theorem record_owed (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    (hp : PlaceRep nodes heap pi π) (hm : Late.MadeP (wide c) c.ann S π) :
    Post (eval.query.world.World.record wd heap pi) fun r => OnErr r.1 (Full (owed c S P rt b wd heap ps)) ∧
        ∀ q, r.1 = .Ok q → ∃ ps', Rest C ctx nodes c S r.2.1 r.2.2 ps' ∧
          owed c S P rt b r.2.1 r.2.2 ps' ≤ owed c S P rt b wd heap ps ∧ GStep nodes wd heap ps r.2.1 r.2.2 ps' := by
  rw [Lemma.Link.WorldEnsure.record_eq]
  refine post_bind (ensure_owed V R hp hm) ?_
  rintro ⟨r, W1, heap1⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  refine post_branch (fun id hr => ?_) (fun e hr => ?_) <;> subst hr
  · obtain ⟨ps', g1, g2, g3, -⟩ := h2 id rfl
    exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ =>
      post_ok.mpr ⟨trivial, fun _ _ => ⟨ps', g1, g2, g3⟩⟩
  · exact post_residual (post_ok.mpr ⟨h1, fun _ h => by cases h⟩)

theorem changes_owed (V : WideEnv C ctx nodes c S P rt b) (R : Rest C ctx nodes c S wd heap ps)
    (hp : PlaceRep nodes heap pi π) (hm : Late.MadeP (wide c) c.ann S π) :
    Post (Lemma.Link.WorldStorage.directChanges wd heap pi) fun r => OnErr r.1 (Full (owed c S P rt b wd heap ps)) ∧
        ∀ q, r.1 = .Ok q → ∃ ps', Rest C ctx nodes c S r.2.1 r.2.2 ps' ∧
          owed c S P rt b r.2.1 r.2.2 ps' ≤ owed c S P rt b wd heap ps ∧ GStep nodes wd heap ps r.2.1 r.2.2 ps' := by
  obtain ⟨_,complete,_⟩ := spec_imp_exists (record_wide_spec V.setup V.rep V.step R.rep R.wf hp (Late.goodP_whole.mp hm.1))
  rw [Lemma.Link.WorldStorage.changes_eq complete]
  refine post_bind (record_owed V R hp hm) ?_
  rintro ⟨r, W1, heap1⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  refine post_branch (fun id hr => ?_) (fun e hr => ?_) <;> subst hr
  · exact post_bind (post_true _) fun _ _ => post_ok.mpr ⟨trivial, fun _ _ => h2 id rfl⟩
  · exact post_residual (post_ok.mpr ⟨h1, fun _ h => by cases h⟩)

end Lemma.Size
