module
public import Proofs.Query.StackSize
public import Proofs.Query.DirectWorld

public import Proofs.Query.SizeCompute
public import Proofs.Query.WorldEnsure

/-! What a query may still add. A round finishes the place on top of its stack or puts the places on it that
it needs first, so it takes at most three steps for a place. Beside what each step adds, the paths of the request
are followed once, and a rule runs again only after it asked for a place more. A world that keeps what it met,
what it asked for and what it finished pays for each of these once (`spare`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Size

open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Ir.AbsStep Classical
open Lemma.Link.QueryTable Lemma.Link.HeapSpec Lemma.Link.WorldEnsure Lemma.Ir.Record

variable {C : Caps} {ctx : eval.context.Ctx} {w : Late.World} {w₀ : World} {S : Start} {A : Annotations}
  {P I N W L K : Nat} {nodes : List ir.program.Node} {c : Ctx} {id : Nat}
  {π : Place} {wd wd' : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps ps' : List Place}

/-! ## The places asked for, of all rules -/

/-- The most places that the rule of the place of an id asks for. -/
noncomputable def askCap (w₀ : World) (A : Annotations) (S : Start) (ps : List Place) (i : Nat) : Nat :=
  (ps[i]?.map fun π => (w₀.asked A S π).ncard).getD 0

theorem askCap_at (h : ps[id]? = some π) : askCap w₀ A S ps id = (w₀.asked A S π).ncard := by
  simp [askCap, h]

/-- The places that the rule of the place of an id asked for: all that it may, once the place is finished. -/
noncomputable def askedFor (w₀ : World) (A : Annotations) (S : Start) (wd : eval.query.world.World)
    (ps : List Place) (i : Nat) : Nat :=
  if wd.finished.val[i]? = some true then askCap w₀ A S ps i else min (askedAt wd i) (askCap w₀ A S ps i)

/-- The places that the rules of a world asked for, counted for each rule on its own. -/
noncomputable def asksDone (w₀ : World) (A : Annotations) (S : Start) (wd : eval.query.world.World)
    (ps : List Place) : Nat :=
  ∑ i ∈ Finset.range ps.length, askedFor w₀ A S wd ps i

theorem askedFor_le (i : Nat) : askedFor w₀ A S wd ps i ≤ askCap w₀ A S ps i := by
  unfold askedFor; split
  · exact Nat.le_refl _
  · exact Nat.min_le_right _ _

/-- Counts for the ids of made places that are below the caps are together at most all that is asked for. -/
theorem sum_asks (hn : ps.Nodup) (hf : {π | MadeP w₀ A S π}.Finite) {g : Nat → Nat}
    (h1 : ∀ i, g i ≤ askCap w₀ A S ps i) (h2 : ∀ i π, ps[i]? = some π → g i ≠ 0 → MadeP w₀ A S π) :
    ∑ i ∈ Finset.range ps.length, g i ≤ w₀.asks A S := by
  have e : w₀.asks A S = ∑ π ∈ hf.toFinset, (w₀.asked A S π).ncard := by
    unfold World.asks
    exact finsum_mem_eq_finite_toFinset_sum _ hf
  rw [e, ← Finset.sum_filter_ne_zero]
  set F := (Finset.range ps.length).filter fun i => g i ≠ 0 with hF
  let f : Option Place → Nat := fun o => (o.map fun π => (w₀.asked A S π).ncard).getD 0
  have hinj : ∀ i ∈ F, ∀ j ∈ F, ps[i]? = ps[j]? → i = j := fun i hi j _ h =>
    (List.Nodup.getElem?_inj (by simpa using (Finset.mem_filter.mp hi).1) hn).mp h
  calc ∑ i ∈ F, g i ≤ ∑ i ∈ F, f ps[i]? := Finset.sum_le_sum fun i _ => h1 i
    _ = ∑ o ∈ F.image (ps[·]?), f o := (Finset.sum_image (f := f) hinj).symm
    _ ≤ ∑ o ∈ hf.toFinset.image some, f o := by
      refine Finset.sum_le_sum_of_subset fun o ho => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
      obtain ⟨hi, hg⟩ := Finset.mem_filter.mp hi
      have hp := List.getElem?_eq_getElem (Finset.mem_range.mp hi)
      rw [hp]
      exact Finset.mem_image_of_mem _ ((hf.mem_toFinset).mpr (h2 i _ hp hg))
    _ = ∑ π ∈ hf.toFinset, (w₀.asked A S π).ncard := by
      rw [Finset.sum_image fun a _ b _ h => Option.some.inj h]
      rfl

/-- A step for the place of `id` that asks for `d` places more, or finishes it: what was asked for and what is
finished stays. -/
structure Gains (d id : Nat) (wd wd' : eval.query.world.World) : Prop where
  asked : ∀ i, wd'.finished.val[i]? = some true ∨ askedAt wd i ≤ askedAt wd' i
  finished : ∀ i : Nat, wd.finished.val[i]? = some true → wd'.finished.val[i]? = some true
  more : wd'.finished.val[id]? = some true ∨ askedAt wd id + d ≤ askedAt wd' id

/-- A call keeps what was asked for and what is finished. -/
structure Keeps (wd wd' : eval.query.world.World) : Prop where
  asked : ∀ i, askedAt wd i ≤ askedAt wd' i
  finished : ∀ i : Nat, wd.finished.val[i]? = some true → wd'.finished.val[i]? = some true

theorem Keeps.refl (wd : eval.query.world.World) : Keeps wd wd := ⟨fun _ => Nat.le_refl _, fun _ h => h⟩

theorem Keeps.trans {wd'' : eval.query.world.World} (a : Keeps wd wd') (b : Keeps wd' wd'') : Keeps wd wd'' :=
  ⟨fun i => (a.asked i).trans (b.asked i), fun i h => b.finished i (a.finished i h)⟩

theorem Gains.keeps {d : Nat} {wd'' : eval.query.world.World} (a : Gains d id wd wd') (b : Keeps wd' wd'') :
    Gains d id wd wd'' :=
  ⟨fun i => (a.asked i).imp (b.finished i) fun h => h.trans (b.asked i),
    fun i h => b.finished i (a.finished i h), a.more.imp (b.finished _) fun h => h.trans (b.asked _)⟩

theorem askCap_mono (hp : ps <+: ps') {i : Nat} (hi : i < ps.length) :
    askCap w₀ A S ps' i = askCap w₀ A S ps i := by
  unfold askCap
  rw [QueryWays.pre_get hp (List.getElem?_eq_getElem hi), List.getElem?_eq_getElem hi]

/-- What was asked for grows by what a step asks for. -/
theorem asksDone_gain {d : Nat} (hp : ps <+: ps') (hi : id < ps.length) (hf : wd.finished.val[id]? ≠ some true)
    (hd : askedAt wd id + d ≤ askCap w₀ A S ps id) (G : Gains d id wd wd') :
    asksDone w₀ A S wd ps + d ≤ asksDone w₀ A S wd' ps' := by
  unfold asksDone
  have e : d = ∑ i ∈ Finset.range ps.length, if i = id then d else 0 := by
    rw [Finset.sum_ite_eq' (Finset.range ps.length) id fun _ => d, ite_eq_left (Finset.mem_range.mpr hi)]
  conv_lhs => rw [e, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun i hi' => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono hp.length_le))
  have hi' := Finset.mem_range.mp hi'
  by_cases h : i = id
  · subst h
    rw [ite_eq_left rfl]
    unfold askedFor
    rw [ite_eq_right hf, askCap_mono hp hi', Nat.min_eq_left (by omega)]
    split
    · exact hd
    · rename_i h1
      have := G.more.resolve_left h1
      omega
  · rw [ite_eq_right h, Nat.add_zero]
    unfold askedFor
    rw [askCap_mono hp hi']
    split
    · rename_i h1
      rw [ite_eq_left (G.finished i h1)]
    · split
      · exact Nat.min_le_right _ _
      · rename_i h1
        have := (G.asked i).resolve_left h1
        omega

theorem asksDone_keeps (hp : ps <+: ps') (G : Keeps wd wd') :
    asksDone w₀ A S wd ps ≤ asksDone w₀ A S wd' ps' := by
  unfold asksDone
  refine (Finset.sum_le_sum fun i hi' => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.range_mono hp.length_le))
  have hi' := Finset.mem_range.mp hi'
  unfold askedFor
  rw [askCap_mono hp hi']
  split
  · rename_i h1
    rw [ite_eq_left (G.finished i h1)]
  · have := G.asked i
    split <;> omega

/-- What was asked for, and what a step asks for, is at most all that the rules may ask for. -/
theorem asksDone_le {d : Nat} (hn : ps.Nodup) (hf : {π | MadeP w₀ A S π}.Finite)
    (hm : ∀ i π, ps[i]? = some π → wd.finished.val[i]? = some true ∨ askedAt wd i ≠ 0 → MadeP w₀ A S π)
    (hπ : ps[id]? = some π) (hmπ : MadeP w₀ A S π) (hfin : wd.finished.val[id]? ≠ some true)
    (hd : askedAt wd id + d ≤ askCap w₀ A S ps id) : asksDone w₀ A S wd ps + d ≤ w₀.asks A S := by
  have hi := (List.getElem?_eq_some_iff.mp hπ).1
  have e : d = ∑ i ∈ Finset.range ps.length, if i = id then d else 0 := by
    rw [Finset.sum_ite_eq' (Finset.range ps.length) id fun _ => d, ite_eq_left (Finset.mem_range.mpr hi)]
  unfold asksDone
  conv_lhs => rw [e, ← Finset.sum_add_distrib]
  refine sum_asks hn hf (fun i => ?_) fun i σ hσ hg => ?_
  · by_cases h : i = id
    · subst h
      rw [ite_eq_left rfl]
      unfold askedFor
      rw [ite_eq_right hfin, Nat.min_eq_left (by omega)]
      exact hd
    · rw [ite_eq_right h]; exact askedFor_le i
  · by_cases h : i = id
    · subst h
      cases hπ.symm.trans hσ
      exact hmπ
    · rw [ite_eq_right h, Nat.add_zero] at hg
      refine hm i σ hσ ?_
      unfold askedFor at hg
      split at hg
      · rename_i h1; exact .inl h1
      · exact .inr fun h0 => hg (by rw [h0, Nat.zero_min])

theorem asksDone_top (hn : ps.Nodup) (hf : {π | MadeP w₀ A S π}.Finite)
    (hm : ∀ i π, ps[i]? = some π → wd.finished.val[i]? = some true ∨ askedAt wd i ≠ 0 → MadeP w₀ A S π) :
    asksDone w₀ A S wd ps ≤ w₀.asks A S := by
  unfold asksDone
  refine sum_asks hn hf askedFor_le fun i σ hσ hg => hm i σ hσ ?_
  unfold askedFor at hg
  split at hg
  · rename_i h1; exact .inl h1
  · exact .inr fun h0 => hg (by rw [h0, Nat.zero_min])

/-! ## The steps of a round -/

/-- Whether the place on top of the stack waits. -/
def headWaits (wd : eval.query.world.World) (st : List Nat) : Nat :=
  if ∃ i, st.head? = some i ∧ wd.waiting.val[i]? = some true then 1 else 0

theorem headWaits_le (wd : eval.query.world.World) (st : List Nat) : headWaits wd st ≤ 1 := by
  unfold headWaits; split <;> omega

/-- The steps that a round still takes at most. -/
def stepsLeft (P : Nat) (wd : eval.query.world.World) (st : List Nat) : Nat :=
  3 * (P - wd.finished.val.count true) - wd.waiting.val.count true + headWaits wd st

/-- What a world may still add in a round with the places `st` on its stack: `K` a step, `M` a path of the request
that it did not meet, and `J` a place that a rule may still ask for. -/
noncomputable def spare (w₀ : World) (A : Annotations) (S : Start) (P K M J : Nat) (wd : eval.query.world.World)
    (ps : List Place) (st : List Nat) : Nat :=
  stepsLeft P wd st * K + (P - wd.met.entries.val.length) * M + (w₀.asks A S - asksDone w₀ A S wd ps) * J

theorem spare_step {st st' : List Nat} {k M J g d : Nat} (hs : stepsLeft P wd' st' < stepsLeft P wd st)
    (hg : g ≤ P - wd.met.entries.val.length)
    (hm : wd.met.entries.val.length + g ≤ wd'.met.entries.val.length)
    (hd : asksDone w₀ A S wd ps + d ≤ asksDone w₀ A S wd' ps') (ht : asksDone w₀ A S wd' ps' ≤ w₀.asks A S) :
    k + g * M + d * J + spare w₀ A S P k M J wd' ps' st' ≤ spare w₀ A S P k M J wd ps st := by
  unfold spare
  have h1 := Nat.mul_le_mul_right k (show 1 + stepsLeft P wd' st' ≤ stepsLeft P wd st by omega)
  have h2 := Nat.mul_le_mul_right M (show g + (P - wd'.met.entries.val.length) ≤
    P - wd.met.entries.val.length by omega)
  have h3 := Nat.mul_le_mul_right J (show d + (w₀.asks A S - asksDone w₀ A S wd' ps') ≤
    w₀.asks A S - asksDone w₀ A S wd ps by omega)
  rw [Nat.add_mul] at h1 h2 h3
  omega

theorem spare_stop {st : List Nat} {k M J g d : Nat} (hs : 1 ≤ stepsLeft P wd st)
    (hg : g ≤ P - wd.met.entries.val.length) (hd : asksDone w₀ A S wd ps + d ≤ w₀.asks A S) :
    k + g * M + d * J ≤ spare w₀ A S P k M J wd ps st := by
  unfold spare
  have h1 := Nat.mul_le_mul_right k hs
  have h2 := Nat.mul_le_mul_right M hg
  have h3 := Nat.mul_le_mul_right J (show d ≤ w₀.asks A S - asksDone w₀ A S wd ps by omega)
  omega

/-- What a world that keeps more may still add is less. -/
theorem spare_keeps {k M J : Nat} {st st' : List Nat} (hs : stepsLeft P wd' st' ≤ stepsLeft P wd st)
    (hm : wd.met.entries.val.length ≤ wd'.met.entries.val.length) (hp : ps <+: ps') (G : Keeps wd wd') :
    spare w₀ A S P k M J wd' ps' st' ≤ spare w₀ A S P k M J wd ps st := by
  unfold spare
  have h1 := Nat.mul_le_mul_right k hs
  have h2 := Nat.mul_le_mul_right M (show P - wd'.met.entries.val.length ≤ P - wd.met.entries.val.length by omega)
  have h3 := asksDone_keeps (w₀ := w₀) (A := A) (S := S) hp G
  have h3 := Nat.mul_le_mul_right J (show w₀.asks A S - asksDone w₀ A S wd' ps' ≤
    w₀.asks A S - asksDone w₀ A S wd ps by omega)
  omega

/-! ## What is kept -/

theorem askedAt_prefix (h : wd.asked.val <+: wd'.asked.val) (i : Nat) : askedAt wd i ≤ askedAt wd' i := by
  unfold askedAt
  cases hv : wd.asked.val[i]? with
  | none => exact Nat.zero_le _
  | some v => rw [QueryWays.pre_get h hv]

theorem pad_keeps (t : eval.query.table.PlaceTable) (f v1 : alloc.vec.Vec Bool)
    (v2 : alloc.vec.Vec eval.query.table.Record) (v3 : alloc.vec.Vec (alloc.vec.Vec eval.outcome.Place)) :
    Post (Lemma.Link.WorldStorage.pad t f v1 v2 v3) fun r =>
      f.val <+: r.1.val ∧ v3.val <+: r.2.2.2.val := by
  unfold Lemma.Link.WorldStorage.pad
  refine post_bind (post_true _) fun i1 _ => ?_
  split
  · refine post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun v4 h4 => post_bind (post_true _) fun v5 _ =>
      post_bind (post_true _) fun x _ => post_bind (post_true _) fun v6 _ =>
      post_bind (Aeneas_Std_alloc_vec_Vec_push _ _) fun v7 h7 => post_ok.mpr ⟨?_, ?_⟩
    · dsimp only; rw [h4]; exact List.prefix_append _ _
    · dsimp only; rw [h7]; exact List.prefix_append _ _
  · exact post_ok.mpr ⟨List.prefix_rfl, List.prefix_rfl⟩

theorem id_keeps (wd : eval.query.world.World) (p : eval.outcome.Place) :
    Post (eval.query.world.World.id wd p) fun r => Keeps wd r.2 := by
  rw [Lemma.Link.WorldStorage.id_eq]
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun r0 _ => ?_
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr (.refl _))
  refine post_bind (post_true _) ?_
  rintro ⟨id, pt⟩ -
  refine post_bind (pad_keeps _ _ _ _ _) ?_
  rintro ⟨v, v1, v2, v3⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  exact post_ok.mpr ⟨askedAt_prefix h2, fun i h => QueryWays.pre_get h1 h⟩

theorem push_need_keeps (wd : eval.query.world.World) (p : eval.outcome.Place) :
    Post (eval.query.world.World.push_need Lemma_irEvalQueryWorldRoundBuffer wd p ()) fun r => Keeps wd r.2.1 := by
  unfold eval.query.world.World.push_need
  rw [WorldStorage.try_id_eq,Std.bind_assoc]
  refine post_bind (id_keeps wd p) ?_
  rintro ⟨r, W1⟩ h1
  dsimp only at h1 ⊢
  simp only [uncurry,bind_ok]
  refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
  swap
  · exact post_residual (post_ok.mpr h1)
  refine post_bind (post_true _) fun b _ => ?_
  split
  · exact post_bind (post_true _) fun _ _ => post_bind (post_true _) fun _ _ => post_bind (post_true _)
      fun _ _ => post_fail
  · refine post_bind (eval_query_ways_NeedStack_try_push _ _) ?_
    rintro ⟨r,ns,⟨⟩⟩ hr
    change r = _ at hr
    subst r
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    exact post_ok.mpr ⟨h1.asked, h1.finished⟩

theorem push_needs_keeps (wd : eval.query.world.World) (p : eval.outcome.Place) :
    Post (eval.query.world.World.push_needs Lemma_irEvalQueryWorldRoundBuffer wd p ()) fun r => Keeps wd r.2.1 := by
  unfold eval.query.world.World.push_needs
  simp only [Lemma_irPlanTypingSlot.store,Lemma_irEvalQueryWorldRunBuffer.extend_places,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun all _ => ?_
  unfold eval.query.world.World.push_needs_loop
  refine post_loop (fun x => Keeps wd x.1) ⟨fun _ => Nat.le_refl _, fun _ h => h⟩ ?_
  rintro ⟨W1, ⟨⟩, k⟩ h1
  unfold eval.query.world.World.push_needs_loop.body
  dsimp only at h1 ⊢
  split
  · refine post_bind (post_true _) fun _ _ => post_bind (post_true _) fun q _ => ?_
    refine post_bind (push_need_keeps W1 q) ?_
    rintro ⟨r, W2, ⟨⟩⟩ h2
    dsimp only at h2 ⊢
    refine post_branch (fun o hr => ?_) (fun e hr => ?_) <;> subst hr
    · exact post_ok.mpr (h1.trans h2)
    · exact post_residual (post_ok.mpr (h1.trans h2))
  · exact post_ok.mpr h1

end Lemma.Size
