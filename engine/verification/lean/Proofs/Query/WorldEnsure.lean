module

public import Proofs.Query.WorldRep
public import Proofs.Query.WorldId
public import Proofs.Query.WorldRepMono
public import Proofs.Query.NeedStack
public import Proofs.Query.WorldCompute
public import Proofs.Query.WorldCompare

/-! **`World::ensure`** (`world.rs`): the exact record of a place and of every place it needs, on
demand. The places under way are on a stack (`NeedStack`). `compute` of the place on top gives its
record, or the places it needs first, which are below it in the order of the demand `ν`. So no place
needs itself, and a round ends: each step finishes a place, or starts one, or puts a place on top that
is below the top before it. In the world of the requests that widen the request one round is enough
(`World::compare`). Over the requests that a plan may accept a round makes the record of every place
read late, and another round follows when a late read takes something new from one of them
(`Making.grew`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open plan.occurrences.Direct.Insts

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Link.NeedStackSpec
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Rank
open Lemma.Link.WorldId (from_err world_id_core getElem?_rep_false)

/-! ## Flags -/

/-- A loop whose ghost state gets smaller with every step. -/
theorem loop_ghost {α β δ : Type} {r : δ → δ → Prop} (hwf : WellFounded r)
    (inv : α → δ → Prop) (post : β → Prop) (body : α → Result (ControlFlow α β))
    (hBody : ∀ x d, inv x d → body x ⦃ y =>
      match y with
      | .done z => post z
      | .cont x' => ∃ d', inv x' d' ∧ r d' d ⦄) :
    ∀ d x, inv x d → loop body x ⦃ post ⦄ := by
  intro d
  induction d using hwf.induction with
  | _ d ih =>
    intro x hx
    unfold loop
    apply WP.spec_bind (hBody x d hx)
    intro y hy
    cases y with
    | done z => simpa using hy
    | cont x' =>
      obtain ⟨d', h', hr⟩ := hy
      exact ih d' hr x' h'

theorem getElem?_app_false {xs : List Bool} {k i : Nat} {b : Bool} (h : xs[i]? = some b) :
    (xs ++ List.replicate k false)[i]? = some b := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem getElem?_set_bool {xs : List Bool} {i j : Nat} {b : Bool} (h : i < xs.length) :
    (xs.set i b)[j]? = if i = j then some b else xs[j]? := by
  rw [List.getElem?_set]
  split
  · simp
  · rfl

theorem count_app_false (xs : List Bool) (k : Nat) :
    (xs ++ List.replicate k false).count true = xs.count true := by
  rw [List.count_append, List.count_replicate]
  simp

theorem count_set_true {xs : List Bool} {i : Nat} (h : xs[i]? = some false) :
    (xs.set i true).count true = xs.count true + 1 := by
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.count_set hi, hv]
  simp

theorem count_set_le {xs : List Bool} {i : Nat} :
    xs.count true ≤ ((xs.set i true).set i false).count true + 1 := by
  rw [List.set_set]
  by_cases h : i < xs.length
  · have h1 := List.getElem_cons_drop h
    have h2 := List.take_append_drop i xs
    rw [List.set_eq_take_append_cons_drop, ite_eq_left h]
    conv_lhs => rw [← h2, ← h1]
    simp only [List.count_append, List.count_cons]
    split <;> split <;> omega
  · rw [List.set_eq_of_length_le (by omega)]
    omega

theorem set_same {xs : List Bool} {i : Nat} {b : Bool} (h : xs[i]? = some b) : xs.set i b = xs := by
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp h
  subst hv
  exact List.set_getElem_self hi

/-! ## The state of a round -/

/-- **What a round made so far** (`World::made`), over the places `C` that were finished before it:
the finished places are those of `C` and those made, each made once; what a record made reads is among
the places of the round; and the flag `changed` is set exactly when the round found something new. -/
structure Making (c : Ctx) (w : Late.World) (C : Place → Prop) (W : eval.query.world.World)
    (ps : List Place) : Prop where
  flags : ∀ (i : Nat) (ρ : Place), ps[i]? = some ρ →
    (W.finished.val[i]? = some true ↔ C ρ ∨ i ∈ W.made.val.map (·.val))
  old : ∀ ρ, C ρ → ρ ∈ ps
  made : ∀ i ∈ W.made.val.map (·.val), ∃ ρ, ps[i]? = some ρ ∧ ¬ C ρ ∧ Late.GoodP w c.ann ρ ∧
    (w.cut → Covered w W ps ρ) ∧ (w.cut → W.changed = false → CalmAt w ρ)
  nodup : (W.made.val.map (·.val)).Nodup
  grew : W.changed = true → w.cut ∧ ∃ i ∈ W.made.val.map (·.val), ∃ ρ, ps[i]? = some ρ ∧ GrewAt w ρ

theorem Making.length {c : Ctx} {w : Late.World} {C : Place → Prop} {W : eval.query.world.World}
    {ps : List Place} (K : Making c w C W ps) : W.made.val.length ≤ ps.length := by
  have := nodup_lt_length K.nodup (n := ps.length) fun i hi => by
    obtain ⟨ρ, h, -⟩ := K.made i hi
    exact (List.getElem?_eq_some_iff.mp h).1
  simpa using this

/-- `Making` is about the finished places, those made, those read late and the flag `changed`. -/
theorem Making.same {c : Ctx} {w : Late.World} {C : Place → Prop} {W W' : eval.query.world.World}
    {ps : List Place} (K : Making c w C W ps) (hf : W'.finished = W.finished) (hm : W'.made = W.made)
    (hc : W'.changed = W.changed) (hl : W'.later = W.later) : Making c w C W' ps := by
  refine ⟨by rw [hf, hm]; exact K.flags, K.old, ?_, by rw [hm]; exact K.nodup, by
    rw [hc, hm]; exact K.grew⟩
  rw [hm, hc]
  intro i hi
  obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := K.made i hi
  exact ⟨ρ, h1, h2, h3, fun h => (h4 h).grow (List.prefix_refl _) (by rw [hl]), h5⟩

/-- More places in the table, none of them finished, and more places read late. -/
theorem Making.pad {c : Ctx} {w : Late.World} {C : Place → Prop} {W W' : eval.query.world.World}
    {ps ps' : List Place} {n : Nat} (K : Making c w C W ps) (hp : ps <+: ps') (hnd : ps'.Nodup)
    (hfl : W.finished.val.length = ps.length)
    (hf : W'.finished.val = W.finished.val ++ List.replicate n false) (hm : W'.made = W.made)
    (hc : W'.changed = W.changed)
    (hl : W.later.items.val.map (·.val) <+: W'.later.items.val.map (·.val)) :
    Making c w C W' ps' := by
  have hlt : ∀ i ∈ W.made.val.map (·.val), i < ps.length := fun i hi => by
    obtain ⟨ρ, h, -⟩ := K.made i hi
    exact (List.getElem?_eq_some_iff.mp h).1
  refine ⟨fun i ρ hi => ?_, fun ρ h => hp.subset (K.old ρ h), ?_, by rw [hm]; exact K.nodup, ?_⟩
  · rw [hf, hm]
    by_cases hil : i < ps.length
    · have hi' := QueryWays.pre_get_lt hp hil hi
      rw [← K.flags i ρ hi', List.getElem?_append_left (by omega)]
    · constructor
      · intro h
        exact absurd (getElem?_rep_false h).1 (by omega)
      · rintro (h | h)
        · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (K.old ρ h)
          have hjl := (List.getElem?_eq_some_iff.mp hj).1
          have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hnd).mp
            (hi.trans (QueryWays.pre_get hp hj).symm)
          omega
        · exact absurd (hlt i h) hil
  · rw [hm, hc]
    intro i hi
    obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := K.made i hi
    exact ⟨ρ, QueryWays.pre_get hp h1, h2, h3, fun h => (h4 h).grow hp hl, h5⟩
  · rw [hm, hc]
    intro h
    obtain ⟨hcut, i, hi, ρ, h1, h2⟩ := K.grew h
    exact ⟨hcut, i, hi, ρ, QueryWays.pre_get hp h1, h2⟩

/-- **The state of a round** with the places `st` under way, top first: each is good and not
finished, the places that wait are on the stack, and a place above one that waits is below it in
the order of the demand. The places `C` were finished before the round. -/
structure RoundRep (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (C : Place → Prop)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place) (st : List Nat) :
    Prop where
  core : WorldCore nodes c w W heap ps
  stack : StackRep W.stack st
  wanted : W.wanted.val = []
  making : Making c w C W ps
  todo : ∀ i ∈ st, ∃ π, ps[i]? = some π ∧ Late.GoodP w c.ann π ∧
    W.finished.val[i]? = some false
  waits : ∀ i, W.waiting.val[i]? = some true → i ∈ st
  chain : st.Pairwise fun i j => W.waiting.val[j]? = some true → ∀ π ρ, ps[i]? = some π →
    ps[j]? = some ρ → ν w c.ann π < ν w c.ann ρ

/-- The id `j` is above the id `i` on the stack `st`. -/
def Above (st : List Nat) (i j : Nat) : Prop := ∃ a b, st = a ++ i :: b ∧ j ∈ a

/-- **What was asked for** (`asked`) while the places `st` are under way: a place asks for each
place once, only a place that waits asks, and each place asked for is finished, or above the
place that asks for it on the stack, or among the places `rest` that are to be put there. -/
def Asked (nodes : List ir.program.Node) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (ps : List Place) (st : List Nat) (rest : List eval.outcome.Place) : Prop :=
  ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), W.asked.val[i]? = some v → v.val.Nodup ∧
    (v.val ≠ [] → W.waiting.val[i]? = some true) ∧
    ∀ p ∈ v.val, Finished nodes W heap ps p ∨ p ∈ rest ∨
      ∃ (ρ : Place) (j : Nat), PlaceRep nodes heap p ρ ∧ ps[j]? = some ρ ∧ Above st i j

theorem Finished.keep {nodes : List ir.program.Node}
    {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    (he : HeapExtends heap heap') (hp : ps <+: ps')
    (hf : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    {p : eval.outcome.Place} (h : Finished nodes W heap ps p) : Finished nodes W' heap' ps' p := by
  obtain ⟨ρ, i, h1, h2, h3⟩ := h
  exact ⟨ρ, i, heapExtends_place he h1, QueryWays.pre_get hp h2, hf i h3⟩

theorem above_head {i j : Nat} {l : List Nat} (hnd : (i :: l).Nodup) : ¬ Above (i :: l) i j := by
  rintro ⟨a, b, h, hj⟩
  cases a with
  | nil => cases hj
  | cons x a =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (List.nodup_cons.mp hnd).1 (by simp)

theorem above_tail {t i j : Nat} {l : List Nat} (h : Above (t :: l) i j) :
    j = t ∨ Above l i j := by
  obtain ⟨a, b, h, hj⟩ := h
  cases a with
  | nil => cases hj
  | cons x a =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rcases List.mem_cons.mp hj with h | h
    · exact Or.inl h
    · exact Or.inr ⟨a, b, rfl, h⟩

/-- An id put on top, taken from where it was: what was above another id still is. -/
theorem above_move {t i j : Nat} {l : List Nat} (hi : i ≠ t) (h : Above l i j) :
    Above (t :: l.erase t) i j := by
  obtain ⟨a, b, rfl, hj⟩ := h
  by_cases ht : t ∈ a
  · refine ⟨t :: a.erase t, b, by rw [List.erase_append_left _ ht]; rfl, ?_⟩
    by_cases hjt : j = t
    · exact hjt ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hjt).mpr hj)
  · refine ⟨t :: a, b.erase t, ?_, List.mem_cons_of_mem _ hj⟩
    rw [List.erase_append_right _ ht, List.erase_cons_tail (by simpa using hi)]
    rfl

theorem above_top {t i : Nat} {l : List Nat} (hi : i ≠ t) (h : i ∈ l) :
    Above (t :: l.erase t) i t := by
  obtain ⟨a, b, hab⟩ := List.append_of_mem ((List.mem_erase_of_ne hi).mpr h)
  exact ⟨t :: a, b, by rw [hab]; rfl, List.mem_cons_self⟩

/-- The order of the demand of a stack whose places and flags grow. -/
theorem chain_mono {w : Late.World} {A : Annotations} {st : List Nat} {ps ps' : List Place}
    {f f' : List Bool} (h : st.Pairwise fun i j => f[j]? = some true → ∀ π ρ, ps[i]? = some π →
      ps[j]? = some ρ → ν w A π < ν w A ρ) (hlt : ∀ i ∈ st, i < ps.length) (hp : ps <+: ps')
    (hf : ∀ j ∈ st, f'[j]? = some true → f[j]? = some true) :
    st.Pairwise fun i j => f'[j]? = some true → ∀ π ρ, ps'[i]? = some π → ps'[j]? = some ρ →
      ν w A π < ν w A ρ := by
  have hback : ∀ i ∈ st, ∀ π, ps'[i]? = some π → ps[i]? = some π := by
    intro i hi π hπ
    obtain ⟨qs, rfl⟩ := hp
    rwa [List.getElem?_append_left (hlt i hi)] at hπ
  exact h.imp_of_mem fun hi hj hR hw π ρ hπ hρ =>
    hR (hf _ hj hw) π ρ (hback _ hi π hπ) (hback _ hj ρ hρ)

theorem RoundRep.lt {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {C : Place → Prop}
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {st : List Nat}
    (R : RoundRep nodes c w C W heap ps st) : ∀ i ∈ st, i < ps.length := by
  intro i hi
  obtain ⟨π, hπ, -⟩ := R.todo i hi
  exact (List.getElem?_eq_some_iff.mp hπ).1

/-- **More places in the table**: `n` more, not finished and not waiting; the context, the kind and
the ways are kept. -/
structure Pad (W : eval.query.world.World) (ps : List Place) (W' : eval.query.world.World)
    (ps' : List Place) (n : Nat) : Prop where
  places : ps <+: ps'
  len : ps'.length = ps.length + n
  ctx : W'.ctx = W.ctx
  kind : W'.kind = W.kind
  ways : W'.ways = W.ways
  later : W'.later = W.later
  finished : W'.finished.val = W.finished.val ++ List.replicate n false
  waiting : W'.waiting.val = W.waiting.val ++ List.replicate n false

theorem Pad.trans {W W' W'' : eval.query.world.World} {ps ps' ps'' : List Place} {n m : Nat}
    (a : Pad W ps W' ps' n) (b : Pad W' ps' W'' ps'' m) : Pad W ps W'' ps'' (n + m) :=
  ⟨a.places.trans b.places, by rw [b.len, a.len]; omega, b.ctx.trans a.ctx, b.kind.trans a.kind,
    b.ways.trans a.ways, b.later.trans a.later, by rw [b.finished, a.finished, List.append_assoc, List.replicate_add],
    by rw [b.waiting, a.waiting, List.append_assoc, List.replicate_add]⟩

/-- A place of the longer table at an id of the shorter one is in the shorter one. -/
theorem Pad.back {W W' : eval.query.world.World} {ps ps' : List Place} {n : Nat}
    (a : Pad W ps W' ps' n) {i : Nat} (hi : i < ps.length) {π : Place}
    (h : ps'[i]? = some π) : ps[i]? = some π := by
  obtain ⟨qs, rfl⟩ := a.places
  rwa [List.getElem?_append_left hi] at h

theorem Pad.unfinished {W W' : eval.query.world.World} {ps ps' : List Place} {n : Nat}
    (a : Pad W ps W' ps' n) (hl : W.finished.val.length = ps.length) {ρ : Place}
    (h : ∀ i : Nat, ps[i]? = some ρ → W.finished.val[i]? = some false) {i : Nat}
    (hi : ps'[i]? = some ρ) : W'.finished.val[i]? = some false := by
  rw [a.finished]
  by_cases hil : i < ps.length
  · exact getElem?_app_false (h i (a.back hil hi))
  · have hil' : i < ps'.length := (List.getElem?_eq_some_iff.mp hi).1
    have hlen := a.len
    rw [List.getElem?_append_right (by omega), List.getElem?_replicate, ite_eq_left (by omega)]

section Rounds

variable {nodes : List ir.program.Node} {c : Ctx} {w : Late.World} {C : Place → Prop}

/-- **`World::push_need`**: a place that is below every place that waits goes on top of the
stack. Only the table, the vectors per place and the stack change. -/
theorem push_need_spec {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {st : List Nat} (R : RoundRep nodes c w C W heap ps st) {q : eval.outcome.Place} {ρ : Place}
    (hq : PlaceRep nodes heap q ρ) (hg : Late.GoodP w c.ann ρ)
    (hfin : ∀ i : Nat, ps[i]? = some ρ → W.finished.val[i]? = some false)
    (hlow : ∀ (j : Nat) π, W.waiting.val[j]? = some true → ps[j]? = some π →
      ν w c.ann ρ < ν w c.ann π)
    {qs : List eval.outcome.Place} (hask0 : Asked nodes W heap ps st (qs ++ [q])) :
    eval.query.world.World.push_need Lemma_irEvalQueryWorldRoundBuffer W q () ⦃ r => match r.1 with
      | .Ok _ => ∃ ps' n i, RoundRep nodes c w C r.2.1 heap ps' (i :: st.erase i) ∧
          ps'[i]? = some ρ ∧ Pad W ps r.2.1 ps' n ∧
          Asked nodes r.2.1 heap ps' (i :: st.erase i) qs ∧ n ≤ 1
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.world.World.push_need
  rw [WorldStorage.try_id_eq,Std.bind_assoc]
  refine spec_bind (WorldId.world_id_growth R.core hq) ?_
  rintro ⟨r, W1⟩ ⟨ps1, n, ⟨step,-⟩, hpre, hlen, hW1, he, hf, hwt, -, hask, -, hr⟩
  dsimp only at hW1 he hf hwt hr
  simp only [uncurry,bind_ok]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact hr
  | Ok i =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    dsimp only at hr
    have hil : i.val < ps1.length := (List.getElem?_eq_some_iff.mp hr).1
    have hpad : Pad W ps W1 ps1 n :=
      ⟨hpre, hlen, by rw [he], by rw [he], by rw [he], by rw [he], hf, hwt⟩
    have hnw : W1.waiting.val[i.val]? = some false := by
      cases hb : W1.waiting.val[i.val]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp hb
        rw [hW1.waitingLen] at this
        omega
      | some b =>
        cases b with
        | false => rfl
        | true =>
          exfalso
          rw [hwt] at hb
          obtain ⟨hl, hb⟩ := getElem?_rep_false hb
          rw [R.core.waitingLen] at hl
          exact lt_irrefl _ (hlow i.val ρ hb (hpad.back hl hr))
    rw [vec_index_ok hnw, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hst1 : StackRep W1.stack st := by rw [he]; exact R.stack
    have hroom := hW1.placesRoom
    have hUm := usize_big
    refine spec_bind (push_spec hst1 i (by omega)) ?_
    rintro ⟨rstack,ns,⟨⟩⟩ ⟨hrstack,hns⟩
    dsimp only at hrstack hns
    subst rstack
    simp only [uncurry,bind_ok]
    rw [spec_ok]
    have hfin1 : W1.finished.val[i.val]? = some false :=
      hpad.unfinished R.core.finishedLen hfin hr
    have hsub : ∀ j ∈ st.erase i.val, j ∈ st := fun j hj => List.mem_of_mem_erase hj
    have hlt := R.lt
    have hwb : ∀ j : Nat, W1.waiting.val[j]? = some true → W.waiting.val[j]? = some true := by
      intro j hj
      rw [hwt] at hj
      exact (getElem?_rep_false hj).2
    refine ⟨ps1, n, i.val, ?_, hr, ⟨hpre, hlen, hpad.ctx, hpad.kind, hpad.ways, hpad.later, hf, hwt⟩, ?_, step⟩
    rotate_left
    · intro j v hv
      change W1.asked.val[j]? = some v at hv
      rw [hask] at hv
      by_cases hjl : j < W.asked.val.length
      swap
      · rw [List.getElem?_append_right (by omega)] at hv
        have h := (List.getElem?_eq_some_iff.mp hv).2
        simp only [List.getElem_replicate] at h
        subst h
        simp [alloc.vec.Vec.new]
      · rw [List.getElem?_append_left hjl] at hv
        obtain ⟨h1, h2, h3⟩ := hask0 j v hv
        have hw1 : v.val ≠ [] → W1.waiting.val[j]? = some true := fun h => by
          rw [hwt]; exact getElem?_app_false (h2 h)
        refine ⟨h1, hw1, fun p hp => ?_⟩
        have hne : v.val ≠ [] := fun h => by rw [h] at hp; cases hp
        have hji : j ≠ i.val := by
          rintro rfl
          rw [hnw] at hw1
          cases hw1 hne
        rcases h3 p hp with ⟨σ, k, hσ, hk, hfk⟩ | h | ⟨σ, k, hσ, hk, hab⟩
        · refine Or.inl ⟨σ, k, hσ, QueryWays.pre_get hpre hk, ?_⟩
          show W1.finished.val[k]? = _
          rw [hf]; exact getElem?_app_false hfk
        · rcases List.mem_append.mp h with h | h
          · exact Or.inr (Or.inl h)
          · rw [List.mem_singleton] at h
            subst h
            exact Or.inr (Or.inr ⟨ρ, i.val, hq, hr, above_top hji (R.waits j (h2 hne))⟩)
        · exact Or.inr (Or.inr ⟨σ, k, hσ, QueryWays.pre_get hpre hk, above_move hji hab⟩)
    refine
      { core := { hW1 with }
        stack := hns
        wanted := by rw [he]; exact R.wanted
        making := R.making.pad hpre hW1.table.2.1 R.core.finishedLen hf (by rw [he]) (by rw [he])
          (by rw [he])
        todo := ?_
        waits := ?_
        chain := ?_ }
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨ρ, hr, hg, hfin1⟩
      · obtain ⟨π, h1, h2, h3⟩ := R.todo j (hsub j hj)
        refine ⟨π, QueryWays.pre_get hpre h1, h2, ?_⟩
        show W1.finished.val[j]? = _
        rw [hf]
        exact getElem?_app_false h3
    · intro j hj
      change W1.waiting.val[j]? = some true at hj
      have hne : j ≠ i.val := by
        rintro rfl
        rw [hnw] at hj
        cases hj
      exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hne).mpr (R.waits j (hwb j hj)))
    · refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro j hj hw π σ hπ hσ
        rw [hr] at hπ
        cases hπ
        exact hlow j σ (hwb j hw) (hpad.back (hlt j (hsub j hj)) hσ)
      · exact (chain_mono R.chain hlt hpre fun j _ => hwb j).sublist List.erase_sublist

/-- **`World::push_needs`** of the places that the place `t` under way needs: each goes on the
stack, the first on top. -/
theorem push_needs_spec {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    {st : List Nat} {wd : alloc.vec.Vec eval.outcome.Place}
    (R : RoundRep nodes c w C { W with wanted := alloc.vec.Vec.new eval.outcome.Place } heap ps st)
    (hwd : W.wanted = wd) (hwl : wd.val.length + 1 ≤ Usize.max) {τ : Place}
    (hmin : ∀ (j : Nat) π, W.waiting.val[j]? = some true → ps[j]? = some π →
      ν w c.ann τ ≤ ν w c.ann π)
    {q : eval.outcome.Place} (hall : ∀ x ∈ q :: wd.val, NeedOf nodes c w W heap ps τ x)
    (hask0 : Asked nodes W heap ps st (q :: wd.val)) :
    eval.query.world.World.push_needs Lemma_irEvalQueryWorldRoundBuffer W q () ⦃ r => match r.1 with
      | .Ok _ => ∃ ps' n st', RoundRep nodes c w C r.2.1 heap ps' st' ∧ Pad W ps r.2.1 ps' n ∧
          (∀ i ∈ st, i ∈ st') ∧ Asked nodes r.2.1 heap ps' st' [] ∧
          (∀ i ∈ st', i ∈ st ∨ ∃ ρ, ps'[i]? = some ρ ∧ Late.Within w c.ann τ ρ) ∧
          ∃ i ρ, st'.head? = some i ∧ ps'[i]? = some ρ ∧
            ν w c.ann ρ < ν w c.ann τ
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.world.World.push_needs
  obtain ⟨v0, hv0, hv0v⟩ := spec_imp_exists
    (alloc.vec.Vec.push_spec (alloc.vec.Vec.new eval.outcome.Place) q
      (by simp [alloc.vec.Vec.new]; have := usize_big; omega))
  simp only [Lemma_irPlanTypingSlot.store, hv0, bind_ok, uncurry,
    Lemma_irEvalQueryWorldRunBuffer.extend_places, Std.bind_assoc, core.result.Result.Insts.CoreOpsTry.branch]
  have hv0' : v0.val = [q] := by rw [hv0v]; simp [alloc.vec.Vec.new]
  refine spec_bind (extend_places_spec v0 (alloc.vec.Vec.deref W.wanted) (by
    rw [hv0', hwd]; simp [alloc.vec.Vec.deref]; omega)) ?_
  intro all hallv
  have hav : all.val = q :: wd.val := by
    rw [hallv, hv0', hwd]; simp [alloc.vec.Vec.deref]
  unfold eval.query.world.World.push_needs_loop
  set W0 : eval.query.world.World :=
    { W with wanted := alloc.vec.Vec.new eval.outcome.Place } with hW0
  have hlen0 : 0 < all.val.length := by rw [hav]; simp
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.world.World × Unit × Usize => x.2.2.val)
    (inv := fun x => x.2.2.val ≤ all.val.length ∧ ∃ ps1 n st1, RoundRep nodes c w C x.1 heap ps1 st1 ∧
      Pad W ps x.1 ps1 n ∧ (∀ i ∈ st, i ∈ st1) ∧
      Asked nodes x.1 heap ps1 st1 (all.val.take x.2.2.val) ∧
      (∀ i ∈ st1, i ∈ st ∨ ∃ ρ, ps1[i]? = some ρ ∧ Late.Within w c.ann τ ρ) ∧ (x.2.2.val < all.val.length →
        ∃ i ρ, st1.head? = some i ∧ ps1[i]? = some ρ ∧
          ν w c.ann ρ < ν w c.ann τ))
  · rintro ⟨W1, ⟨⟩, k⟩ ⟨hk, ps1, n, st1, R1, hpad, hsub, hask1, hnew, hhead⟩
    dsimp only at hk R1 hpad hask1 hhead ⊢
    unfold eval.query.world.World.push_needs_loop.body
    by_cases hk0 : k.val = 0
    · have hcmp : ¬ k > 0#usize := by rw [usize_pos_iff]; omega
      simp only [hcmp, ↓reduceIte, spec_ok]
      exact ⟨ps1, n, st1, R1, hpad, hsub, by simpa [hk0] using hask1, hnew, hhead (by omega)⟩
    · have hcmp : k > 0#usize := by rw [usize_pos_iff]; omega
      simp only [hcmp, ↓reduceIte]
      obtain ⟨k1, hk1, hk1v⟩ := usize_sub_ok (x := k) (y := 1#usize)
        (by show 1 ≤ k.val; omega)
      rw [hk1, bind_ok]
      have hk1v' : k1.val = k.val - 1 := by rw [hk1v]; simp
      have hkl : k1.val < all.val.length := by omega
      rw [vec_index_ok (List.getElem?_eq_getElem hkl), bind_ok]
      obtain ⟨ρ, hρ, hg, hlt, hfin, hin⟩ := hall all.val[k1.val] (by
        rw [← hav]; exact List.getElem_mem hkl)
      have hpl : W.waiting.val.length = ps.length := R.core.waitingLen
      refine spec_bind (push_need_spec R1 hρ hg
        (fun i hi => hpad.unfinished R.core.finishedLen hfin hi) (fun j π hj hπ => ?_) (qs := all.val.take k1.val) ?_) ?_
      · rw [hpad.waiting] at hj
        obtain ⟨hl, hj⟩ := getElem?_rep_false hj
        exact hlt.trans_le (hmin j π hj (hpad.back (by omega) hπ))
      · rw [← List.take_succ_eq_append_getElem hkl, show k1.val + 1 = k.val by omega]
        exact hask1
      rintro ⟨r, W2, ⟨⟩⟩ hr
      simp only [uncurry]
      cases r with
      | Err s =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
        exact hr
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
        obtain ⟨ps2, m, i, R2, hi, hpad2, hask2,-⟩ := hr
        refine ⟨⟨by omega, ps2, n + m, _, R2, hpad.trans hpad2, fun j hj => ?_, hask2,
          fun j hj => ?_, fun _ => ⟨i, ρ, rfl, hi, hlt⟩⟩, by omega⟩
        swap
        · rcases List.mem_cons.mp hj with rfl | hj
          · exact Or.inr ⟨ρ, hi, hin⟩
          · exact (hnew j (List.mem_of_mem_erase hj)).imp_right fun ⟨σ, h1, h2⟩ =>
              ⟨σ, QueryWays.pre_get hpad2.places h1, h2⟩
        by_cases hji : j = i
        · subst hji; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hji).mpr (hsub j hj))
  · refine ⟨by simp, ps, 0, st, R, ⟨List.prefix_refl _, rfl, rfl, rfl, rfl, rfl, by simp [hW0],
      by simp [hW0]⟩, fun i hi => hi, ?_, fun i hi => Or.inl hi, fun h => ?_⟩
    · have : all.val.take (alloc.vec.Vec.len all).val = q :: wd.val := by
        rw [← hav]; simp
      rw [this]
      exact hask0
    · simp at h

/-- The frame of each place more that is read late satisfies every check that the frame of `π` does. -/
def LaterIn (c : Ctx) (w : Late.World) (π : Place) (W W' : eval.query.world.World) (ps' : List Place) :
    Prop :=
  ∀ i ∈ W'.later.items.val.map (·.val), i ∈ W.later.items.val.map (·.val) ∨
    ∃ ρ, ps'[i]? = some ρ ∧ Late.Within w c.ann π ρ

theorem Move.later_in {id n : Nat} {π : Place}
    {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps ps' : List Place}
    (M : Move nodes c w id W heap ps W' heap' ps' n) (hπ : ps[id]? = some π) : LaterIn c w π W W' ps' :=
  fun i hi => (M.laterIn i hi).imp_right fun ⟨σ, ρ, h1, h2, h3⟩ => by
    cases (QueryWays.pre_get M.step.places hπ).symm.trans h1
    exact ⟨ρ, h2, h3⟩

/-- **What `World::advance` gives** when it finishes the good place `π` of the id `id`: its exact
record, with what the record reads among the places of the round, and the comparison with the round
before (`Judged`). -/
structure Advanced (nodes : List ir.program.Node) (c : Ctx) (w : Late.World) (id : Usize) (π : Place)
    (W : eval.query.world.World) (heap : eval.heap.Heap) (ps : List Place)
    (W' : eval.query.world.World) (heap' : eval.heap.Heap) (ps' : List Place) (n : Nat) : Prop where
  heap : HeapExtends heap heap'
  wf : WfHeap nodes heap'
  ctx : W'.ctx = W.ctx
  kind : W'.kind = W.kind
  places : ps <+: ps'
  len : ps'.length = ps.length + n
  ways : W.ways.ways.val <+: W'.ways.ways.val
  stack : W'.stack = W.stack
  waiting : W'.waiting.val = W.waiting.val ++ List.replicate n false
  later : W.later.items.val.map (·.val) <+: W'.later.items.val.map (·.val)
  core : WorldCore nodes c w W' heap' ps'
  finished : W'.finished.val = (W.finished.val ++ List.replicate n false).set id.val true
  wanted : W'.wanted.val = []
  made : W'.made.val = W.made.val ++ [id]
  judged : Judged w π W.changed W' ps'
  late : w.cut → ∀ ρ, LateRead w π ρ → InLater W' ps' ρ
  asked : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), W'.asked.val[i]? = some v →
    (i ≠ id.val ∧ W.asked.val[i]? = some v) ∨ v.val = []
  laterIn : LaterIn c w π W W' ps'

/-- What a round made, with the place that `World::advance` finished. -/
theorem Advanced.making {id : Usize} {π : Place} {W W' : eval.query.world.World}
    {heap heap' : eval.heap.Heap} {ps ps' : List Place} {n : Nat}
    (S : Advanced nodes c w id π W heap ps W' heap' ps' n) (K : Making c w C W ps)
    (hW : WorldCore nodes c w W heap ps) (hπ : ps[id.val]? = some π) (hg : Late.GoodP w c.ann π)
    (hfin : W.finished.val[id.val]? = some false) : Making c w C W' ps' := by
  have hnd := S.core.table.2.1
  have hm' : W'.made.val.map (·.val) = W.made.val.map (·.val) ++ [id.val] := by rw [S.made]; simp
  have hF : (W.finished.val ++ List.replicate n false)[id.val]? = some false :=
    getElem?_app_false hfin
  have hfe : (W'.finished.set id false).val = W.finished.val ++ List.replicate n false := by
    rw [alloc.vec.Vec.set_val_eq, S.finished, List.set_set]
    exact set_same hF
  have hK := K.pad (W' := { W with finished := W'.finished.set id false, later := W'.later })
    S.places hnd hW.finishedLen hfe rfl rfl S.later
  have hid := (List.getElem?_eq_some_iff.mp hπ).1
  have hfl : id.val < (W.finished.val ++ List.replicate n false).length := by
    rw [List.length_append, hW.finishedLen]; omega
  have hnot : ¬ (C π ∨ id.val ∈ W.made.val.map (·.val)) := fun h => by
    rw [(K.flags id.val π hπ).mpr h] at hfin; cases hfin
  have hπ' := QueryWays.pre_get S.places hπ
  refine ⟨fun i ρ hi => ?_, hK.old, fun i hi => ?_, ?_, fun h => ?_⟩
  · rw [S.finished, getElem?_set_bool hfl, hm', List.mem_append, List.mem_singleton]
    by_cases h : id.val = i
    · simp [h]
    · rw [ite_eq_right h]
      rw [← hfe]
      refine (hK.flags i ρ hi).trans (or_congr Iff.rfl ⟨Or.inl, fun h' => h'.resolve_right (Ne.symm h)⟩)
  · rw [hm', List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · obtain ⟨ρ, h1, h2, h3, h4, h5⟩ := hK.made i hi
      refine ⟨ρ, h1, h2, h3, fun hc => ?_, fun hc hch => ?_⟩
      · exact ⟨(h4 hc).read, (h4 hc).list, (h4 hc).late⟩
      · rcases (S.judged.2 hc).2.2 with ⟨h, -⟩ | ⟨h, -⟩
        · exact h5 hc (h ▸ hch)
        · rw [h] at hch; cases hch
    · refine ⟨π, hπ', fun h => hnot (Or.inl h), hg, fun hc => ?_, fun hc hch => ?_⟩
      · exact ⟨(S.judged.2 hc).1, (S.judged.2 hc).2.1, S.late hc⟩
      · rcases (S.judged.2 hc).2.2 with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · rw [h] at hch; cases hch
  · rw [hm']
    refine List.nodup_append.mpr ⟨K.nodup, List.nodup_singleton _, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton.mp hb] at hab
    exact hnot (Or.inr (hab ▸ ha))
  · rw [hm']
    by_cases hc : w.cut
    · refine ⟨hc, ?_⟩
      rcases (S.judged.2 hc).2.2 with ⟨h', -⟩ | ⟨-, h'⟩
      · obtain ⟨-, i, hi, ρ, h1, h2⟩ := hK.grew (h' ▸ h)
        exact ⟨i, List.mem_append_left _ hi, ρ, h1, h2⟩
      · exact ⟨id.val, List.mem_append_right _ (List.mem_singleton_self _), π, hπ', h'⟩
    · exact absurd (K.grew ((S.judged.1 hc) ▸ h)).1 hc

/-- What the late reads of a round take, the round finds again. -/
def Again (w : Late.World) : Prop :=
  w.cut → ∀ π, (∀ o, w.out π o → Late.MayOut w π o) ∧ ∀ t, w.elem π t → Late.ElemFrom w π t

/-- **`World::advance`** of a good place that is not finished: its record, or the places it needs
first. -/
theorem advance_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hW : WorldCore nodes c w W heap ps) (hwf : WfHeap nodes heap)
    (hwanted : W.wanted.val = []) (hmade : W.made.val.length ≤ ps.length)
    {id : Usize} {π : Place} (hπ : ps[id.val]? = some π)
    (hg : Late.GoodP w c.ann π) (hfin : W.finished.val[id.val]? = some false)
    (hasked : ∀ v : alloc.vec.Vec eval.outcome.Place, W.asked.val[id.val]? = some v →
      v.val.Nodup ∧ ∀ p ∈ v.val, Finished nodes W heap ps p) :
    eval.query.world.World.advance Lemma_irEvalQueryWorldRoundBuffer W heap id () ⦃ r => match r.1 with
      | .Ok _ => ∃ ps' n, Advanced nodes c w id π W heap ps r.2.1 r.2.2.1 ps' n
      | .Err (.Need q) => ∃ ps' n, Step nodes c w W heap ps r.2.1 r.2.2.1 ps' n ∧
          r.2.1.finished.val = W.finished.val ++ List.replicate n false ∧
          r.2.1.wanted.val.length + 1 ≤ Usize.max ∧ (q :: r.2.1.wanted.val).Nodup ∧
          (∀ x ∈ q :: r.2.1.wanted.val, NeedOf nodes c w r.2.1 r.2.2.1 ps' π x) ∧
          (∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), r.2.1.asked.val[i]? = some v →
            (i ≠ id.val ∧ (W.asked.val[i]? = some v ∨ v.val = [])) ∨ (i = id.val ∧ v.val.Nodup ∧
              ∀ p ∈ v.val, Finished nodes r.2.1 r.2.2.1 ps' p ∨ p ∈ q :: r.2.1.wanted.val)) ∧
          LaterIn c w π W r.2.1 ps'
      | .Err (.Stop s) => s = .Index ⦄ := by
  unfold eval.query.world.World.advance
  rw [vec_index_ok hfin, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hid : id.val < ps.length := (List.getElem?_eq_some_iff.mp hπ).1
  rw [WorldStorage.try_compute_eq,Std.bind_assoc]
  refine spec_bind (compute_spec hS hrep hδ hW hwf hwanted hasked hπ hg) ?_
  rintro ⟨r, W1, heap1⟩ ⟨Rc, Ec, hr⟩
  simp only [uncurry,bind_ok]
  -- the places needed first, or a stop
  have err : ∀ (h : eval.query.table.Halt) (W2 : eval.query.world.World) (heap2 : eval.heap.Heap)
      {Q : Unit → List Place → Prop}, Post nodes c w Rc Ec id.val π W heap ps (.Err h) W2 heap2 Q →
      match (core.result.Result.Err h : core.result.Result Unit eval.query.table.Halt) with
      | .Ok _ => ∃ ps' n, Advanced nodes c w id π W heap ps W2 heap2 ps' n
      | .Err (.Need q) => ∃ ps' n, Step nodes c w W heap ps W2 heap2 ps' n ∧
          W2.finished.val = W.finished.val ++ List.replicate n false ∧
          W2.wanted.val.length + 1 ≤ Usize.max ∧ (q :: W2.wanted.val).Nodup ∧
          (∀ x ∈ q :: W2.wanted.val, NeedOf nodes c w W2 heap2 ps' π x) ∧
          (∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), W2.asked.val[i]? = some v →
            (i ≠ id.val ∧ (W.asked.val[i]? = some v ∨ v.val = [])) ∨ (i = id.val ∧ v.val.Nodup ∧
              ∀ p ∈ v.val, Finished nodes W2 heap2 ps' p ∨ p ∈ q :: W2.wanted.val)) ∧
          LaterIn c w π W W2 ps'
      | .Err (.Stop s) => s = .Index := by
    intro h W2 heap2 Q hr
    cases h with
    | Need q =>
      obtain ⟨ps1, n, M, hwl, hnd, hneed, hid⟩ := hr
      refine ⟨ps1, n, M.step, M.finished, hwl, hnd, hneed, fun i v hv => ?_,
        M.later_in hπ⟩
      by_cases hi : i = id.val
      · subst hi
        exact Or.inr ⟨rfl, hid v hv⟩
      · exact Or.inl ⟨hi, M.asked i v hi hv⟩
    | Stop s => exact hr
  cases r with
  | Err h =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_halt, spec_ok]
    exact err h W1 heap1 (hr.err (Q' := fun _ _ => True))
  | Ok rc =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨ps1, n, M, K1, ⟨full,res,hrc⟩, hlate, -⟩ := hr
    dsimp only at M K1 res hrc hlate
    have hπ1 := QueryWays.pre_get M.step.places hπ
    obtain ⟨pi, -, hpi, -⟩ := spec_imp_exists (placeTable_place_spec K1.core.table hπ1)
    refine spec_bind (compare_spec hS ⟨K1, hπ1, hg, hpi⟩ (fun hc => hag hc π) (r := rc) (fun hc => res.accepting hc ▸ hrc)) ?_
    rintro ⟨r1, W2, ⟨⟩⟩ hr1
    simp only [uncurry]
    cases r1 with
    | Err h =>
      simp only [bind_ok, from_halt, spec_ok]
      exact err h W2 heap1 (hr1.after M)
    | Ok _ =>
    simp only [bind_ok]
    obtain ⟨ps2, n2, M2, K2, hj⟩ := hr1
    dsimp only at M2 K2 hj
    have M12 := M.trans M2
    have hst := M12.step
    have hW2 : WorldCore nodes c w W2 heap1 ps2 := { K2.core with }
    have hch : W1.changed = W.changed := M.step.changed
    have hid2 : id.val < ps2.length := by have := hst.len; omega
    have hrc2 : ExactRec nodes heap1 ps2 W2.ways w π full := by
      obtain ⟨a, h⟩ := hrc
      exact ⟨a, RecAt.mono M2.step.heap M2.step.places K1.core.ways hW2.ways M2.step.ways h⟩
    have hm2 : W2.made = W.made := hst.made
    have hcnt : W2.made.val.length ≤ ps2.length := by
      have := hst.len
      rw [hm2]
      omega
    have hroom := hW2.placesRoom
    have hbig := usize_big
    obtain ⟨v, hv, hvv⟩ := spec_imp_exists (alloc.vec.Vec.push_spec W2.made id (by omega))
    simp only [Lemma_irPlanTypingSlot.store,hv,bind_ok,uncurry,eval.query.astep.lists.allocated]
    refine spec_bind (placeTable_set_spec hW2.table hid2 rc) ?_
    rintro pt ⟨hpt, -, -, hrecs⟩
    have hf2 : W2.finished.val = W.finished.val ++ List.replicate (n + n2) false := M12.finished
    have hf2' : W2.finished.val[id.val]? = some false := by
      rw [hf2]; exact getElem?_app_false hfin
    rw [vec_index_mut_ok hf2', bind_ok]
    simp only [uncurry]
    have hal : id.val < W2.asked.val.length := by rw [hW2.askedLen]; exact hid2
    rw [vec_index_mut_ok (List.getElem?_eq_getElem hal), bind_ok]
    simp only [uncurry, spec_ok]
    refine ⟨ps2, n + n2,
      { heap := hst.heap, wf := hst.wf, ctx := hst.ctx, kind := hst.kind, places := hst.places
        len := hst.len, ways := hst.ways, stack := hst.stack, waiting := hst.waiting
        later := hst.later, core := ?_, finished := ?_, wanted := K2.wanted, made := ?_
        judged := ?_, late := fun hc ρ hρ => ?_, asked := fun i v hv => ?_
        laterIn := M12.later_in hπ }⟩
    · refine
        { hW2 with
          table := hpt
          finishedLen := ?_
          askedLen := ?_
          records := ?_
          asked := ?_ }
      · simp only [alloc.vec.Vec.set_val_eq, List.length_set]; exact hW2.finishedLen
      · simp only [alloc.vec.Vec.set_val_eq, List.length_set]; exact hW2.askedLen
      · intro i ρ r hρ hfi hri
        simp only [alloc.vec.Vec.set_val_eq] at hfi
        rw [hrecs] at hri
        by_cases hi : id.val = i
        · subst hi
          rw [List.getElem?_set_self (by rw [hW2.table.2.2.1]; exact hid2)] at hri
          cases hri
          rw [QueryWays.pre_get hst.places hπ] at hρ
          cases hρ
          have res2 : Resolves w W2 rc full := res.keep fun j t flag stored =>
            ⟨by rw [M2.finished]; exact getElem?_padded flag,by rw [M2.records j flag]; exact stored⟩
          refine ⟨_,res2.keep ?_,hrc2⟩
          intro j t flag stored
          have ne : id.val ≠ j := by rintro rfl; rw [hf2'] at flag; contradiction
          simp only [alloc.vec.Vec.set_val_eq,hrecs,List.getElem?_set_ne ne,flag,stored,and_self]
        · rw [List.getElem?_set_ne hi] at hri hfi
          obtain ⟨out,resolve,rep⟩ := hW2.records i ρ r hρ hfi hri
          refine ⟨_,resolve.keep ?_,rep⟩
          intro j t flag stored
          have ne : id.val ≠ j := by rintro rfl; rw [hf2'] at flag; contradiction
          simp only [alloc.vec.Vec.set_val_eq,hrecs,List.getElem?_set_ne ne,flag,stored,and_self]
      · intro i v' hv' p hp
        simp only [alloc.vec.Vec.set_val_eq] at hv'
        by_cases hi : id.val = i
        · subst hi
          rw [List.getElem?_set_self hal] at hv'
          cases hv'
          simp [alloc.vec.Vec.new] at hp
        · rw [List.getElem?_set_ne hi] at hv'
          exact hW2.asked i v' hv' p hp
    · simp only [alloc.vec.Vec.set_val_eq]
      rw [hf2]
    · show v.val = _
      rw [hvv, hm2]
    · rw [← hch]
      exact ⟨hj.1, fun hc => ⟨fun ρ h => (hj.2 hc).1 ρ h, fun ρ h => (hj.2 hc).2.1 ρ h, (hj.2 hc).2.2⟩⟩
    · exact (hlate hc ρ hρ).move M2
    · simp only [alloc.vec.Vec.set_val_eq] at hv
      by_cases hi : id.val = i
      · subst hi
        rw [List.getElem?_set_self hal] at hv
        cases hv
        exact Or.inr (by simp [alloc.vec.Vec.new])
      · rw [List.getElem?_set_ne hi] at hv
        rcases M12.asked i v (Ne.symm hi) hv with h | h
        · exact Or.inl ⟨Ne.symm hi, h⟩
        · exact Or.inr h

/-- **What the steps of a round keep**: the heap is extended and well formed, the context and the
kind are kept, and the places, the ways and the finished places only grow. -/
structure HStep (nodes : List ir.program.Node) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (W' : eval.query.world.World)
    (heap' : eval.heap.Heap) (ps' : List Place) : Prop where
  heap : HeapExtends heap heap'
  wf : WfHeap nodes heap'
  ctx : W'.ctx = W.ctx
  kind : W'.kind = W.kind
  places : ps <+: ps'
  ways : W.ways.ways.val <+: W'.ways.ways.val
  finished : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true

theorem HStep.trans {W W' W'' : eval.query.world.World} {heap heap' heap'' : eval.heap.Heap}
    {ps ps' ps'' : List Place} (a : HStep nodes W heap ps W' heap' ps')
    (b : HStep nodes W' heap' ps' W'' heap'' ps'') : HStep nodes W heap ps W'' heap'' ps'' :=
  ⟨heapExtends_trans a.heap b.heap, b.wf, b.ctx.trans a.ctx, b.kind.trans a.kind,
    a.places.trans b.places, a.ways.trans b.ways, fun i h => b.finished i (a.finished i h)⟩

/-- What the steps of one round keep (`HStep`): the places read late only grow too. -/
structure RStep (nodes : List ir.program.Node) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (W' : eval.query.world.World)
    (heap' : eval.heap.Heap) (ps' : List Place) : Prop extends HStep nodes W heap ps W' heap' ps' where
  later : W.later.items.val.map (·.val) <+: W'.later.items.val.map (·.val)

theorem RStep.trans {W W' W'' : eval.query.world.World} {heap heap' heap'' : eval.heap.Heap}
    {ps ps' ps'' : List Place} (a : RStep nodes W heap ps W' heap' ps')
    (b : RStep nodes W' heap' ps' W'' heap'' ps'') : RStep nodes W heap ps W'' heap'' ps'' :=
  ⟨a.toHStep.trans b.toHStep, a.later.trans b.later⟩

theorem RStep.refl {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (hwf : WfHeap nodes heap) : RStep nodes W heap ps W heap ps :=
  ⟨⟨heapExtends_refl _, hwf, rfl, rfl, List.prefix_refl _, List.prefix_refl _, fun _ h => h⟩,
    List.prefix_refl _⟩

/-- A step of a round gets further: it finishes a place, or starts one, or puts a place on top that
is below the place `τ` on top before it. Only the place `top` that it finishes may stop waiting, and the
place that a step puts on top does not wait. -/
def Further (c : Ctx) (w : Late.World) (W W' : eval.query.world.World) (top : Nat) (ps' : List Place)
    (st' : List Nat) (τ : Place) : Prop :=
  (W'.finished.val.count true = W.finished.val.count true + 1 ∧
    W.waiting.val.count true ≤ W'.waiting.val.count true + 1) ∨
  (W'.finished.val.count true = W.finished.val.count true ∧
    (∀ i, st'.head? = some i → W'.waiting.val[i]? ≠ some true) ∧
    ((W.waiting.val[top]? = some false ∧
        W'.waiting.val.count true = W.waiting.val.count true + 1) ∨
      (W.waiting.val[top]? = some true ∧
        W'.waiting.val.count true = W.waiting.val.count true ∧ ∃ i ρ, st'.head? = some i ∧
          ps'[i]? = some ρ ∧ ν w c.ann ρ < ν w c.ann τ)))

/-- What a step of a round at the place `τ` of the id `top` brings in: the frame of each place more on the
stack and of each place more that is read late satisfies every check that the frame of `τ` does, and
only `top` gets finished. -/
structure Brings (c : Ctx) (w : Late.World) (W W' : eval.query.world.World) (top : Nat) (ps' : List Place)
    (st st' : List Nat) (τ : Place) : Prop where
  stack : ∀ i ∈ st', i ∈ st ∨ ∃ ρ, ps'[i]? = some ρ ∧ Late.Within w c.ann τ ρ
  later : LaterIn c w τ W W' ps'
  finished : ∀ i : Nat, W'.finished.val[i]? = some true → W.finished.val[i]? = some true ∨ i = top

/-- A suspended step keeps the active stack and identifies every newly
    requested operand before scheduling it. -/
theorem suspended_round {W W1 : eval.query.world.World} {heap heap1 : eval.heap.Heap}
    {ps ps1 : List Place} {top : Usize} {rest : List Nat} {n : Nat}
    (R : RoundRep nodes c w C W heap ps (top.val :: rest))
    {τ : Place} (hτ : ps[top.val]? = some τ) (hask : Asked nodes W heap ps (top.val :: rest) [])
    (hst : Step nodes c w { W with waiting := W.waiting.set top true } heap ps W1 heap1 ps1 n)
    (hf1 : W1.finished.val = W.finished.val ++ List.replicate n false)
    {q : eval.outcome.Place}
    (ha1 : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), W1.asked.val[i]? = some v →
      (i ≠ top.val ∧ (W.asked.val[i]? = some v ∨ v.val = [])) ∨ (i = top.val ∧ v.val.Nodup ∧
        ∀ p ∈ v.val, Finished nodes W1 heap1 ps1 p ∨ p ∈ q :: W1.wanted.val)) :
    RoundRep nodes c w C { W1 with wanted := alloc.vec.Vec.new eval.outcome.Place }
        heap1 ps1 (top.val :: rest) ∧
    Asked nodes W1 heap1 ps1 (top.val :: rest) (q :: W1.wanted.val) ∧
    ∀ (j : Nat) π, W1.waiting.val[j]? = some true → ps1[j]? = some π →
      ν w c.ann τ ≤ ν w c.ann π := by
  have hwl : top.val < W.waiting.val.length := by rw [R.core.waitingLen]; exact R.lt _ List.mem_cons_self
  have hnt := (List.nodup_cons.mp R.stack.1).1
  obtain ⟨hhead, hchain⟩ := List.pairwise_cons.mp R.chain
  have hτ1 := QueryWays.pre_get hst.places hτ
  have hwt1 : W1.waiting.val = W.waiting.val.set top.val true ++ List.replicate n false := by
    rw [hst.waiting]
    show (W.waiting.set top true).val ++ _ = _
    rw [alloc.vec.Vec.set_val_eq]
  have hwait : ∀ {n : Nat}, W1.waiting.val = W.waiting.val.set top.val true ++
      List.replicate n false → ∀ j : Nat, j ≠ top.val → W1.waiting.val[j]? = some true →
        W.waiting.val[j]? = some true := by
    intro n h j hj hw
    rw [h] at hw
    have := (getElem?_rep_false hw).2
    rwa [List.getElem?_set_ne (Ne.symm hj)] at this
  have hne : ∀ j ∈ rest, j ≠ top.val := fun j hj h => hnt (h ▸ hj)
  have hmk : Making c w C { W1 with wanted := alloc.vec.Vec.new eval.outcome.Place } ps1 :=
    R.making.pad hst.places hst.core.table.2.1 R.core.finishedLen hf1 hst.made hst.changed
      hst.later
  have R1 : RoundRep nodes c w C { W1 with wanted := alloc.vec.Vec.new eval.outcome.Place }
      heap1 ps1 (top.val :: rest) := by
    refine
      { core := { hst.core with }
        stack := by show StackRep W1.stack _; rw [hst.stack]; exact R.stack
        wanted := rfl
        making := hmk
        todo := ?_
        waits := ?_
        chain := List.pairwise_cons.mpr ⟨?_, ?_⟩ }
    · intro i hi
      obtain ⟨π, h1, h2, h3⟩ := R.todo i hi
      refine ⟨π, QueryWays.pre_get hst.places h1, h2, ?_⟩
      show W1.finished.val[i]? = _
      rw [hf1]
      exact getElem?_app_false h3
    · intro j hj
      by_cases h : j = top.val
      · subst h; exact List.mem_cons_self
      · exact R.waits j (hwait hwt1 j h hj)
    · intro j hj hw π ρ hπ hρ
      obtain ⟨σ, hσ, -⟩ := R.todo j (List.mem_cons_of_mem _ hj)
      rw [hτ1] at hπ
      cases hπ
      rw [QueryWays.pre_get hst.places hσ] at hρ
      cases hρ
      exact hhead j hj (hwait hwt1 j (hne j hj) hw) _ _ hτ hσ
    · exact chain_mono hchain (fun i hi => R.lt i (List.mem_cons_of_mem _ hi)) hst.places
        fun j hj hw => hwait hwt1 j (hne j hj) hw
  have hask1 : Asked nodes W1 heap1 ps1 (top.val :: rest) (q :: W1.wanted.val) := by
    intro i v hv
    rcases ha1 i v hv with ⟨hi, h | h⟩ | ⟨rfl, h1, h2⟩
    · obtain ⟨h1, h2, h3⟩ := hask i v h
      refine ⟨h1, fun hv0 => ?_, fun p hp => ?_⟩
      · rw [hwt1]
        refine getElem?_app_false ?_
        rw [List.getElem?_set_ne (Ne.symm hi)]
        exact h2 hv0
      · rcases h3 p hp with h | h | ⟨σ, j, hσ, hj, hab⟩
        · exact Or.inl (h.keep hst.heap hst.places fun i hi => by
            rw [hf1]; exact getElem?_app_false hi)
        · cases h
        · exact Or.inr (Or.inr ⟨σ, j, heapExtends_place hst.heap hσ,
            QueryWays.pre_get hst.places hj, hab⟩)
    · simp [h]
    · refine ⟨h1, fun _ => ?_, fun p hp => (h2 p hp).imp_right Or.inl⟩
      rw [hwt1]
      exact getElem?_app_false (List.getElem?_set_self hwl)
  refine ⟨R1,hask1,?_⟩
  intro j π hj hπ
  by_cases h : j = top.val
  · subst h
    rw [hτ1] at hπ
    cases hπ
    exact le_refl _
  · have hjr : j ∈ rest := (List.mem_cons.mp (R1.waits j hj)).resolve_left h
    exact ((List.pairwise_cons.mp R1.chain).1 j hjr hj τ π hτ1 hπ).le

/-- **`World::round_step`**: the place on top of the stack finished and taken off, or the places it
needs put on top. -/
theorem round_step_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {top : Usize}
    {rest : List Nat} (R : RoundRep nodes c w C W heap ps (top.val :: rest))
    (hwf : WfHeap nodes heap) {τ : Place}
    (hτ : ps[top.val]? = some τ) (hask : Asked nodes W heap ps (top.val :: rest) []) :
    eval.query.world.World.round_step Lemma_irEvalQueryWorldRoundBuffer W heap top () ⦃ r => match r.1 with
      | .Ok _ => ∃ ps' st', RoundRep nodes c w C r.2.1 r.2.2.1 ps' st' ∧
          Asked nodes r.2.1 r.2.2.1 ps' st' [] ∧
          RStep nodes W heap ps r.2.1 r.2.2.1 ps' ∧ Further c w W r.2.1 top.val ps' st' τ ∧
          Brings c w W r.2.1 top.val ps' (top.val :: rest) st' τ ∧ ∀ i ∈ top.val :: rest, i ∈ st' ∨ r.2.1.finished.val[i]? = some true
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.world.World.round_step
  have htl : top.val < ps.length := R.lt _ List.mem_cons_self
  have hwl : top.val < W.waiting.val.length := by rw [R.core.waitingLen]; exact htl
  rw [vec_index_mut_ok (List.getElem?_eq_getElem hwl), bind_ok]
  dsimp only
  have hnd : (top.val :: rest).Nodup := R.stack.1
  obtain ⟨hnt, hndr⟩ := List.nodup_cons.mp hnd
  obtain ⟨hhead, hchain⟩ := List.pairwise_cons.mp R.chain
  obtain ⟨τ', hτ', hgτ, hfτ⟩ := R.todo _ List.mem_cons_self
  rw [hτ] at hτ'
  cases hτ'
  have hwv : (W.waiting.set top true).val = W.waiting.val.set top.val true :=
    alloc.vec.Vec.set_val_eq ..
  have hwl0 : (W.waiting.set top true).val.length = ps.length := by
    rw [hwv, List.length_set]; exact R.core.waitingLen
  have hW0 : WorldCore nodes c w { W with waiting := W.waiting.set top true } heap ps :=
    { R.core with waitingLen := hwl0 }
  refine spec_bind (advance_spec hS hrep hδ hag hW0 hwf R.wanted R.making.length hτ hgτ hfτ
    fun v hv => ⟨(hask _ v hv).1, fun p hp => ?_⟩) ?_
  · rcases (hask _ v hv).2.2 p hp with h | h | ⟨-, j, -, -, h⟩
    · exact h
    · cases h
    · exact absurd h (above_head hnd)
  rintro ⟨r, W1, heap1, ⟨⟩⟩ hr
  simp only [uncurry]
  -- the flags of the places that wait after the step
  have hwait : ∀ {n : Nat}, W1.waiting.val = W.waiting.val.set top.val true ++
      List.replicate n false → ∀ j : Nat, j ≠ top.val → W1.waiting.val[j]? = some true →
        W.waiting.val[j]? = some true := by
    intro n h j hj hw
    rw [h] at hw
    have := (getElem?_rep_false hw).2
    rwa [List.getElem?_set_ne (Ne.symm hj)] at this
  cases r with
  | Ok u =>
    obtain ⟨ps1, n, hst⟩ := hr
    dsimp only at hst ⊢
    have hf1 := hst.finished
    have hw1 := hst.wanted
    have ha1 := hst.asked
    dsimp only at hf1 hw1 ha1
    have hmk := hst.making (C := C) (R.making.same rfl rfl rfl rfl) hW0 hτ hgτ hfτ
    have hwt1 : W1.waiting.val = W.waiting.val.set top.val true ++ List.replicate n false := by
      rw [hst.waiting]
      show (W.waiting.set top true).val ++ _ = _
      rw [hwv]
    have hlen := hst.len
    have hwl1 : top.val < W1.waiting.val.length := by rw [hst.core.waitingLen]; omega
    rw [vec_index_mut_ok (List.getElem?_eq_getElem hwl1), bind_ok]
    have hstk : StackRep W1.stack (top.val :: rest) := by rw [hst.stack]; exact R.stack
    refine spec_bind (remove_spec hstk top) ?_
    rintro ns ⟨hns, -⟩
    rw [List.erase_cons_head] at hns
    simp only [spec_ok]
    have hwv1 : (W1.waiting.set top false).val = W1.waiting.val.set top.val false :=
      alloc.vec.Vec.set_val_eq ..
    have hfl : top.val < (W.finished.val ++ List.replicate n false).length := by
      rw [List.length_append, R.core.finishedLen]; omega
    have hcnt : W1.finished.val.count true = W.finished.val.count true + 1 := by
      rw [hf1, count_set_true (getElem?_app_false hfτ), count_app_false]
    have hne : ∀ j ∈ rest, j ≠ top.val := fun j hj h => hnt (h ▸ hj)
    have hwb : ∀ j : Nat, (W1.waiting.set top false).val[j]? = some true →
        j ≠ top.val ∧ W.waiting.val[j]? = some true := by
      intro j hj
      rw [hwv1] at hj
      by_cases h : j = top.val
      · subst h
        rw [List.getElem?_set_self hwl1] at hj
        cases hj
      · rw [List.getElem?_set_ne (Ne.symm h)] at hj
        exact ⟨h, hwait hwt1 j h hj⟩
    have hfk : ∀ i : Nat, W.finished.val[i]? = some true → W1.finished.val[i]? = some true := by
      intro i hi
      rw [hf1, getElem?_set_bool hfl]
      split
      · rfl
      · exact getElem?_app_false hi
    have hask1 : Asked nodes { W1 with stack := ns, waiting := W1.waiting.set top false } heap1 ps1
        rest [] := by
      intro i v hv
      rcases ha1 i v hv with ⟨hi, h⟩ | h
      swap
      · simp [h]
      obtain ⟨h1, h2, h3⟩ := hask i v h
      refine ⟨h1, fun hv0 => ?_, fun p hp => ?_⟩
      · show (W1.waiting.set top false).val[i]? = _
        rw [hwv1, List.getElem?_set_ne (Ne.symm hi), hwt1]
        refine getElem?_app_false ?_
        rw [List.getElem?_set_ne (Ne.symm hi)]
        exact h2 hv0
      · rcases h3 p hp with h | h | ⟨σ, j, hσ, hj, hab⟩
        · exact Or.inl (h.keep hst.heap hst.places hfk)
        · cases h
        · rcases above_tail hab with rfl | hab
          · refine Or.inl ⟨σ, top.val, heapExtends_place hst.heap hσ,
              QueryWays.pre_get hst.places hj, ?_⟩
            show W1.finished.val[top.val]? = _
            rw [hf1, List.getElem?_set_self hfl]
          · exact Or.inr (Or.inr ⟨σ, j, heapExtends_place hst.heap hσ,
              QueryWays.pre_get hst.places hj, hab⟩)
    refine ⟨ps1, rest, ?_, hask1, ?_, Or.inl ⟨hcnt, ?_⟩, ?_, ?_⟩
    · refine
        { core := { hst.core with waitingLen := ?_ }
          stack := hns
          wanted := hw1
          making := hmk.same rfl rfl rfl rfl
          todo := ?_
          waits := ?_
          chain := ?_ }
      · show (W1.waiting.set top false).val.length = _
        rw [hwv1, List.length_set]; exact hst.core.waitingLen
      · intro i hi
        obtain ⟨π, h1, h2, h3⟩ := R.todo i (List.mem_cons_of_mem _ hi)
        refine ⟨π, QueryWays.pre_get hst.places h1, h2, ?_⟩
        show W1.finished.val[i]? = _
        rw [hf1, List.getElem?_set_ne (Ne.symm (hne i hi))]
        exact getElem?_app_false h3
      · intro j hj
        obtain ⟨h1, h2⟩ := hwb j hj
        exact (List.mem_cons.mp (R.waits j h2)).resolve_left h1
      · exact chain_mono hchain (fun i hi => R.lt i (List.mem_cons_of_mem _ hi)) hst.places
          fun j _ hj => (hwb j hj).2
    · refine ⟨⟨hst.heap, hst.wf, hst.ctx, hst.kind, hst.places, hst.ways, hfk⟩, hst.later⟩
    · show _ ≤ (W1.waiting.set top false).val.count true + 1
      rw [hwv1, hwt1, List.set_append_left _ _ (by rw [List.length_set]; exact hwl), count_app_false]
      exact count_set_le
    · refine ⟨fun i hi => Or.inl (List.mem_cons_of_mem _ hi), hst.laterIn, fun i hi => ?_⟩
      change W1.finished.val[i]? = some true at hi
      rw [hf1] at hi
      by_cases h : top.val = i
      · exact Or.inr h.symm
      · rw [List.getElem?_set_ne h] at hi
        exact Or.inl (getElem?_rep_false hi).2
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · right
        show W1.finished.val[top.val]? = _
        rw [hf1, List.getElem?_set_self hfl]
      · exact Or.inl hi
  | Err h =>
    cases h with
    | Stop s =>
      simp only [spec_ok]
      exact hr
    | Need q =>
      obtain ⟨ps1, n, hst, hf1, hwl1, -, hneed, ha1, hlin⟩ := hr
      dsimp only at hst hf1 hwl1 hneed ha1 ⊢
      have hwt1 : W1.waiting.val = W.waiting.val.set top.val true ++ List.replicate n false := by
        rw [hst.waiting]
        show (W.waiting.set top true).val ++ _ = _
        rw [hwv]
      have hcnt : W1.finished.val.count true = W.finished.val.count true := by
        rw [hf1]; exact count_app_false _ _
      have hτ1 := QueryWays.pre_get hst.places hτ
      obtain ⟨R1,hask1,low⟩ := suspended_round R hτ hask hst hf1 (q := q) ha1
      refine spec_bind (push_needs_spec R1 rfl hwl1 (τ := τ) low hneed hask1) ?_
      rintro ⟨r1, W2, ⟨⟩⟩ hr1
      simp only [uncurry, spec_ok]
      cases r1 with
      | Err s => exact hr1
      | Ok u =>
        obtain ⟨ps2, m, st2, R2, hpad, hsub, hask2, hnew, i0, ρ0, hi0, hρ0, hlt0⟩ := hr1
        dsimp only at R2 hpad ⊢
        have hfc : W2.finished.val.count true = W.finished.val.count true := by
          rw [hpad.finished, count_app_false, hcnt]
        have hwc : W2.waiting.val.count true = (W.waiting.val.set top.val true).count true := by
          rw [hpad.waiting, count_app_false, hwt1, count_app_false]
        refine ⟨ps2, st2, R2, hask2, ⟨⟨hst.heap, hst.wf, hpad.ctx.trans hst.ctx, hpad.kind.trans hst.kind,
          hst.places.trans hpad.places, by rw [hpad.ways]; exact hst.ways, fun i hi => ?_⟩,
          by rw [hpad.later]; exact hst.later⟩,
          Or.inr ⟨hfc, ?_, ?_⟩, ⟨hnew, fun i hi => ?_, fun i hi => Or.inl ?_⟩,
          fun i hi => Or.inl (hsub i hi)⟩
        · rw [hpad.finished, hf1]
          exact getElem?_app_false (getElem?_app_false hi)
        · intro i hi hw
          rw [hi0] at hi
          cases hi
          rw [hpad.waiting] at hw
          have hw := (getElem?_rep_false hw).2
          obtain ⟨π, hπ, -⟩ := R1.todo i0 (R1.waits i0 hw)
          cases (QueryWays.pre_get hpad.places hπ).symm.trans hρ0
          by_cases h : i0 = top.val
          · subst h
            rw [hτ1] at hπ
            cases hπ
            exact lt_irrefl _ hlt0
          · have hjr : i0 ∈ rest := (List.mem_cons.mp (R1.waits i0 hw)).resolve_left h
            exact lt_asymm hlt0 ((List.pairwise_cons.mp R1.chain).1 i0 hjr hw τ _ hτ1 hπ)
        rotate_left
        · rw [hpad.later] at hi
          exact (hlin i hi).imp_right fun ⟨σ, h1, h2⟩ => ⟨σ, QueryWays.pre_get hpad.places h1, h2⟩
        · rw [hpad.finished, hf1] at hi
          exact (getElem?_rep_false (getElem?_rep_false hi).2).2
        · cases hb : W.waiting.val[top.val]'hwl with
          | false =>
            left
            exact ⟨by rw [List.getElem?_eq_getElem hwl, hb],
              by rw [hwc, count_set_true (by rw [List.getElem?_eq_getElem hwl, hb])]⟩
          | true =>
            right
            rw [set_same (by rw [List.getElem?_eq_getElem hwl, hb])] at hwc
            exact ⟨by rw [List.getElem?_eq_getElem hwl, hb], hwc, i0, ρ0, hi0, hρ0, hlt0⟩

/-- Starting the round with one link leaves all asked-operand lists empty. -/
theorem round_seed
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (R : RoundRep nodes c w C W heap ps []) (hask : Asked nodes W heap ps [] [])
    {id0 : Usize} {π : Place} (hπ : ps[id0.val]? = some π)
    (hg : Late.GoodP w c.ann π) (hfin : W.finished.val[id0.val]? = some false)
    {ns : eval.query.ways.NeedStack} (hns : StackRep ns [id0.val]) :
    RoundRep nodes c w C { W with stack := ns } heap ps [id0.val] ∧
    Asked nodes { W with stack := ns } heap ps [id0.val] [] := by
  have hnw : ∀ j : Nat, W.waiting.val[j]? ≠ some true := fun j h => by
    have := R.waits j h
    cases this
  have R0 : RoundRep nodes c w C { W with stack := ns } heap ps [id0.val] :=
    { core := { R.core with }
      stack := hns
      wanted := R.wanted
      making := R.making.same rfl rfl rfl rfl
      todo := fun i hi => by
        simp only [List.mem_singleton] at hi
        subst hi
        exact ⟨π, hπ, hg, hfin⟩
      waits := fun i hi => absurd hi (hnw i)
      chain := List.pairwise_singleton _ _ }
  have hnil : ∀ (i : Nat) (v : alloc.vec.Vec eval.outcome.Place), W.asked.val[i]? = some v →
      v.val = [] := fun i v hv => by
    by_contra h
    exact hnw i ((hask i v hv).2.1 h)
  exact ⟨R0,fun i v hv => by simp [hnil i v hv]⟩

/-- **`World::round`** from a stack: every place on it finished. -/
theorem round_loop_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place} {st : List Nat}
    (R : RoundRep nodes c w C W heap ps st) (hwf : WfHeap nodes heap)
    {id0 : Nat} (h0 : id0 ∈ st) (hask : Asked nodes W heap ps st []) :
    eval.query.world.World.round_loop Lemma_irEvalQueryWorldRoundBuffer W heap () ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', RoundRep nodes c w C r.2.1 r.2.2.1 ps' [] ∧
          Asked nodes r.2.1 r.2.2.1 ps' [] [] ∧
          RStep nodes W heap ps r.2.1 r.2.2.1 ps' ∧ r.2.1.finished.val[id0]? = some true
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.world.World.round_loop
  set B := heapRoom + 1 with hB
  have hrank : ∀ (ps1 : List Place) (st1 : List Nat), ∃ D : Rk, ∀ i ρ, st1.head? = some i →
      ps1[i]? = some ρ → D = ν w c.ann ρ := by
    intro ps1 st1
    by_cases h : ∃ i σ, st1.head? = some i ∧ ps1[i]? = some σ
    · obtain ⟨j, σ, hj, hσ⟩ := h
      refine ⟨ν w c.ann σ, fun i ρ hi hρ => ?_⟩
      rw [hj] at hi
      cases hi
      rw [hσ] at hρ
      cases hρ
      rfl
    · exact ⟨toLex (0, toLex (0, toLex (0, toLex (0, toLex (0, toLex (0, 0)))))),
        fun i ρ hi hρ => absurd ⟨i, ρ, hi, hρ⟩ h⟩
  obtain ⟨D0, hD0⟩ := hrank ps st
  refine loop_ghost (r := fun a b : Nat ×ₗ Nat ×ₗ Rk => a < b) wellFounded_lt
    (fun x d => ∃ ps1 st1 D, RoundRep nodes c w C x.1 x.2.1 ps1 st1 ∧ Asked nodes x.1 x.2.1 ps1 st1 [] ∧
      RStep nodes W heap ps x.1 x.2.1 ps1 ∧ (id0 ∈ st1 ∨ x.1.finished.val[id0]? = some true) ∧
      (∀ i ρ, st1.head? = some i → ps1[i]? = some ρ → D = ν w c.ann ρ) ∧
      d = toLex (B - x.1.finished.val.count true, toLex (B - x.1.waiting.val.count true, D)))
    _ _ ?_ _ (W, heap, ()) ⟨ps, st, D0, R, hask, .refl hwf, Or.inl h0, hD0, rfl⟩
  rintro ⟨W1, heap1, ⟨⟩⟩ d ⟨ps1, st1, D, R1, hask1, hst1, hin, hD, rfl⟩
  dsimp only at R1 hask1 hst1 hin ⊢
  unfold eval.query.world.World.round_loop.body
  refine spec_bind (top_spec R1.stack) ?_
  intro o ho
  cases o with
  | none =>
    simp only [spec_ok]
    have hnil : st1 = [] := by
      cases st1 with
      | nil => rfl
      | cons a l => simp at ho
    subst hnil
    exact ⟨ps1, R1, hask1, hst1, hin.resolve_left (by simp)⟩
  | some top =>
    obtain ⟨rest, rfl⟩ : ∃ rest, st1 = top.val :: rest := by
      cases st1 with
      | nil => simp at ho
      | cons a l => simp at ho; subst ho; exact ⟨l, rfl⟩
    obtain ⟨τ, hτ, -⟩ := R1.todo _ List.mem_cons_self
    simp only
    refine spec_bind (round_step_spec hS hrep hδ hag R1 hst1.wf hτ hask1) ?_
    rintro ⟨r, W2, heap2, ⟨⟩⟩ hr
    simp only [uncurry]
    cases r with
    | Err s =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
      exact hr
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, spec_ok]
      obtain ⟨ps2, st2, R2, hask2, hst2, hfur, -, hkeep⟩ := hr
      dsimp only at R2 hst2 hfur hkeep
      obtain ⟨D2, hD2⟩ := hrank ps2 st2
      refine ⟨_, ⟨ps2, st2, D2, R2, hask2, hst1.trans hst2, ?_, hD2, rfl⟩, ?_⟩
      · rcases hin with hin | hin
        · exact hkeep id0 hin
        · exact Or.inr (hst2.finished id0 hin)
      · have hfB : W2.finished.val.count true ≤ B := by
          have h1 : W2.finished.val.count true ≤ W2.finished.val.length := List.count_le_length
          have h2 := R2.core.finishedLen
          have h3 := R2.core.placesRoom
          omega
        have hwB : W2.waiting.val.count true ≤ B := by
          have h1 : W2.waiting.val.count true ≤ W2.waiting.val.length := List.count_le_length
          have h2 := R2.core.waitingLen
          have h3 := R2.core.placesRoom
          omega
        have hDτ : D = ν w c.ann τ := hD top.val τ rfl hτ
        rw [Prod.Lex.toLex_lt_toLex]
        rcases hfur with ⟨h, -⟩ | ⟨h, -, ⟨-, h'⟩ | ⟨-, h', i, ρ, hi, hρ, hlt⟩⟩
        · left
          show B - _ < B - _
          omega
        · right
          refine ⟨by show B - _ = B - _; rw [h], ?_⟩
          rw [Prod.Lex.toLex_lt_toLex]
          left
          show B - _ < B - _
          omega
        · right
          refine ⟨by show B - _ = B - _; rw [h], ?_⟩
          rw [Prod.Lex.toLex_lt_toLex]
          right
          refine ⟨by show B - _ = B - _; rw [h'], ?_⟩
          show D2 < D
          rw [hD2 i ρ hi hρ, hDτ]
          exact hlt

/-- **`World::round`** from no place under way, for a good place that is not finished. -/
theorem round_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (R : RoundRep nodes c w C W heap ps []) (hask : Asked nodes W heap ps [] [])
    (hwf : WfHeap nodes heap)
    {id0 : Usize} {π : Place} (hπ : ps[id0.val]? = some π)
    (hg : Late.GoodP w c.ann π) (hfin : W.finished.val[id0.val]? = some false) :
    eval.query.world.World.round Lemma_irEvalQueryWorldRoundBuffer W heap id0 () ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', RoundRep nodes c w C r.2.1 r.2.2.1 ps' [] ∧
          Asked nodes r.2.1 r.2.2.1 ps' [] [] ∧
          RStep nodes W heap ps r.2.1 r.2.2.1 ps' ∧ r.2.1.finished.val[id0.val]? = some true
      | .Err s => s = .Index ⦄ := by
  unfold eval.query.world.World.round
  have hid : id0.val < ps.length := (List.getElem?_eq_some_iff.mp hπ).1
  have hroom := R.core.placesRoom
  have hbig := usize_big
  refine spec_bind (push_spec R.stack id0 (by omega)) ?_
  rintro ⟨rstack,ns,⟨⟩⟩ ⟨hrstack,hns⟩
  dsimp only at hrstack hns
  subst rstack
  simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨R0,asked⟩ := round_seed R hask hπ hg hfin (ns := ns) (by simpa using hns)
  refine spec_mono (round_loop_spec hS hrep hδ hag R0 hwf (id0 := id0.val) (by simp) asked) ?_
  rintro ⟨r, W1, heap1, ⟨⟩⟩ hr
  cases r with
  | Err s => exact hr
  | Ok u =>
    obtain ⟨ps1, h1, h0, h2, h3⟩ := hr
    exact ⟨ps1, h1, h0, ⟨⟨h2.heap, h2.wf, h2.ctx, h2.kind, h2.places, h2.ways, h2.finished⟩, h2.later⟩, h3⟩

theorem round_place_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (R : RoundRep nodes c w C W heap ps []) (hask : Asked nodes W heap ps [] [])
    (hwf : WfHeap nodes heap)
    {id : Usize} {π : Place} (hπ : ps[id.val]? = some π) (hg : Late.GoodP w c.ann π) :
    eval.query.world.World.round_place Lemma_irEvalQueryWorldRoundBuffer W heap id () ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', RoundRep nodes c w C r.2.1 r.2.2.1 ps' [] ∧
          Asked nodes r.2.1 r.2.2.1 ps' [] [] ∧ RStep nodes W heap ps r.2.1 r.2.2.1 ps' ∧
          r.2.1.finished.val[id.val]? = some true
      | .Err s => s = .Index ⦄ := by
  have hil : id.val < W.finished.val.length := by
    rw [R.core.finishedLen]; exact (List.getElem?_eq_some_iff.mp hπ).1
  unfold eval.query.world.World.round_place
  rw [vec_index_ok (List.getElem?_eq_getElem hil), bind_ok]
  cases hb : W.finished.val[id.val] with
  | true =>
    simp only [↓reduceIte, spec_ok]
    exact ⟨ps, R, hask, .refl hwf, by rw [List.getElem?_eq_getElem hil, hb]⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact round_spec hS hrep hδ hag R hask hwf hπ hg (by rw [List.getElem?_eq_getElem hil, hb])

/-- **`World::round_places`**: the record of every place that the round reads late, among them those
that it finds on the way. -/
theorem round_places_spec (hS : Stage c w) (hrep : c.Fits) (hδ : c.δ = δRust) (hag : Again w)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}
    (R : RoundRep nodes c w C W heap ps []) (hask : Asked nodes W heap ps [] [])
    (hwf : WfHeap nodes heap) :
    eval.query.world.World.round_places Lemma_irEvalQueryWorldRoundBuffer W heap () ⦃ r => match r.1 with
      | .Ok _ => ∃ ps', RoundRep nodes c w C r.2.1 r.2.2.1 ps' [] ∧
          Asked nodes r.2.1 r.2.2.1 ps' [] [] ∧ RStep nodes W heap ps r.2.1 r.2.2.1 ps' ∧
          ∀ i ∈ r.2.1.later.items.val.map (·.val), r.2.1.finished.val[i]? = some true
      | .Err s => s = .Index ⦄ := by
  have hbig := usize_big
  unfold eval.query.world.World.round_places eval.query.world.World.round_places_loop
  apply loop.spec_decr_nat
    (measure := fun x : eval.query.world.World × eval.heap.Heap × Unit × Usize => Usize.max - x.2.2.2.val)
    (inv := fun x => ∃ ps1, RoundRep nodes c w C x.1 x.2.1 ps1 [] ∧ Asked nodes x.1 x.2.1 ps1 [] [] ∧
      RStep nodes W heap ps x.1 x.2.1 ps1 ∧ ∀ (j i : Nat), j < x.2.2.2.val →
        (x.1.later.items.val.map (·.val))[j]? = some i → x.1.finished.val[i]? = some true)
  swap
  · exact ⟨ps, R, hask, .refl hwf, fun j i h => by simp at h⟩
  rintro ⟨W1, heap1, ⟨⟩, k⟩ ⟨ps1, R1, hask1, hst1, hdone⟩
  dsimp only at R1 hask1 hst1 hdone ⊢
  unfold eval.query.world.World.round_places_loop.body
  obtain ⟨xs, hxs, hxg⟩ := R1.core.later
  have hxn := nodup_lt_length hxs.2.1 fun i hi => by
    obtain ⟨_, h, -⟩ := hxg i hi
    exact (List.getElem?_eq_some_iff.mp h).1
  have hroom := R1.core.placesRoom
  have hlen : W1.later.items.val.length = xs.length := by rw [← hxs.1]; simp
  by_cases hk : k.val < W1.later.items.val.length
  swap
  · have hlt : ¬ k < alloc.vec.Vec.len W1.later.items := hk
    simp only [hlt, ↓reduceIte, spec_ok]
    refine ⟨ps1, R1, hask1, hst1, fun i hi => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hi
    have := (List.getElem?_eq_some_iff.mp hj).1
    rw [List.length_map] at this
    exact hdone j i (by omega) hj
  have hlt : k < alloc.vec.Vec.len W1.later.items := hk
  simp only [hlt, ↓reduceIte]
  obtain ⟨id, hid⟩ : ∃ id, W1.later.items.val[k.val]? = some id := ⟨_, List.getElem?_eq_getElem hk⟩
  rw [vec_index_ok hid, bind_ok]
  have hkid : (W1.later.items.val.map (·.val))[k.val]? = some id.val := by
    rw [List.getElem?_map, hid]; rfl
  obtain ⟨π, hπ, hg⟩ := hxg id.val (by rw [← hxs.1]; exact List.mem_of_getElem? hkid)
  refine spec_bind (round_place_spec hS hrep hδ hag R1 hask1 hst1.wf hπ hg) ?_
  rintro ⟨r, W2, heap2, ⟨⟩⟩ hr
  simp only [uncurry]
  cases r with
  | Err s =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, from_err, spec_ok]
    exact hr
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨ps2, R2, hask2, hst2, hf2⟩ := hr
    dsimp only at R2 hask2 hst2 hf2
    step as ⟨k1, hk1⟩
    have hk1' : k1.val = k.val + 1 := by simpa using hk1
    refine ⟨⟨ps2, R2, hask2, hst1.trans hst2, fun j i hj hi => ?_⟩, by omega⟩
    by_cases hjk : j < k.val
    · exact hst2.finished i (hdone j i hjk (QueryWays.pre_get_lt hst2.later
        (by rw [List.length_map]; omega) hi))
    · have hje : j = k.val := by omega
      subst hje
      rw [QueryWays.pre_get hst2.later hkid] at hi
      cases hi
      exact hf2

end Rounds

end Lemma.Link.WorldEnsure
