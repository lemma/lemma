module
public import Proofs.Query.RustWorldEnsure2
public import Proofs.Query.RustKids

/-! Part C9a of goal 5, continued: the invariant of the loop of `World::ensure` and what each turn
keeps of it.

The ghost data: the places `ps` and the roots met `T` of the model, `aw` (for each place waiting
that this `ensure` put on its stack, how many places of `D` were not finished when its step last
stopped) and `e`, the turns so far that grew the world. `D` holds every place that may be on the
stack in a run (`OnStack`, finite: `stack_finite`).

The measure, lexicographic: the places of `D` not finished; `|D|` less the places waiting whose
step stopped since that number last fell (`fresh`); the length of the stack. A turn finishes the
top (the first falls), or pops a finished top (the last falls; the top is not fresh, since nothing
is above it), or stops with a place: then the top is fresh (it was not: a place waiting with
nothing above it has seen the number fall since it stopped). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

variable {w : World} {A : Annotations} {L : Limits}

/-! ## Room -/

theorem advM_mono {g : Nat → Nat} (hg : Grows g) : Monotone (advM g) := by
  intro a b hab
  unfold advM
  have hF := grows_turnF hg
  exact (iterate_mono hF (a + 1) hab).trans (iterate_le_iterate hF (by omega) b)

theorem advB_mono {g gc : Nat → Nat} (hg : Grows g) (hgc : Monotone gc) : Monotone (advB g gc) := by
  intro a b hab
  unfold advB
  have hS := grows_stepF hg
  have hm := advM_mono hg hab
  have h1 : advM g a * (4 * advM g a) + 3 ≤ advM g b * (4 * advM g b) + 3 := by
    have := Nat.mul_le_mul hm (Nat.mul_le_mul_left 4 hm)
    omega
  have := (iterate_mono hS _ hm).trans (iterate_le_iterate hS h1 (advM g b))
  have := hgc hm
  omega

theorem advB_ge {g gc : Nat → Nat} (hg : Grows g) (L : Nat) : L ≤ advB g gc L := by
  unfold advB
  have h1 := advM_ge hg L
  have h2 := le_iterate (grows_stepF hg) (advM g L * (4 * advM g L) + 3) (advM g L)
  omega

/-- The growth of the load, the stack, the roots met and the table `reached` in a turn of `ensure`. -/
def ensH (gc : Nat → Nat) (x : Nat) : Nat := x + 4 * advB kidsG gc x + 2

theorem grows_ensH {gc : Nat → Nat} (hgc : Monotone gc) : Grows (ensH gc) := by
  refine ⟨fun a b hab => ?_, fun n => by unfold ensH; omega⟩
  have := advB_mono grows_kidsG hgc hab
  unfold ensH
  omega

/-- The turns that grow the world are at most `(n + 1) * n + n` for `n` places of `D`. -/
def ensN (n : Nat) : Nat := (n + 1) * n + n

/-! ## The state -/

/-- The id `i` waits because this `ensure` put it on its stack (not an `ensure` around it). -/
def Ours (W0 W : eval.query.world.World) (i : Nat) : Prop :=
  W.waiting.val[i]? = some true ∧ W0.waiting.val[i]? ≠ some true

/-- An entry of the stack: a place at most as high as the entry of `ensure`, asked for, or the
canonical place of one, decided as itself. -/
def Entry (w : World) (A : Annotations) (Ask : List Key → Place → Prop)
    (W : eval.query.world.World) (ps : List Place) (T : List Key) (π : Place) (i : Nat) : Prop :=
  ∃ σ, ps[i]? = some σ ∧ ν w A σ ≤ ν w A π ∧ (Ask T σ ∨
    ∃ ρ, Ask T ρ ∧ Done w T ρ σ ∧ ∃ c : Usize, W.canon.val[i]? = some (some c) ∧ c.val = i)

/-- The places waiting that this `ensure` put on its stack and whose step stopped since the count
of the places not finished last fell. -/
noncomputable def fresh (W0 W : eval.query.world.World) (ps : List Place) (aw : Nat → Nat)
    (cnt : Nat) : Finset Nat :=
  (Finset.range ps.length).filter fun i => Ours W0 W i ∧ aw i = cnt

/-- The measure of the loop. -/
noncomputable def emeas (D : Finset Place) (W0 W : eval.query.world.World) (ps : List Place)
    (aw : Nat → Nat) (st : List Usize) : Nat × Nat × Nat :=
  (unfinCount D W ps, D.card - (fresh W0 W ps aw (unfinCount D W ps)).card, st.length)

/-- **The invariant of the loop of `ensure`**, from the world `W0` (before `ensure`) and the world
`W1`, places `ps1` and roots met `T1` after `World::id` of the entry `π`. -/
structure EInv (nodes : List ir.program.Node) (w : World) (A : Annotations) (wid : Bool)
    (G : List Key → Prop) (Ask : List Key → Place → Prop) (D : Finset Place) (π : Place)
    (gc : Nat → Nat) (W0 : eval.query.world.World) (heap1 : eval.heap.Heap) (ps1 : List Place)
    (T1 : List Key) (a0 Q0 : Nat) (W : eval.query.world.World) (heap : eval.heap.Heap)
    (st : List Usize) (ps : List Place) (T : List Key) (aw : Nat → Nat) (e : Nat) : Prop where
  ext : HeapExtends heap1 heap
  wf : WfHeap nodes heap
  ctx : W.ctx = W0.ctx
  req : RequestRep heap W0.ctx.request w.ctx.req
  fin : ∀ i : Nat, W0.finished.val[i]? = some true → W.finished.val[i]? = some true
  canon : ∀ (i : Nat) (j : Usize), W0.canon.val[i]? = some (some j) →
    W.canon.val[i]? = some (some j)
  outer : ∀ i : Nat, W0.waiting.val[i]? = some true → W.waiting.val[i]? = some true
  w0len : W0.waiting.val.length ≤ ps.length
  wanted : W.wanted.val = []
  psPre : ps1 <+: ps
  TPre : T1 <+: T
  good : G T
  rep : WorldRep nodes heap W w wid ps T
  entries : ∀ u ∈ st, Entry w A Ask W ps T π u.val
  ord : ∀ i : Nat, Ours W0 W i → ∃ (p : Nat) (hp : p < st.length), st[p].val = i ∧
    (∀ (q : Nat) (hq : q < st.length), p < q → Lw w A W ps st[q].val i) ∧
    (unfinCount D W ps < aw i ∨
      ∃ (q : Nat) (hq : q < st.length), p < q ∧ ∃ σ, ps[st[q].val]? = some σ ∧ ¬ IsFin W ps σ)
  outerHigh : ∀ (i : Nat) (σ : Place), W0.waiting.val[i]? = some true → ps[i]? = some σ →
    ν w A π < ν w A σ
  awLe : ∀ i : Nat, Ours W0 W i → unfinCount D W ps ≤ aw i
  cntLe : unfinCount D W ps ≤ a0
  a0Le : a0 ≤ D.card
  eLe : e ≤ (D.card + 1) * (a0 - unfinCount D W ps) + (fresh W0 W ps aw (unfinCount D W ps)).card
  load : load W heap ps + st.length + T.length + W.reached.entries.val.length ≤ (ensH gc)^[e] Q0

/-! ## Facts of the state -/

theorem worldRep_waiting {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {wid : Bool} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) {v : alloc.vec.Vec Bool}
    (hv : v.val.length = ps.length) : WorldRep nodes heap { W with waiting := v } w wid ps T :=
  ⟨h.kind, h.table, h.canonLen, h.swapsLen, h.finishedLen, hv, h.askedLen, h.undecided,
    h.canon, h.finished, h.classes, h.reached, h.renamer, h.swapsLe⟩

theorem worldRep_wanted {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {W : eval.query.world.World} {wid : Bool} {ps : List Place} {T : List Key}
    (h : WorldRep nodes heap W w wid ps T) (v : alloc.vec.Vec eval.outcome.Place) :
    WorldRep nodes heap { W with wanted := v } w wid ps T :=
  ⟨h.kind, h.table, h.canonLen, h.swapsLen, h.finishedLen, h.waitingLen, h.askedLen, h.undecided,
    h.canon, h.finished, h.classes, h.reached, h.renamer, h.swapsLe⟩

/-- An entry of the stack stays one in a world that keeps the decisions, with more places and a
larger table. -/
theorem entry_mono {Ask : List Key → Place → Prop}
    (hAskP : ∀ T T' σ, T <+: T' → Ask T σ → Ask T' σ) {W W' : eval.query.world.World}
    {ps ps' : List Place} {T T' : List Key} {π : Place} {i : Nat}
    (hc : ∀ (i : Nat) (j : Usize), W.canon.val[i]? = some (some j) →
      W'.canon.val[i]? = some (some j))
    (hp : ps <+: ps') (hT : T <+: T') (h : Entry w A Ask W ps T π i) : Entry w A Ask W' ps' T' π i := by
  obtain ⟨σ, hσ, hle, hor⟩ := h
  refine ⟨σ, getElem?_of_prefix hp hσ, hle, ?_⟩
  rcases hor with h | ⟨ρ, hρ, hd, c, hc', hcv⟩
  · exact Or.inl (hAskP _ _ _ hT h)
  · exact Or.inr ⟨ρ, hAskP _ _ _ hT hρ, done_prefix hT hd, c, hc _ _ hc', hcv⟩

/-- The place of an entry is of `D`. -/
theorem entry_mem {Ask : List Key → Place → Prop} {G : List Key → Prop} {D : Finset Place}
    (hD : ∀ T σ, G T → OnStack w Ask T σ → σ ∈ D) {W : eval.query.world.World}
    {ps : List Place} {T : List Key} {π : Place} {i : Nat} (hG : G T)
    (h : Entry w A Ask W ps T π i) : ∃ σ, ps[i]? = some σ ∧ σ ∈ D := by
  obtain ⟨σ, hσ, -, hor⟩ := h
  refine ⟨σ, hσ, hD T σ hG ?_⟩
  rcases hor with h | ⟨ρ, hρ, hd, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨ρ, hρ, hd⟩

/-- The fresh places are distinct places of `D` other than any given place of `D` not among them. -/
theorem fresh_card_le {W0 W : eval.query.world.World} {ps : List Place} {aw : Nat → Nat}
    {cnt : Nat} {D : Finset Place} (hnd : ps.Nodup)
    (hmem : ∀ i ∈ fresh W0 W ps aw cnt, ∃ σ, ps[i]? = some σ ∧ σ ∈ D) :
    (fresh W0 W ps aw cnt).card ≤ D.card := by
  refine le_of_le_of_eq (Finset.card_le_card_of_injOn (t := D.map Function.Embedding.some)
    (fun i => ps[i]?) (fun i hi => ?_) ?_) (Finset.card_map _)
  · obtain ⟨σ, hσ, hD⟩ := hmem i hi
    show ps[i]? ∈ D.map Function.Embedding.some
    rw [Finset.mem_map]
    exact ⟨σ, hD, hσ.symm⟩
  · intro i hi j hj he
    obtain ⟨σ, hσ, -⟩ := hmem i hi
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hσ).1 hnd).mp he

/-! ## The top of the stack -/

/-- An id that waits for this `ensure` is not the top unless it is at the top, and then nothing is
above it: so the top is not fresh. -/
theorem ours_top {D : Finset Place} {W0 W : eval.query.world.World} {ps : List Place}
    {aw : Nat → Nat} {st : List Usize} {t : Usize}
    (hord : ∀ i : Nat, Ours W0 W i → ∃ (p : Nat) (hp : p < (st ++ [t]).length),
      (st ++ [t])[p].val = i ∧
      (∀ (q : Nat) (hq : q < (st ++ [t]).length), p < q → Lw w A W ps (st ++ [t])[q].val i) ∧
      (unfinCount D W ps < aw i ∨ ∃ (q : Nat) (hq : q < (st ++ [t]).length), p < q ∧
        ∃ σ, ps[(st ++ [t])[q].val]? = some σ ∧ ¬ IsFin W ps σ))
    (h : Ours W0 W t.val) : unfinCount D W ps < aw t.val := by
  obtain ⟨p, hp, hpt, habove, hor⟩ := hord _ h
  have hlast : (st ++ [t])[st.length]'(by simp) = t := by simp
  have hpl : p = st.length := by
    by_contra hne
    have hlt : p < st.length := by simp at hp; omega
    have := habove st.length (by simp) hlt
    rw [hlast] at this
    exact lw_irrefl this
  rcases hor with hlt | ⟨q, hq, hpq, -⟩
  · exact hlt
  · simp at hq; omega

/-- An id that waits for this `ensure`, other than the top, sits below the top, which is lower. -/
theorem ours_below {D : Finset Place} {W0 W : eval.query.world.World} {ps : List Place}
    {aw : Nat → Nat} {st : List Usize} {t : Usize}
    (hord : ∀ i : Nat, Ours W0 W i → ∃ (p : Nat) (hp : p < (st ++ [t]).length),
      (st ++ [t])[p].val = i ∧
      (∀ (q : Nat) (hq : q < (st ++ [t]).length), p < q → Lw w A W ps (st ++ [t])[q].val i) ∧
      (unfinCount D W ps < aw i ∨ ∃ (q : Nat) (hq : q < (st ++ [t]).length), p < q ∧
        ∃ σ, ps[(st ++ [t])[q].val]? = some σ ∧ ¬ IsFin W ps σ))
    {i : Nat} (h : Ours W0 W i) (hne : i ≠ t.val) :
    ∃ (p : Nat) (hp : p < st.length), st[p].val = i ∧
      (∀ (q : Nat) (hq : q < st.length), p < q → Lw w A W ps st[q].val i) ∧
      Lw w A W ps t.val i ∧
      (unfinCount D W ps < aw i ∨ ∃ (q : Nat) (hq : q < (st ++ [t]).length), p < q ∧
        ∃ σ, ps[(st ++ [t])[q].val]? = some σ ∧ ¬ IsFin W ps σ) := by
  obtain ⟨p, hp, hpt, habove, hor⟩ := hord _ h
  have hpl : p < st.length := by
    by_contra hc
    have : p = st.length := by simp at hp; omega
    subst this
    simp at hpt
    exact hne hpt.symm
  refine ⟨p, hpl, ?_, fun q hq hpq => ?_, ?_, hor⟩
  · rw [List.getElem_append_left hpl] at hpt; exact hpt
  · have := habove q (by simp; omega) hpq
    rw [List.getElem_append_left hq] at this
    exact this
  · have := habove st.length (by simp) hpl
    simpa using this

/-- The places waiting after the flag of the top is set to `b`. -/
theorem waiting_set {v : List Bool} {t i : Nat} {b : Bool} (ht : t < v.length) :
    (v.set t b)[i]? = if i = t then some b else v[i]? := by
  split
  · rename_i h; subst h; exact List.getElem?_set_self ht
  · rename_i h; exact List.getElem?_set_ne (Ne.symm h)

/-- The entry of the top is not waiting for an `ensure` around this one. -/
theorem top_not_outer {Ask : List Key → Place → Prop} {W0 W : eval.query.world.World}
    {ps : List Place} {T : List Key} {π : Place}
    (hout : ∀ (i : Nat) (σ : Place), W0.waiting.val[i]? = some true → ps[i]? = some σ →
      ν w A π < ν w A σ) {t : Nat} (he : Entry w A Ask W ps T π t) :
    W0.waiting.val[t]? ≠ some true := by
  intro h
  obtain ⟨σ, hσ, hle, -⟩ := he
  exact absurd (hout t σ h hσ) (not_lt.mpr hle)

section Turn

variable {nodes : List ir.program.Node} {wid : Bool} {gc : Nat → Nat} {G : List Key → Prop}
  {Ask : List Key → Place → Prop} {D : Finset Place} {π : Place} {W0 : eval.query.world.World}
  {heap1 : eval.heap.Heap} {ps1 : List Place} {T1 : List Key} {a0 Q0 : Nat}

/-- **A turn at a finished top**: `advance` gives `Ok` at once; the top is popped, and is not fresh,
so the count and the fresh places stay and the stack is shorter. -/
theorem turn_fin {W : eval.query.world.World} {heap : eval.heap.Heap} {st : List Usize} {t : Usize}
    {ps : List Place} {T : List Key} {aw : Nat → Nat} {e : Nat}
    (I : EInv nodes w A wid G Ask D π gc W0 heap1 ps1 T1 a0 Q0 W heap (st ++ [t]) ps T aw e)
    (hfin : W.finished.val[t.val]? = some true) {v : alloc.vec.Vec Bool}
    (hv : v.val = W.waiting.val.set t.val false) :
    EInv nodes w A wid G Ask D π gc W0 heap1 ps1 T1 a0 Q0 { W with waiting := v } heap st ps T aw
      e ∧ Lex3 (emeas D W0 { W with waiting := v } ps aw st) (emeas D W0 W ps aw (st ++ [t])) := by
  have het : Entry w A Ask W ps T π t.val := I.entries t (by simp)
  have hnout := top_not_outer I.outerHigh het
  obtain ⟨ρ, hρ, -, -⟩ := het
  have htl : t.val < W.waiting.val.length := by
    rw [I.rep.waitingLen]; exact (List.getElem?_eq_some_iff.mp hρ).1
  have hwv : ∀ i : Nat, v.val[i]? = if i = t.val then some false else W.waiting.val[i]? := by
    intro i; rw [hv]; exact waiting_set htl
  have hours : ∀ i : Nat, Ours W0 { W with waiting := v } i ↔ Ours W0 W i ∧ i ≠ t.val := by
    intro i
    unfold Ours
    show v.val[i]? = some true ∧ _ ↔ _
    rw [hwv i]
    by_cases hi : i = t.val
    · simp [hi]
    · simp [hi]
  have hcnt : unfinCount D { W with waiting := v } ps = unfinCount D W ps := rfl
  have hfr : fresh W0 { W with waiting := v } ps aw (unfinCount D W ps) =
      fresh W0 W ps aw (unfinCount D W ps) := by
    unfold fresh
    refine Finset.filter_congr fun i _ => ?_
    rw [hours i]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, fun he => ?_⟩, h2⟩
      subst he
      have := ours_top I.ord h1
      omega
  have hfinρ : IsFin W ps ρ := ⟨t.val, hρ, hfin⟩
  refine ⟨⟨I.ext, I.wf, I.ctx, I.req, I.fin, I.canon, fun i hi => ?_, I.w0len, I.wanted, I.psPre, I.TPre,
    I.good, worldRep_waiting I.rep (by rw [hv, List.length_set]; exact I.rep.waitingLen),
    fun u hu => I.entries u (List.mem_append_left _ hu), fun i hi => ?_, I.outerHigh,
    fun i hi => I.awLe i ((hours i).mp hi).1, I.cntLe, I.a0Le, ?_, ?_⟩, ?_⟩
  · show v.val[i]? = some true
    rw [hwv i]
    have : i ≠ t.val := fun he => hnout (he ▸ hi)
    simp only [this, ↓reduceIte]
    exact I.outer i hi
  · obtain ⟨h1, hne⟩ := (hours i).mp hi
    obtain ⟨p, hp, hpt, habove, -, hor⟩ := ours_below I.ord h1 hne
    refine ⟨p, hp, hpt, habove, ?_⟩
    rcases hor with hlt | ⟨q, hq, hpq, σ, hσ, hnf⟩
    · exact Or.inl hlt
    · right
      have hql : q < st.length := by
        by_contra hc
        have : q = st.length := by simp at hq; omega
        subst this
        simp at hσ
        rw [hρ] at hσ
        cases hσ
        exact hnf hfinρ
      refine ⟨q, hql, hpq, σ, ?_, hnf⟩
      rw [List.getElem_append_left hql] at hσ
      exact hσ
  · show e ≤ _
    rw [hcnt, hfr]
    exact I.eLe
  · have := I.load
    simp only [List.length_append, List.length_singleton] at this
    unfold load at this ⊢
    show _ ≤ _
    simp only at this ⊢
    omega
  · unfold emeas Lex3
    rw [hcnt, hfr]
    simp

/-- The fresh places are places of `D`. -/
theorem fresh_le {W : eval.query.world.World} {heap : eval.heap.Heap} {st : List Usize}
    {ps : List Place} {T : List Key} {aw : Nat → Nat} {e : Nat}
    (hD : ∀ T σ, G T → OnStack w Ask T σ → σ ∈ D)
    (I : EInv nodes w A wid G Ask D π gc W0 heap1 ps1 T1 a0 Q0 W heap st ps T aw e) (c : Nat) :
    (fresh W0 W ps aw c).card ≤ D.card := by
  refine fresh_card_le I.rep.table.2.1 fun i hi => ?_
  have hi' := (Finset.mem_filter.mp hi).2.1
  obtain ⟨p, hp, hpi, -⟩ := I.ord i hi'
  have := entry_mem hD I.good (I.entries _ (List.getElem_mem hp))
  rw [hpi] at this
  exact this

/-- The places waiting outside this `ensure` stay higher than the entry with more places. -/
theorem outerHigh_mono {W0 : eval.query.world.World} {ps ps' : List Place}
    (hl : W0.waiting.val.length ≤ ps.length) (hp : ps <+: ps')
    (h : ∀ (i : Nat) (σ : Place), W0.waiting.val[i]? = some true → ps[i]? = some σ →
      ν w A π < ν w A σ) :
    ∀ (i : Nat) (σ : Place), W0.waiting.val[i]? = some true → ps'[i]? = some σ →
      ν w A π < ν w A σ := by
  intro i σ hi hσ
  have hil : i < ps.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    omega
  have hps : ps[i]? = some ps[i] := List.getElem?_eq_getElem hil
  have e := (getElem?_of_prefix hp hps).symm.trans hσ
  cases e
  exact h i _ hi hps

/-- The ids that wait in a world whose flags are those of `W` but at the top, which does not wait. -/
theorem ours_iff {W W2 : eval.query.world.World} {t : Nat}
    (hv : ∀ i : Nat, i ≠ t → (W2.waiting.val[i]? = some true ↔ W.waiting.val[i]? = some true))
    (ht : W2.waiting.val[t]? ≠ some true) (i : Nat) :
    Ours W0 W2 i ↔ Ours W0 W i ∧ i ≠ t := by
  unfold Ours
  by_cases hi : i = t
  · subst hi
    simp only [ne_eq, not_true_eq_false, and_false, iff_false, not_and]
    exact fun h => absurd h ht
  · rw [hv i hi]
    simp [hi]

/-- The flags after `advance` (which keeps them, padding with `false`) with the top set to `false`. -/
theorem flags_after {W Wy : eval.query.world.World} {t : Nat} {v0 v : alloc.vec.Vec Bool}
    (hv0 : v0.val = W.waiting.val.set t true) (htl : t < W.waiting.val.length) {k : Nat}
    (hk : Wy.waiting.val = v0.val ++ List.replicate k false)
    (hv : v.val = Wy.waiting.val.set t false) :
    (∀ i : Nat, i ≠ t → (v.val[i]? = some true ↔ W.waiting.val[i]? = some true)) ∧
      v.val[t]? ≠ some true := by
  have htl' : t < Wy.waiting.val.length := by rw [hk, hv0]; simp; omega
  constructor
  · intro i hi
    rw [hv, waiting_set htl', ite_eq_right hi, hk]
    by_cases hil : i < v0.val.length
    · rw [List.getElem?_append_left hil, hv0, waiting_set htl, ite_eq_right hi]
    · rw [List.getElem?_append_right (by omega)]
      have : W.waiting.val[i]? = none := by
        apply List.getElem?_eq_none
        rw [hv0, List.length_set] at hil
        omega
      rw [this]
      simp [List.getElem?_replicate]
  · rw [hv, waiting_set htl', ite_eq_left rfl]
    simp

/-- **A turn at a top not finished that `advance` finishes**: the top is popped, the count falls. -/
theorem turn_ok (hAskP : ∀ T T' σ, T <+: T' → Ask T σ → Ask T' σ)
    (hD : ∀ T σ, G T → OnStack w Ask T σ → σ ∈ D) (hgc : Monotone gc)
    {W : eval.query.world.World} {heap : eval.heap.Heap} {st : List Usize} {t : Usize}
    {ps : List Place} {T : List Key} {aw : Nat → Nat} {e : Nat}
    (I : EInv nodes w A wid G Ask D π gc W0 heap1 ps1 T1 a0 Q0 W heap (st ++ [t]) ps T aw e)
    (hnf : W.finished.val[t.val]? = some false) {v0 : alloc.vec.Vec Bool}
    (hv0 : v0.val = W.waiting.val.set t.val true)
    {Wy : eval.query.world.World} {heapy : eval.heap.Heap} {ps' : List Place} {T' : List Key}
    (hext : HeapExtends heap heapy) (hwf : WfHeap nodes heapy) (hctx : Wy.ctx = W.ctx)
    (hk : KeepsW { W with waiting := v0 } Wy) (hps : ps <+: ps') (hT : T <+: T') (hG : G T')
    (hrep : WorldRep nodes heapy Wy w wid ps' T')
    (hl : load Wy heapy ps' ≤ advB kidsG gc (load W heap ps))
    (hTl : T'.length + Wy.reached.entries.val.length ≤
      T.length + W.reached.entries.val.length + advB kidsG gc (load W heap ps))
    (hwant : Wy.wanted = W.wanted) (hfy : Wy.finished.val[t.val]? = some true)
    {v : alloc.vec.Vec Bool} (hv : v.val = Wy.waiting.val.set t.val false) :
    EInv nodes w A wid G Ask D π gc W0 heap1 ps1 T1 a0 Q0 { Wy with waiting := v } heapy st ps' T'
      aw (e + 1) ∧
      Lex3 (emeas D W0 { Wy with waiting := v } ps' aw st) (emeas D W0 W ps aw (st ++ [t])) := by
  have het : Entry w A Ask W ps T π t.val := I.entries t (by simp)
  have hnout := top_not_outer I.outerHigh het
  obtain ⟨ρ, hρ, -, -⟩ := het
  have htl : t.val < W.waiting.val.length := by
    rw [I.rep.waitingLen]; exact (List.getElem?_eq_some_iff.mp hρ).1
  obtain ⟨kf, kc, ⟨kw, hkw⟩, -⟩ := hk
  have hflags := flags_after hv0 htl hkw hv
  have hours := ours_iff (W0 := W0) (W2 := { Wy with waiting := v }) hflags.1 hflags.2
  set W2 : eval.query.world.World := { Wy with waiting := v } with hW2
  have hfin2 : ∀ i : Nat, W.finished.val[i]? = some true → W2.finished.val[i]? = some true :=
    fun i h => kf i h
  have hcan2 : ∀ (i : Nat) (j : Usize), W.canon.val[i]? = some (some j) →
      W2.canon.val[i]? = some (some j) := fun i j h => kc i j h
  -- the count falls
  have hρD : ρ ∈ D := by
    obtain ⟨σ, hσ, hD'⟩ := entry_mem hD I.good (I.entries t (by simp))
    rw [hρ] at hσ; cases hσ; exact hD'
  have hnot : ¬ IsFin W ps ρ := by
    rintro ⟨i, hi, hfi⟩
    have e' := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 I.rep.table.2.1).mp
      (hi.trans hρ.symm)
    rw [e', hnf] at hfi
    cases hfi
  have hlt : unfinCount D W2 ps' < unfinCount D W ps :=
    unfinCount_lt D hfin2 hps hρD hnot ⟨t.val, getElem?_of_prefix hps hρ, hfy⟩
  have hfrW := fresh_le hD I (unfinCount D W ps)
  have hcle := I.cntLe
  have ha0 := I.a0Le
  refine ⟨⟨heapExtends_trans I.ext hext, hwf, hctx.trans I.ctx, gv_requestRep_ext hext I.req, fun i h => hfin2 i (I.fin i h),
    fun i j h => hcan2 i j (I.canon i j h), fun i hi => ?_, I.w0len.trans hps.length_le,
    by rw [show W2.wanted = Wy.wanted from rfl, hwant]; exact I.wanted, I.psPre.trans hps,
    I.TPre.trans hT, hG, worldRep_waiting hrep (by rw [hv, List.length_set]; exact hrep.waitingLen),
    fun u hu => entry_mono hAskP hcan2 hps hT (I.entries u (List.mem_append_left _ hu)),
    fun i hi => ?_, outerHigh_mono I.w0len hps I.outerHigh, fun i hi => ?_, hlt.le.trans hcle,
    ha0, ?_, ?_⟩, Or.inl hlt⟩
  · have : i ≠ t.val := fun he => hnout (he ▸ hi)
    exact (hflags.1 i this).mpr (I.outer i hi)
  · obtain ⟨h1, hne⟩ := (hours i).mp hi
    obtain ⟨p, hp, hpt, habove, -, -⟩ := ours_below I.ord h1 hne
    refine ⟨p, hp, hpt, fun q hq hpq => lw_mono hcan2 hps (habove q hq hpq), Or.inl ?_⟩
    exact lt_of_lt_of_le hlt (I.awLe i h1)
  · obtain ⟨h1, -⟩ := (hours i).mp hi
    exact (hlt.trans_le (I.awLe i h1)).le
  · -- e + 1 ≤ ...
    have hE := I.eLe
    have hx : a0 - unfinCount D W ps + 1 ≤ a0 - unfinCount D W2 ps' := by omega
    have := Nat.mul_le_mul_left (D.card + 1) hx
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · have hQ := I.load
    have hH := grows_ensH hgc
    have hB : advB kidsG gc (load W heap ps) ≤
        advB kidsG gc (load W heap ps + (st ++ [t]).length + T.length +
          W.reached.entries.val.length) := advB_mono grows_kidsG hgc (by omega)
    rw [Function.iterate_succ_apply']
    refine le_trans ?_ (hH.1 hQ)
    have hl2 : load W2 heapy ps' = load Wy heapy ps' := rfl
    have hr2 : W2.reached = Wy.reached := rfl
    rw [hl2, hr2]
    simp only [List.length_append, List.length_singleton] at hTl hB ⊢
    unfold ensH
    omega

end Turn

end Lemma.Link.QueryWorld
