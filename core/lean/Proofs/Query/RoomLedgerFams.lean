module
public import Proofs.Query.RoomCountCntRest
public import Proofs.Query.RustWorldRulesRec
public import Proofs.Query.RustWorldSwap

/-! Route B, layer 4 (rd-run-17, job 4): **the families the Rust keeps in the records of a world**
(`FamInv`), a field of the world ledger.

The Rust sets a record at two places only (world.rs): `advance` sets the record `compute` built at a
canonical place (`canon[id] = Some(id)`), whose families are the place itself or families of the
records of its element sources (`FamSrc`, `srcs` of `QueryRecord`); `materialize` sets at a decided
place `id` (`canon[id] = Some(c)`, `c ≠ id`) the record of `c` with the swaps of `id` undone, last
swap first (`Ren.materialize`). `FamInv` says exactly that of every finished place: at a canonical
place, every family is the place or a family of the record of a finished place it reaches by one
`FamStep` (`FamOk`); at a decided place, the record is the record of a finished place `materialize`d
by swaps that take the place to it (`MatOf`, the closure of the records under the swaps of
`materialize`). `famStep_of_srcs` is the step from `srcs` to `FamStep` for an exact record.

rd-run-24: at a canonical place the clause also holds the keys that `compute` interned there
through `given_rules` (`GivenHeld`): the key of the member with positions `0` made `1`
(`supplies`) and the key of the member (`given_rules`). A later visit of the place by `close`
interns those keys again, and they are then held (`supplies` adds no cell). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Record Lemma.Link.RoomCount

variable {nodes : List ir.program.Node} {w : World}

/-! ## From the element sources to `FamStep` -/

theorem mem_pendingPlaces {ts : List Thunk} {ρ : Place} (h : ρ ∈ pendingPlaces ts) :
    ∃ e Ψ, ρ = ⟨Ψ, e⟩ ∧ Thunk.pending e Ψ ∈ ts := by
  obtain ⟨t, ht, hp⟩ := List.mem_filterMap.mp h
  cases t with
  | pending e Ψ =>
    simp only [pendingPlace, Option.some.injEq] at hp
    exact ⟨e, Ψ, hp.symm, ht⟩
  | ready _ => simp [pendingPlace] at hp

theorem pendingPlace_eq {t : Thunk} {ρ : Place} (h : pendingPlace t = some ρ) :
    ∃ e Ψ, ρ = ⟨Ψ, e⟩ ∧ t = .pending e Ψ := by
  cases t with
  | pending e Ψ =>
    simp only [pendingPlace, Option.some.injEq] at h
    exact ⟨e, Ψ, h.symm, rfl⟩
  | ready _ => simp [pendingPlace] at h

/-- A list of the rep of an exact record (or of the empty record) is an outcome of the place. -/
theorem mayOut_of_listsOf {π : Place} {a : ARec} (h : ARec.Rep w π a ∨ a = noRec) {v : Value}
    (hv : v ∈ listsOf a.rep) : MayOut w π (.val v) := by
  rcases h with h | rfl
  · cases hr : a.rep with
    | top p => rw [hr] at hv; simp [listsOf] at hv
    | single x => rw [hr] at hv; simp [listsOf] at hv
    | plain f p =>
      rw [hr] at hv
      have hll : v.IsListLike := h.listsLike v (by rw [hr]; exact hv)
      exact (h.lists v hll).mpr (by rw [hr]; exact hv)
  · simp [noRec, ARep.empty, listsOf, AParts.empty] at hv

/-- An element of the record of a place (or of the empty record) is an element of the place. -/
theorem elemFrom_of_elems {π : Place} {a : ARec} (h : ARec.Rep w π a ∨ a = noRec) {t : Thunk}
    (ht : t ∈ a.elems) : ElemFrom w π t := by
  rcases h with h | rfl
  · exact (h.elems t).mpr (Or.inl ht)
  · simp [noRec] at ht

theorem place_eta {π : Place} {x : Expr} (h : π.expr = x) : π = ⟨π.frame, x⟩ := by
  cases π; simp_all

/-- **A place among the element sources of an exact record is a `FamStep`** of the place: the
places read whose value it passes on and the members it reads are reads (`readsOwn`), the picked,
first, last and found elements are `ElemFar`, the fallback is `FamStep.fallback`. The records `R`
are exact or empty. -/
theorem famStep_of_srcs {R : Place → ARec} (hR : ∀ x, ARec.Rep w x (R x) ∨ R x = noRec)
    {π ρ : Place} {a : ARec} (ha : ARec.Rep w π a) (h : ρ ∈ srcs w R π a.reads) :
    FamStep w π ρ := by
  simp only [srcs, List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · -- fallback
    unfold fallbackSrc at h
    split at h
    · rename_i l e hx
      split_ifs at h with hc
      · rw [List.mem_singleton] at h
        subst h
        rw [place_eta hx]
        exact .fallback hc.1 hc.2.1
      · simp at h
    · simp at h
  · -- pass
    exact .pass (ha.readsOwn ρ (List.mem_filter.mp h).1)
      (of_decide_eq_true (List.mem_filter.mp h).2)
  · -- member
    unfold memberSrc at h
    split at h
    · rename_i e l ds ty heq
      simp only [List.mem_filter, List.mem_filterMap, decide_eq_true_eq] at h
      obtain ⟨⟨j, hj, hp⟩, -⟩ := h
      simp only [memberPlace?, memberOf?, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hp
      obtain ⟨m, ⟨D, hD, hm'⟩, rfl⟩ := hp
      rcases hR ⟨π.frame, e⟩ with hr | hr
      · rw [place_eta heq]
        exact .far (.member ((hr.insts j).mpr hj) hD hm')
      · rw [hr] at hj
        simp [noRec, ARep.empty, AParts.empty, ARep.parts] at hj
    · simp at h
  · -- picked
    unfold pickedSrc pickReads at h
    split at h
    · rename_i l hl
      split_ifs at h
      · obtain ⟨e, Ψ, rfl, ht⟩ := mem_pendingPlaces h
        rw [place_eta (rfl : π.expr = π.expr)]
        exact .far (.picked hl (elemFrom_of_elems (hR _) ht))
      · simp at h
    · simp at h
  · -- first, last
    unfold endSrc at h
    split at h
    · rename_i l hx
      have hy := (List.mem_filter.mp h).1
      obtain ⟨v, hv, hb⟩ := List.mem_filterMap.mp hy
      have hm := mayOut_of_listsOf (hR _) hv
      cases hs : v.asList? with
      | none => rw [hs] at hb; simp at hb
      | some ts =>
        rw [hs] at hb
        cases ht : ts with
        | nil => rw [ht] at hb; simp [endOf] at hb
        | cons t ts' =>
          rw [ht] at hb hs
          simp only [Option.bind_some, endOf, ite_true, List.head?_cons] at hb
          obtain ⟨e, Ψ, rfl, rfl⟩ := pendingPlace_eq hb
          rw [place_eta hx]
          exact .far (.head hm hs)
    · rename_i l hx
      have hy := (List.mem_filter.mp h).1
      obtain ⟨v, hv, hb⟩ := List.mem_filterMap.mp hy
      have hm := mayOut_of_listsOf (hR _) hv
      cases hs : v.asList? with
      | none => rw [hs] at hb; simp at hb
      | some ts =>
        rw [hs] at hb
        simp only [Option.bind_some, endOf, Bool.false_eq_true, ite_false] at hb
        cases hl : ts.getLast? with
        | none => rw [hl] at hb; simp at hb
        | some t =>
          rw [hl] at hb
          obtain ⟨e, Ψ, rfl, rfl⟩ := pendingPlace_eq hb
          rw [place_eta hx]
          exact .far (.tail hm hs hl)
    · simp at h
  · -- found
    unfold foundSrc at h
    split at h
    · rename_i l c hx
      obtain ⟨v, hv, hf⟩ := List.mem_flatMap.mp h
      have hm := mayOut_of_listsOf (hR _) hv
      cases hs : v.asList? with
      | none => rw [hs] at hf; simp [foundIn] at hf
      | some ts =>
        rw [hs] at hf
        simp only [foundIn, Option.getD_some] at hf
        obtain ⟨o, ho, hoe⟩ := List.mem_filterMap.mp hf
        obtain ⟨k, hk, hko⟩ := List.mem_mapIdx.mp ho
        split_ifs at hko
        · subst hoe
          obtain ⟨e, Ψ, rfl, ht⟩ := pendingPlace_eq hko
          rw [place_eta hx]
          exact .far (.found hm hs (by rw [List.getElem?_eq_getElem hk, ht]))
        · subst hko; simp at hoe
    · simp at h

/-! ## The invariant -/

/-- **The keys `compute` interned at a free `given` place `τ`, held by the heap** (rd-run-24): at a
`given l` that no argument binds, `given_rules` calls `supplies`, which interns the key of the
member with positions `0` made `1` (`zero_to_one`, `path_push`), and then interns the key of the
member (`path_push`), before `given_reads` may stop. The prefixes of a key held are held
(`keyHeld_prefix`). -/
def GivenHeld (heap : eval.heap.Heap) (τ : Place) : Prop :=
  ∀ l fb, τ.expr = .given l fb → τ.frame.instance.argument l = none →
    (∃ i, PathRep heap i (Demand.zeroToOne τ.frame.instance.path ++ [.label l])) ∧
      ∃ i, PathRep heap i (τ.frame.instance.path ++ [.label l])

theorem givenHeld_mono {heap heap' : eval.heap.Heap} {τ : Place} (h : GivenHeld heap τ)
    (he : HeapExtends heap heap') : GivenHeld heap' τ := fun l fb he1 ha => by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h l fb he1 ha
  exact ⟨⟨i, heapExtends_path he hi⟩, ⟨j, heapExtends_path he hj⟩⟩

/-- The member places referenced by the name and projection branches of `form_set`. -/
inductive FormMember (w : World) : Place → Place → Prop
  | name {Φ : Frame} {l : Nat} {σ : Place} (hm : memberPlace? w l Φ.instance = some σ) :
      FormMember w ⟨Φ, .name l⟩ σ
  | project {Φ : Frame} {e : Expr} {l : Nat} {ds : Finset Nat} {ty : Ty} {J : Instance}
      {σ : Place} (hj : MayOut w ⟨Φ, e⟩ (.val (.inst J))) (hm : memberPlace? w l J = some σ) :
      FormMember w ⟨Φ, .project e l ds ty⟩ σ

/-- Each member frame has a cell by the time the canonical place finishes. -/
def FormFrames (nodes : List ir.program.Node) (heap : eval.heap.Heap) (w : World) (π : Place) : Prop :=
  ∀ σ, FormMember w π σ → ∃ i, FrameRep nodes heap i σ.frame

theorem formFrames_mono {heap heap' : eval.heap.Heap} {π : Place} (h : FormFrames nodes heap w π)
    (he : HeapExtends heap heap') : FormFrames nodes heap' w π :=
  fun σ hm => (h σ hm).imp fun _ => Lists.frameMono he

/-- **The families of the record `a` of `τ` come by one `FamStep`**: each is `τ` or a family of the
record of a finished place that `τ` reaches by a `FamStep`. -/
def FamOk (nodes : List ir.program.Node) (w : World) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (τ : Place) (a : ARec) : Prop :=
  ∀ σ ∈ a.families, σ = τ ∨
    ∃ ρ b, FamStep w τ ρ ∧ FinRec nodes W heap ps ρ b ∧ σ ∈ b.families

/-- **The record `a` of `τ` is a record of a finished place, materialized**: swaps that take `τ` to
that place, each of two roots of one class at a place of their regions, undone on its record. The
place copied is at a canonical index (`MatCanon`, the form of LCN's `MatOfC`): world.rs
`materialize` copies the record of `canon[id] = Some(c)`, and `canonicalize` decided `c` as its own
canonical place (`canon[c] = Some(c)`, `WorldRep.canon`). -/
def MatOf (nodes : List ir.program.Node) (w : World) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) (τ : Place) (a : ARec) : Prop :=
  ∃ (ks : List (Key × Key)) (τc : Place) (a0 : ARec), SwapsOk w ks τ ∧ canonOf ks τ = τc ∧
    FinRec nodes W heap ps τc a0 ∧ a = Ren.materialize ks a0 ∧
    ∃ (j : Nat) (cj : Usize), ps[j]? = some τc ∧ W.canon.val[j]? = some (some cj) ∧ cj.val = j

/-- **The families the Rust keeps**: every finished place has its record; at a canonical place
(`canon[i] = Some(i)`) its families come by one `FamStep` (`FamOk`) and the keys `compute` interned
at it are held (`GivenHeld`), at a place decided for another its record is materialized
(`MatOf`). -/
def FamInv (nodes : List ir.program.Node) (w : World) (W : eval.query.world.World)
    (heap : eval.heap.Heap) (ps : List Place) : Prop :=
  ∀ (i : Nat) (τ : Place), ps[i]? = some τ → W.finished.val[i]? = some true →
    ∃ a, FinRec nodes W heap ps τ a ∧ ∀ c : Usize, W.canon.val[i]? = some (some c) →
      (c.val = i → FamOk nodes w W heap ps τ a ∧ GivenHeld heap τ ∧ FormFrames nodes heap w τ) ∧
        (c.val ≠ i → MatOf nodes w W heap ps τ a)

theorem famInv_nil (W : eval.query.world.World) (heap : eval.heap.Heap) :
    FamInv nodes w W heap [] := by
  intro i τ hi
  simp at hi

/-! ## Kept by the worlds that keep the records -/

section Keep

variable {W W' : eval.query.world.World} {heap heap' : eval.heap.Heap} {ps ps' : List Place}

/-- A finished record stays with a world that keeps the finished places and their records. -/
theorem finRec_keep (hfin : ∀ i : Nat, W.finished.val[i]? = some true →
      W'.finished.val[i]? = some true) (hrec : RecKeep W W') (he : HeapExtends heap heap')
    (hp : ps <+: ps') {ρ : Place} {a : ARec} (h : FinRec nodes W heap ps ρ a) :
    FinRec nodes W' heap' ps' ρ a := by
  obtain ⟨i, r, hi, hf, hr, hra⟩ := h
  exact ⟨i, r, getElem?_of_prefix hp hi, hfin i hf, hrec i r hf hr,
    recordRep_prefix hp (recordRep_mono he hra)⟩

theorem famOk_keep (hfin : ∀ i : Nat, W.finished.val[i]? = some true →
      W'.finished.val[i]? = some true) (hrec : RecKeep W W') (he : HeapExtends heap heap')
    (hp : ps <+: ps') {τ : Place} {a : ARec} (h : FamOk nodes w W heap ps τ a) :
    FamOk nodes w W' heap' ps' τ a := by
  intro σ hσ
  rcases h σ hσ with h | ⟨ρ, b, hs, hb, hσb⟩
  · exact Or.inl h
  · exact Or.inr ⟨ρ, b, hs, finRec_keep hfin hrec he hp hb, hσb⟩

theorem matOf_keep (hfin : ∀ i : Nat, W.finished.val[i]? = some true →
      W'.finished.val[i]? = some true) (hrec : RecKeep W W')
    (hcanF : ∀ (i : Nat) (j : Usize), W.canon.val[i]? = some (some j) →
      W'.canon.val[i]? = some (some j)) (he : HeapExtends heap heap')
    (hp : ps <+: ps') {τ : Place} {a : ARec} (h : MatOf nodes w W heap ps τ a) :
    MatOf nodes w W' heap' ps' τ a := by
  obtain ⟨ks, τc, a0, hok, hc, hf, rfl, j, cj, hj, hcj, hcje⟩ := h
  exact ⟨ks, τc, a0, hok, hc, finRec_keep hfin hrec he hp hf, rfl, j, cj, getElem?_of_prefix hp hj,
    hcanF j cj hcj, hcje⟩

/-- **`FamInv` is kept by a world that finishes no place, keeps the finished places, their
canonical places and their records**, with a grown heap and more places. -/
theorem famInv_keep (h : FamInv nodes w W heap ps) (hlen : W.finished.val.length = ps.length)
    (hnf : ∀ i : Nat, W'.finished.val[i]? = some true → W.finished.val[i]? = some true)
    (hfin : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true)
    (hcan' : ∀ (i : Nat) (j : Usize), W.finished.val[i]? = some true →
      W'.canon.val[i]? = some (some j) → W.canon.val[i]? = some (some j))
    (hcanF : ∀ (i : Nat) (j : Usize), W.canon.val[i]? = some (some j) →
      W'.canon.val[i]? = some (some j))
    (hrec : RecKeep W W') (he : HeapExtends heap heap') (hp : ps <+: ps') :
    FamInv nodes w W' heap' ps' := by
  intro i τ hi hf'
  have hf := hnf i hf'
  have hil : i < ps.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hf).1
  have hi0 : ps[i]? = some τ := by
    have e := List.prefix_iff_getElem?.mp hp i hil
    rw [List.getElem?_eq_getElem hil]
    rw [e] at hi
    exact hi
  obtain ⟨a, ha, hcl⟩ := h i τ hi0 hf
  refine ⟨a, finRec_keep hfin hrec he hp ha, fun c hc => ?_⟩
  obtain ⟨h1, h2⟩ := hcl c (hcan' i c hf hc)
  exact ⟨fun e => ⟨famOk_keep hfin hrec he hp (h1 e).1, givenHeld_mono (h1 e).2.1 he,
      formFrames_mono (h1 e).2.2 he⟩,
    fun e => matOf_keep hfin hrec hcanF he hp (h2 e)⟩

/-- `FamInv` with every field it reads kept. -/
theorem famInv_same (h : FamInv nodes w W heap ps) (e1 : W'.finished = W.finished)
    (e2 : W'.canon = W.canon) (e3 : W'.table.records = W.table.records) :
    FamInv nodes w W' heap ps := by
  intro i τ hi hf
  rw [e1] at hf
  obtain ⟨a, ha, hcl⟩ := h i τ hi hf
  have hk : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true :=
    fun i h => by rw [e1]; exact h
  have hr : RecKeep W W' := recKeep_same e3
  refine ⟨a, finRec_keep hk hr (heapExtends_refl _) (List.prefix_refl _) ha, fun c hc => ?_⟩
  rw [e2] at hc
  obtain ⟨h1, h2⟩ := hcl c hc
  exact ⟨fun e => ⟨famOk_keep hk hr (heapExtends_refl _) (List.prefix_refl _) (h1 e).1, (h1 e).2⟩,
    fun e => matOf_keep hk hr (fun i j h => by rw [e2]; exact h) (heapExtends_refl _)
      (List.prefix_refl _) (h2 e)⟩

/-- `FamInv` for a world of the model with the finished places and records kept and the decided
places kept as decided (`Keeps`): a finished place was decided before (`finCanon`). -/
theorem famInv_keepsCanon {wid : Bool} {T : List Key} (h : FamInv nodes w W heap ps)
    (hr : WorldRep nodes heap W w wid ps T) (e1 : W'.finished = W.finished)
    (e3 : W'.table.records = W.table.records) (hk : KeepsR W W') :
    FamInv nodes w W' heap ps := by
  have hcan := hk.1.1.2.1
  refine famInv_keep h hr.finishedLen (fun i hi => by rw [← e1]; exact hi)
    (fun i hi => by rw [e1]; exact hi) (fun i j hf hj => ?_) hcan (recKeep_same e3)
    (heapExtends_refl _) (List.prefix_refl _)
  obtain ⟨j0, hj0⟩ := hr.finCanon i hf
  rw [hcan i j0 hj0] at hj
  cases hj
  exact hj0

/-- `FamInv` over a grown heap and more places, the world kept. -/
theorem famInv_mono (h : FamInv nodes w W heap ps) (hlen : W.finished.val.length = ps.length)
    (he : HeapExtends heap heap') (hp : ps <+: ps') : FamInv nodes w W heap' ps' :=
  famInv_keep h hlen (fun _ h => h) (fun _ h => h) (fun _ _ _ h => h) (fun _ _ h => h)
    (recKeep_same rfl) he hp

/-- **`FamInv` is kept by a grown world** (`Grown`: the vectors grow at their ends, no new
decision), for worlds of the model: a place finished after is decided after (`finCanon`), so
decided before, so a place of before (`canonLen`), finished before. -/
theorem famInv_grown {wid : Bool} {T T' : List Key} (h : FamInv nodes w W heap ps)
    (hr : WorldRep nodes heap W w wid ps T) (hr' : WorldRep nodes heap' W' w wid ps' T')
    (hG : Grown W W') (he : HeapExtends heap heap') (hp : ps <+: ps') :
    FamInv nodes w W' heap' ps' := by
  obtain ⟨t, c, s, f, wt, a, r, rfl, hcp, -, hfp, -, -, hrp, hback⟩ := hG
  have hfin : ∀ i : Nat, W.finished.val[i]? = some true → f.val[i]? = some true :=
    fun i hi => getElem?_of_prefix hfp hi
  refine famInv_keep h hr.finishedLen (fun i hi => ?_) hfin (fun i j _ hj => hback i j hj)
    (fun i j hj => getElem?_of_prefix hcp hj) (fun i r0 _ hr0 => getElem?_of_prefix hrp hr0) he hp
  obtain ⟨j, hj⟩ := hr'.finCanon i hi
  have hjw := hback i j hj
  have hil : i < W.finished.val.length := by
    rw [hr.finishedLen, ← hr.canonLen]; exact (List.getElem?_eq_some_iff.mp hjw).1
  obtain ⟨b, hb⟩ : ∃ b, W.finished.val[i]? = some b := ⟨_, List.getElem?_eq_getElem hil⟩
  have := getElem?_of_prefix hfp hb
  change f.val[i]? = some true at hi
  rw [hi] at this
  cases this
  exact hb

end Keep

/-! ## Finishing one place -/

section Finish

variable {W W' : eval.query.world.World} {heap : eval.heap.Heap} {ps : List Place}

/-- **`FamInv` after the record of one place not finished is set and the place finished**, the
canonical places kept: the place's own clause is given (`hcl`) in the world before. -/
theorem famInv_finish (h : FamInv nodes w W heap ps) {id : Nat} {π : Place}
    (hid : ps[id]? = some π) (hfid : W.finished.val[id]? = some false)
    (e1 : W'.finished.val = W.finished.val.set id true) (e2 : W'.canon = W.canon)
    {r : eval.query.table.Record} (e3 : W'.table.records.val = W.table.records.val.set id r)
    (hrl : id < W.table.records.val.length) {a : ARec} (hra : RecordRep nodes heap ps r a)
    (hcl : ∀ c : Usize, W.canon.val[id]? = some (some c) →
      (c.val = id → FamOk nodes w W heap ps π a ∧ GivenHeld heap π ∧ FormFrames nodes heap w π) ∧
        (c.val ≠ id → MatOf nodes w W heap ps π a)) :
    FamInv nodes w W' heap ps := by
  have hfin : ∀ i : Nat, W.finished.val[i]? = some true → W'.finished.val[i]? = some true := by
    intro i hi
    rw [e1]
    by_cases hii : i = id
    · subst hii; rw [hi] at hfid; cases hfid
    · rw [List.getElem?_set_ne (Ne.symm hii)]; exact hi
  have hrec : RecKeep W W' := by
    intro i r0 hi hr0
    rw [e3]
    by_cases hii : i = id
    · subst hii; rw [hi] at hfid; cases hfid
    · rw [List.getElem?_set_ne (Ne.symm hii)]; exact hr0
  have hfl : id < W.finished.val.length := (List.getElem?_eq_some_iff.mp hfid).1
  intro i τ hi hf
  by_cases hii : i = id
  · subst hii
    rw [hid] at hi
    cases hi
    refine ⟨a, ⟨i, r, hid, by rw [e1, List.getElem?_set_self hfl], by
      rw [e3, List.getElem?_set_self hrl], hra⟩, fun c hc => ?_⟩
    rw [e2] at hc
    obtain ⟨h1, h2⟩ := hcl c hc
    exact ⟨fun e => ⟨famOk_keep hfin hrec (heapExtends_refl _) (List.prefix_refl _) (h1 e).1,
      (h1 e).2⟩, fun e => matOf_keep hfin hrec (fun i j h => by rw [e2]; exact h) (heapExtends_refl _)
      (List.prefix_refl _) (h2 e)⟩
  · have hf0 : W.finished.val[i]? = some true := by
      rw [e1, List.getElem?_set_ne (Ne.symm hii)] at hf; exact hf
    obtain ⟨b, hb, hcl'⟩ := h i τ hi hf0
    refine ⟨b, finRec_keep hfin hrec (heapExtends_refl _) (List.prefix_refl _) hb, fun c hc => ?_⟩
    rw [e2] at hc
    obtain ⟨h1, h2⟩ := hcl' c hc
    exact ⟨fun e => ⟨famOk_keep hfin hrec (heapExtends_refl _) (List.prefix_refl _) (h1 e).1,
      (h1 e).2⟩, fun e => matOf_keep hfin hrec (fun i j h => by rw [e2]; exact h) (heapExtends_refl _)
      (List.prefix_refl _) (h2 e)⟩

end Finish

/-! ## What LCN reads (`FamsRec` at the canonical places) -/

/-- **The families of the record of a finished place that is its own canonical place** (rd-run-17,
for LCN's `FamsRec`/`fam_far`): with the places nodup, a finished place `τ` whose id is its own
canonical place has, in its record, only `τ` or families of the records of finished places it
reaches by one `FamStep`. -/
theorem famsRec_canon (h : FamInv nodes w W heap ps) (hnd : ps.Nodup) {τ : Place} {a : ARec}
    (ha : FinRec nodes W heap ps τ a)
    (hc : ∃ (i : Nat) (c : Usize), ps[i]? = some τ ∧ W.canon.val[i]? = some (some c) ∧ c.val = i) :
    ∀ σ ∈ a.families, σ = τ ∨ ∃ ρ b, FamStep w τ ρ ∧ FinRec nodes W heap ps ρ b ∧ σ ∈ b.families := by
  obtain ⟨i, c, hi, hci, hce⟩ := hc
  obtain ⟨j, r, hj, hfj, hrj, hra⟩ := ha
  have e : i = j :=
    (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hnd).mp (hi.trans hj.symm)
  subst e
  obtain ⟨a', ha', hcl⟩ := h i τ hi hfj
  have e : a = a' := finRec_fun hnd ⟨i, r, hi, hfj, hrj, hra⟩ ha'
  subst e
  exact ((hcl c hci).1 hce).1

/-- **The record of every finished decided place is `materialize`d from a finished place at a
canonical index** (for LCN's `MatCanon`): with the places nodup, a finished place `τ` whose id is
decided for another place (`canon[i] = Some(c)`, `c ≠ i`) has, for each of its records, `MatOf`,
whose last clause puts the place copied at a canonical index. -/
theorem famInv_matOf (h : FamInv nodes w W heap ps) (hnd : ps.Nodup) {i : Nat} {τ : Place}
    {c : Usize} (hi : ps[i]? = some τ) (hf : W.finished.val[i]? = some true)
    (hc : W.canon.val[i]? = some (some c)) (hne : c.val ≠ i) {a : ARec}
    (ha : FinRec nodes W heap ps τ a) : MatOf nodes w W heap ps τ a := by
  obtain ⟨a', ha', hcl⟩ := h i τ hi hf
  have e : a = a' := finRec_fun hnd ha ha'
  subst e
  exact (hcl c hc).2 hne

end Lemma.Link.QueryWorld
