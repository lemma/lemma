module
public import Proofs.Encode.RequestTable

/-! The data of the Rust that stand for a request: the heap of the paths, the table of values and
the entries (`EncodeRequest`). `RequestSized c` is what the request must have besides
`Ctx.RequestRepresentable` so that the Rust data exist (see `requestSized_needed` in the report). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.Encode

open Lemma.Ir

/-! ## The keys and the values of a request -/

theorem reqPaths_nil (c : Ctx) : ([] : Key) ∈ reqPaths c := Or.inl rfl

theorem reqPaths_named {c : Ctx} (hc : c.RequestRepresentable) {k : Key} (hk : k ∈ reqPaths c) :
    k.Named := by
  have hpre : ∀ {k k0 : Key}, k <+: k0 → k0.Named → k.Named := fun hp hn s hs =>
    hn s (hp.sublist.subset hs)
  rcases hk with rfl | ⟨k0, x, h0, hp⟩ | ⟨y, hy, n, fs, f, rfl, hf, hp⟩
  · exact fun s hs => absurd hs (by simp)
  · exact hpre hp (hc.2 k0 x h0).1
  · obtain ⟨k1, x, h1, hs⟩ := hy
    have hnm := named_sub (hc.2 k1 x h1).2 hs
    cases hnm with
    | amount _ hfs => exact hpre hp (hfs f hf).1

theorem reqPaths_parent {c : Ctx} {k : Key} (hk : k ∈ reqPaths c) :
    k.dropLast ∈ reqPaths c := by
  have hp := List.dropLast_prefix k
  rcases hk with rfl | ⟨k0, x, h0, hp'⟩ | ⟨y, hy, n, fs, f, rfl, hf, hp'⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨k0, x, h0, hp.trans hp'⟩)
  · exact Or.inr (Or.inr ⟨_, hy, n, fs, f, rfl, hf, hp.trans hp'⟩)

theorem reqVals_named {c : Ctx} (hc : c.RequestRepresentable) {y : ReqVal} (hy : y ∈ reqVals c) :
    y.Named := by
  obtain ⟨k, x, h, hs⟩ := hy
  exact named_sub (hc.2 k x h).2 hs

theorem reqVals_part {c : Ctx} {x y : ReqVal} (hx : x ∈ reqVals c) (hy : y ∈ rparts x) :
    y ∈ reqVals c := by
  obtain ⟨k, v, h, hs⟩ := hx
  exact ⟨k, v, h, rsub_part hs hy⟩

/-- A value of a request has finitely many subvalues. -/
theorem sub_finite (x : ReqVal) : {y | ReqVal.Sub y x}.Finite := by
  induction h : sizeOf x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst h
    refine ((Set.finite_singleton x).union ((List.finite_toSet (rparts x)).biUnion
      fun z hz => ih (sizeOf z) (sizeOf_lt_of_part hz) z rfl)).subset ?_
    intro y hy
    rcases Relation.ReflTransGen.cases_tail hy with rfl | ⟨z, hyz, hz⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_biUnion (show z ∈ {a | a ∈ rparts x} from hz) hyz)

/-- The values that a finite request names are finite. -/
theorem reqVals_finite {c : Ctx} (hc : c.RequestRepresentable) : c.reqVals.Finite := by
  obtain ⟨ks, hks⟩ := hc.1
  refine ((List.finite_toSet ks).biUnion (t := fun k => {y | ∃ x, c.req k = some x ∧ y.Sub x})
    fun k _ => ?_).subset ?_
  · cases h : c.req k with
    | none => exact Set.finite_empty.subset fun y ⟨x, hx, _⟩ => by cases hx
    | some x =>
      refine (sub_finite x).subset ?_
      rintro y ⟨x', hx, hy⟩
      cases hx
      exact hy
  · rintro y ⟨k, x, hx, hy⟩
    exact Set.mem_biUnion (show k ∈ {a | a ∈ ks} from hks k (by rw [hx]; simp)) ⟨x, hx, hy⟩

theorem prefixes_finite (k : Key) : {p : Key | p <+: k}.Finite :=
  (List.finite_toSet k.inits).subset fun p hp => by simpa using hp

/-- The keys that a finite request names are finite. -/
theorem reqPaths_finite {c : Ctx} (hc : c.RequestRepresentable) : c.reqPaths.Finite := by
  obtain ⟨ks, hks⟩ := hc.1
  have h1 : {k : Key | ∃ k0 x, c.req k0 = some x ∧ k <+: k0}.Finite := by
    refine ((List.finite_toSet ks).biUnion fun k _ => prefixes_finite k).subset ?_
    rintro k ⟨k0, x, hx, hp⟩
    exact Set.mem_biUnion (show k0 ∈ {a | a ∈ ks} from hks k0 (by rw [hx]; simp)) hp
  have h2 : {k : Key | ∃ y ∈ c.reqVals, ∃ n fs f, y = .amount n fs ∧ f ∈ fs ∧ k <+: f.1}.Finite := by
    refine ((reqVals_finite hc).biUnion (t := fun y => {k : Key | ∃ n fs f, y = .amount n fs ∧
      f ∈ fs ∧ k <+: f.1}) fun y _ => ?_).subset ?_
    · cases y with
      | amount n fs =>
        refine ((List.finite_toSet fs).biUnion fun f _ => prefixes_finite f.1).subset ?_
        rintro k ⟨n', fs', f, he, hf, hp⟩
        cases he
        exact Set.mem_biUnion (show f ∈ {a | a ∈ fs} from hf) hp
      | _ => exact Set.finite_empty.subset fun k ⟨_, _, _, he, _⟩ => by cases he
    · rintro k ⟨y, hy, h⟩
      exact Set.mem_biUnion hy h
  refine ((Set.finite_singleton ([] : Key)).union (h1.union h2)).subset ?_
  rintro k (h | h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The largest index of a finite request bounds each of its positions and of its values' numbers. -/
theorem requestIndex_spec {c : Ctx} (hc : c.RequestRepresentable) :
    (∀ k ∈ c.reqPaths, ∀ j, Segment.position j ∈ k → j ≤ c.requestIndex) ∧
      ∀ y ∈ c.reqVals, y.index ≤ c.requestIndex := by
  refine Nat.sInf_mem (s := {n | (∀ k ∈ c.reqPaths, ∀ j, Segment.position j ∈ k → j ≤ n) ∧
    ∀ y ∈ c.reqVals, y.index ≤ n}) ?_
  have h1 : {j | ∃ k ∈ c.reqPaths, Segment.position j ∈ k}.Finite := by
    refine ((reqPaths_finite hc).biUnion (t := fun k => {j | Segment.position j ∈ k})
      fun k _ => ?_).subset ?_
    · exact (List.finite_toSet k).preimage (f := Segment.position) fun a _ b _ h => by cases h; rfl
    · rintro j ⟨k, hk, hj⟩
      exact Set.mem_biUnion hk hj
  obtain ⟨a, ha⟩ := h1.bddAbove
  obtain ⟨b, hb⟩ := ((reqVals_finite hc).image ReqVal.index).bddAbove
  exact ⟨max a b, fun k hk j hj => (ha ⟨k, hk, hj⟩).trans (le_max_left _ _),
    fun y hy => (hb ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩

/-- A finite request whose work the machine has the indices for is sized. -/
theorem requestSized_of {c : Ctx} (hc : c.RequestRepresentable)
    (hw : 64 * c.requestWork < 2 ^ Usize.numBits) : RequestSized c := by
  have hm : Usize.max + 1 = 2 ^ Usize.numBits := by
    have := Nat.two_pow_pos Usize.numBits
    simp only [Usize.max]
    omega
  unfold Ctx.requestWork Ctx.requestPaths at hw
  have hp := reqPaths_finite hc
  have hv := reqVals_finite hc
  obtain ⟨hi1, hi2⟩ := requestIndex_spec hc
  have hp0 : 0 < c.reqPaths.ncard := (Set.ncard_pos hp).mpr ⟨[], Or.inl rfl⟩
  refine ⟨⟨hp.toFinset.toList, fun k hk => by simpa using hk, ?_⟩,
    ⟨hv.toFinset.toList, fun k hk => by simpa using hk, ?_⟩,
    fun k hk j hj => (hi1 k hk j hj).trans (by omega), fun y hy => (hi2 y hy).trans (by omega)⟩
  · rw [Finset.length_toList, ← Set.ncard_eq_toFinset_card _ hp]
    omega
  · rw [Finset.length_toList, ← Set.ncard_eq_toFinset_card _ hv]
    omega

theorem exists_good_vals {c : Ctx} (hc : c.RequestRepresentable) (hs : RequestSized c)
    {T : List Key} (hTm : ∀ k, k ∈ T ↔ k ∈ reqPaths c) :
    ∃ V, GoodVals T V ∧ ∀ y, y ∈ V ↔ y ∈ reqVals c := by
  obtain ⟨vs, hvs, hl⟩ := hs.vals
  obtain ⟨V, hnd, hmem, hlen, hsort⟩ := exists_sorted (fun x : ReqVal => sizeOf x) (reqVals c) vs hvs
  refine ⟨V, ⟨hnd, fun x hx => reqVals_named hc ((hmem x).mp hx),
    fun x hx => hs.index x ((hmem x).mp hx), ?_, ?_, by omega⟩, hmem⟩
  · intro x hx y hy
    have hy' : y ∈ V := (hmem y).mpr (reqVals_part ((hmem x).mp hx) hy)
    exact ⟨hy', hsort.lt_of_key_lt (posOf_spec hy') (posOf_spec hx) (sizeOf_lt_of_part hy)⟩
  · intro x hx n fs hxe f hf
    subst hxe
    exact (hTm _).mpr (Or.inr (Or.inr ⟨_, (hmem _).mp hx, n, fs, f, rfl, hf, List.prefix_refl _⟩))

/-! ## The entries -/

/-- The entry of a key: the position of the key and of its value. -/
noncomputable def entryOf (c : Ctx) (T : List Key) (V : List ReqVal) (k : Key) : Usize × Usize :=
  match c.req k with
  | some x => (usz (posOf T k), usz (posOf V x))
  | none => (usz 0, usz 0)

theorem entryOf_some {c : Ctx} {T : List Key} {V : List ReqVal} {k : Key} {x : ReqVal}
    (h : c.req k = some x) : entryOf c T V k = (usz (posOf T k), usz (posOf V x)) := by
  simp [entryOf, h]

/-- The index of the first entries of the keys below `n` (`Request.first`): the slot of a key holds
the index of its first entry plus one, and 0 when no entry has it. -/
noncomputable def firstSlots (es : List (Usize × Usize)) (n : Nat) : List Usize :=
  (List.range n).map fun k => usz (match es.findIdx? (fun e => e.1.val == k) with
    | some i => i + 1
    | none => 0)

/-- The index of the first entries gives the first entry of every key, when every key of an entry
is below `n`. -/
theorem firstEntry_firstSlots (vals : alloc.vec.Vec eval.request.ReqVal)
    (es : alloc.vec.Vec (Usize × Usize)) {n : Nat} (hn : (firstSlots es.val n).length ≤ Usize.max)
    (hlt : ∀ e ∈ es.val, e.1.val < n) (k : Nat) :
    firstEntry ⟨vals, es, mkVec (firstSlots es.val n) hn⟩ k =
      es.val.findIdx? (fun e => e.1.val == k) := by
  have hes : es.val.length ≤ Usize.max := es.property
  unfold firstEntry
  simp only [mkVec_val, firstSlots, List.getElem?_map]
  by_cases hk : k < n
  · rw [List.getElem?_range hk, Option.map_some]
    cases h : es.val.findIdx? (fun e => e.1.val == k) with
    | none => simp [usz_val (Nat.zero_le _)]
    | some i =>
      have hi : i < es.val.length := by
        obtain ⟨hlt', -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
        exact hlt'
      simp [usz_val (show i + 1 ≤ Usize.max by omega)]
  · rw [List.getElem?_eq_none (by simpa using hk), Option.map_none]
    symm
    refine List.findIdx?_eq_none_iff.mpr fun e he => ?_
    have := hlt e he
    simp only [beq_eq_false_iff_ne, ne_eq]
    omega

/-- The request of the Rust that stands for a request, when its table and entries are short enough. -/
theorem requestRep_of {c : Ctx} {T : List Key} {V : List ReqVal} {Es : List Key}
    (hT : GoodPaths T) (hV : GoodVals T V) (hEs : Es.Nodup) (hEm : ∀ k, k ∈ Es ↔ c.req k ≠ none)
    (hk : ∀ k x, c.req k = some x → k ∈ T) (hv : ∀ k x, c.req k = some x → x ∈ V)
    (hl1 : (valTable T V).length ≤ Usize.max) (hl2 : (Es.map (entryOf c T V)).length ≤ Usize.max)
    (hl3 : (firstSlots (Es.map (entryOf c T V)) T.length).length ≤ Usize.max)
    {heap : eval.heap.Heap} (hcells : heap.cells.val = pathCells T) :
    RequestRep heap
      ⟨mkVec (valTable T V) hl1, mkVec (Es.map (entryOf c T V)) hl2,
        mkVec (firstSlots (Es.map (entryOf c T V)) T.length) hl3⟩ c.req ∧
    WfRequest heap
      ⟨mkVec (valTable T V) hl1, mkVec (Es.map (entryOf c T V)) hl2,
        mkVec (firstSlots (Es.map (entryOf c T V)) T.length) hl3⟩ := by
  have hsome : ∀ k ∈ Es, ∃ x, c.req k = some x := by
    intro k hk'
    have := (hEm k).mp hk'
    exact Option.ne_none_iff_exists'.mp this
  have hTl : T.length ≤ Usize.max := hT.small
  have hpos : ∀ k x, c.req k = some x → (entryOf c T V k).1.val = posOf T k ∧
      (entryOf c T V k).2.val = posOf V x := by
    intro k x h
    rw [entryOf_some h]
    exact ⟨usz_val (by have := posOf_lt (hk k x h); omega), hV.usz_pos (hv k x h)⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [mkVec_val]
    intro e he
    obtain ⟨k, hkE, rfl⟩ := List.mem_map.mp he
    obtain ⟨x, hx⟩ := hsome k hkE
    refine ⟨k, x, ?_, ?_⟩
    · rw [(hpos k x hx).1]
      exact pathRep_of_mem hT hcells (hk k x hx)
    · rw [(hpos k x hx).2]
      exact reqValRep_of_mem hT hV hcells _ x rfl (hv k x hx)
  · intro k x
    simp only [mkVec_val]
    constructor
    · intro h
      have hkE : k ∈ Es := (hEm k).mpr (by rw [h]; simp)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hkE
      refine ⟨i, entryOf c T V k, by rw [List.getElem?_map, hi]; rfl, ?_, ?_, ?_⟩
      · rw [(hpos k x h).1]
        exact pathRep_of_mem hT hcells (hk k x h)
      · intro j e' hj he' hpr
        rw [List.getElem?_map] at he'
        obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp he'
        have hk'm : k' ∈ Es := List.mem_iff_getElem?.mpr ⟨j, hk'⟩
        obtain ⟨x', hx'⟩ := hsome k' hk'm
        rw [(hpos k' x' hx').1] at hpr
        have := (pathRep_iff hT hcells).mp hpr
        rw [posOf_spec (hk k' x' hx')] at this
        have hkk : k' = k := Option.some.inj this
        subst hkk
        have := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi).1 hEs).mp
          (hi.trans hk'.symm)
        omega
      · rw [(hpos k x h).2]
        exact reqValRep_of_mem hT hV hcells _ x rfl (hv k x h)
    · rintro ⟨i, e, he, hpr, _, hr⟩
      rw [List.getElem?_map] at he
      obtain ⟨k0, hk0, rfl⟩ := Option.map_eq_some_iff.mp he
      have hk0m : k0 ∈ Es := List.mem_iff_getElem?.mpr ⟨i, hk0⟩
      obtain ⟨x0, hx0⟩ := hsome k0 hk0m
      rw [(hpos k0 x0 hx0).1] at hpr
      have h1 := (pathRep_iff hT hcells).mp hpr
      rw [posOf_spec (hk k0 x0 hx0)] at h1
      have hkk : k0 = k := Option.some.inj h1
      subst hkk
      rw [(hpos k0 x0 hx0).2] at hr
      have h2 := reqVal_of_rep hT hV hcells _ x _ rfl hr
      rw [posOf_spec (hv k0 x0 hx0)] at h2
      rw [hx0, Option.some.inj h2]
  · have hlt : ∀ e ∈ (mkVec (Es.map (entryOf c T V)) hl2).val, e.1.val < T.length := by
      simp only [mkVec_val]
      intro e he
      obtain ⟨k, hkE, rfl⟩ := List.mem_map.mp he
      obtain ⟨x, hx⟩ := hsome k hkE
      rw [(hpos k x hx).1]
      exact posOf_lt (hk k x hx)
    intro k
    have h := firstEntry_firstSlots (mkVec (valTable T V) hl1)
      (mkVec (Es.map (entryOf c T V)) hl2) (n := T.length) (by simpa using hl3) hlt k
    simpa using h
  · simp only [mkVec_val]
    exact valTable_wf hV
  · simp only [mkVec_val]
    intro e he
    obtain ⟨k, hkE, rfl⟩ := List.mem_map.mp he
    obtain ⟨x, hx⟩ := hsome k hkE
    rw [(hpos k x hx).1, (hpos k x hx).2]
    refine ⟨?_, ?_⟩
    · simpa [hcells, pathCells] using posOf_lt (hk k x hx)
    · simpa [valTable] using posOf_lt (hv k x hx)

/-- The Rust data that stand for a context exist (`EncodeRequest`), from data of the plan whose index
of expressions has at most 16 slots or four times its nodes. -/
theorem encodeRequest_of_plan (hE : ∀ P A, P.Fits → Annotations.Fits P A →
    ∃ d : PlanData, PlanRep d P A ∧ PlanSized d.program d.annotations P A ∧
      d.program.exprs.nodes.val.length < nameLimit ∧
      d.program.exprs.slots.val.length ≤ max 16 (4 * d.program.exprs.nodes.val.length))
    (c : Ctx) (hc : c.Fits) (hwork : 64 * c.requestWork < 2 ^ Usize.numBits) :
    ∃ d : CtxData, CtxDataRep d c ∧ InitialHeap c d.heap ∧
      PlanSized d.program d.annotations c.prog c.ann ∧ d.heap.cells.val.length = c.requestPaths := by
  have hs : RequestSized c := requestSized_of hc.2.2 hwork
  obtain ⟨hP, hA, hR⟩ := hc
  obtain ⟨ps, hps, hpl'⟩ := hs.paths
  obtain ⟨d0, hd0, hz0, hn0, hs0⟩ := hE c.prog c.ann hP hA
  have hpl : ps.length ≤ Usize.max := hpl'.le
  obtain ⟨T, hT, hTm, hTl⟩ := exists_good_paths (reqPaths c) (reqPaths_nil c)
    (fun k hk => keyFits_of (reqPaths_named hR hk) (hs.positions k hk)) (fun k hk _ => reqPaths_parent hk) ps hps hpl
  obtain ⟨V, hV, hVm⟩ := exists_good_vals hR hs hTm
  obtain ⟨Es, hEnd, hEm, hEl, -⟩ := exists_sorted (fun _ : Key => 0)
    {k | c.req k ≠ none} ps (fun k hk => by
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hk
      exact hps k (Or.inr (Or.inl ⟨k, x, hx, List.prefix_refl _⟩)))
  have hk : ∀ k x, c.req k = some x → k ∈ T := fun k x h =>
    (hTm k).mpr (Or.inr (Or.inl ⟨k, x, h, List.prefix_refl _⟩))
  have hv : ∀ k x, c.req k = some x → x ∈ V := fun k x h =>
    (hVm x).mpr ⟨k, x, h, rsub_refl x⟩
  have hl1 : (valTable T V).length ≤ Usize.max := by simpa [valTable] using hV.small
  have hl2 : (Es.map (entryOf c T V)).length ≤ Usize.max := by
    simpa using hEl.trans hpl
  have hlT : T.length < Usize.max := lt_of_le_of_lt hTl hpl'
  have hl3 : (firstSlots (Es.map (entryOf c T V)) T.length).length ≤ Usize.max := by
    simp only [firstSlots, List.length_map, List.length_range]
    omega
  obtain ⟨hr, hw⟩ := requestRep_of hT hV hEnd (fun k => hEm k) hk hv hl1 hl2 hl3
    (pathHeap_cells T hlT)
  have count : (pathHeap T hlT).cells.val.length = c.requestPaths := by
    have hset : c.reqPaths = ((T.toFinset : Finset Key) : Set Key) := by
      ext k
      simpa using (hTm k).symm
    rw [pathHeap_cells, Ctx.requestPaths, hset, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hT.nodup]
    simp [pathCells]
  refine ⟨⟨d0.program, d0.annotations, ⟨mkVec (valTable T V) hl1, mkVec (Es.map (entryOf c T V)) hl2,
    mkVec (firstSlots (Es.map (entryOf c T V)) T.length) hl3⟩, pathHeap T hlT⟩, ⟨hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2.1, hd0.2.2.2.2, hr, hw, ?_, hn0, hs0⟩, ⟨?_, ?_⟩, hz0, count⟩
  · exact wfHeap_pathHeap hT hlT _
  · exact count.le.trans (Nat.le_add_left _ _)
  · intro c' hc'
    change c' ∈ (pathHeap T hlT).cells.val at hc'
    rw [pathHeap_cells] at hc'
    rcases pathCells_isPath (i := (List.mem_iff_getElem?.mp hc').choose)
      (List.mem_iff_getElem?.mp hc').choose_spec with h | ⟨p, s, h⟩ <;> rw [h] <;> trivial

end Lemma.Link.Encode
