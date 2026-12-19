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
  have hpre : ∀ {k k0 : Key}, k <+: k0 → k0.Named → k.Named := fun hp hn =>
    key_named_iff.mpr fun s hs => key_named_iff.mp hn s (hp.sublist.subset hs)
  rcases hk with rfl | ⟨k0, x, h0, hp⟩ | ⟨y, hy, n, fs, f, rfl, hf, hp⟩
  · exact key_named_iff.mpr fun s hs => absurd hs (by simp)
  · exact hpre hp (hc.2.1 k0 x h0).1
  · obtain ⟨k1, x, h1, hs⟩ := hy
    have hnm := named_sub (hc.2.1 k1 x h1).2.2 hs
    cases hnm with
    | amount _ hfs _ _ => exact hpre hp (hfs f hf).1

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
  exact named_sub (hc.2.1 k x h).2.2 hs

theorem reqVals_part {c : Ctx} {x y : ReqVal} (hx : x ∈ reqVals c) (hy : y ∈ rparts x) :
    y ∈ reqVals c := by
  obtain ⟨k, v, h, hs⟩ := hx
  exact ⟨k, v, h, rsub_part hs hy⟩

theorem requestSized_of {c : Ctx} (hc : c.RequestRepresentable) : RequestSized c := by
  obtain ⟨_, _, ⟨ps, hpl, hps⟩, ⟨vs, hvl, hvs⟩⟩ := hc
  exact ⟨⟨ps, hps, (length_le_max hpl)⟩, ⟨vs, hvs, length_le_max hvl⟩⟩

theorem exists_good_vals {c : Ctx} (hc : c.RequestRepresentable) (hs : RequestSized c)
    {T : List Key} (hTm : ∀ k, k ∈ T ↔ k ∈ reqPaths c) :
    ∃ V, GoodVals T V ∧ ∀ y, y ∈ V ↔ y ∈ reqVals c := by
  obtain ⟨vs, hvs, hl⟩ := hs.2
  obtain ⟨V, hnd, hmem, hlen, hsort⟩ := exists_sorted (fun x : ReqVal => sizeOf x) (reqVals c) vs hvs
  refine ⟨V, ⟨hnd, fun x hx => reqVals_named hc ((hmem x).mp hx), ?_, ?_, by omega⟩, hmem⟩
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
theorem encodeRequest_of_plan (hE : ∀ P A, P.Representable → Annotations.Representable P A →
    ∃ d : PlanData, PlanRep d P A ∧ d.program.exprs.nodes.val.length < nameLimit ∧
      d.program.exprs.slots.val.length ≤ max 16 (4 * d.program.exprs.nodes.val.length))
    (c : Ctx) (hc : c.Representable) : ∃ d : CtxData, CtxDataRep d c ∧ InitialHeap c d.heap := by
  have hs : RequestSized c := requestSized_of hc.2.2
  obtain ⟨hP, hA, hR⟩ := hc
  obtain ⟨ps, hpl', hps⟩ := hR.2.2.1
  obtain ⟨d0, hd0, hn0, hs0⟩ := hE c.prog c.ann hP hA
  have hpl : ps.length ≤ Usize.max := length_le_max hpl'
  obtain ⟨T, hT, hTm, hTl⟩ := exists_good_paths (reqPaths c) (reqPaths_nil c)
    (fun k hk => reqPaths_named hR hk) (fun k hk _ => reqPaths_parent hk) ps hps hpl
  obtain ⟨V, hV, hVm⟩ := exists_good_vals hR hs hTm
  obtain ⟨ks, hkl, hks⟩ := hR.1
  obtain ⟨Es, hEnd, hEm, hEl, -⟩ := exists_sorted (fun _ : Key => 0)
    {k | c.req k ≠ none} ks (fun k hk => hks k hk)
  have hk : ∀ k x, c.req k = some x → k ∈ T := fun k x h =>
    (hTm k).mpr (Or.inr (Or.inl ⟨k, x, h, List.prefix_refl _⟩))
  have hv : ∀ k x, c.req k = some x → x ∈ V := fun k x h =>
    (hVm x).mpr ⟨k, x, h, rsub_refl x⟩
  have hl1 : (valTable T V).length ≤ Usize.max := by simpa [valTable] using hV.small
  have hl2 : (Es.map (entryOf c T V)).length ≤ Usize.max := by
    simpa using length_le_max (lt_of_le_of_lt hEl hkl)
  have hlT : T.length < Usize.max := by
    rw [usize_max_64 hP.1]
    simp only [nameLimit] at hpl'
    omega
  have hl3 : (firstSlots (Es.map (entryOf c T V)) T.length).length ≤ Usize.max := by
    simp only [firstSlots, List.length_map, List.length_range]
    omega
  obtain ⟨hr, hw⟩ := requestRep_of hT hV hEnd (fun k => hEm k) hk hv hl1 hl2 hl3
    (pathHeap_cells T hlT)
  refine ⟨⟨d0.program, d0.annotations, ⟨mkVec (valTable T V) hl1, mkVec (Es.map (entryOf c T V)) hl2,
    mkVec (firstSlots (Es.map (entryOf c T V)) T.length) hl3⟩, pathHeap T hlT⟩, ⟨hd0.1, hd0.2.1, hd0.2.2.1, hd0.2.2.2.1, hd0.2.2.2.2, hr, hw, ?_, hn0, hs0⟩, ?_, ?_⟩
  · exact wfHeap_pathHeap hT hlT _
  · show (pathHeap T hlT).cells.val.length ≤ c.requestCost + c.requestPaths
    rw [pathHeap_cells]
    simp only [pathCells, List.length_map]
    have hset : c.reqPaths = ((T.toFinset : Finset Key) : Set Key) := by
      ext k
      simpa using (hTm k).symm
    have : c.requestPaths = T.length := by
      unfold Ctx.requestPaths
      rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hT.nodup]
    omega
  · intro c' hc'
    change c' ∈ (pathHeap T hlT).cells.val at hc'
    rw [pathHeap_cells] at hc'
    rcases pathCells_isPath (i := (List.mem_iff_getElem?.mp hc').choose)
      (List.mem_iff_getElem?.mp hc').choose_spec with h | ⟨p, s, h⟩ <;> rw [h] <;> trivial

end Lemma.Link.Encode
