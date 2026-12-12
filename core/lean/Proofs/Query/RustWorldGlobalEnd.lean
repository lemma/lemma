module
public import Proofs.Query.RustWorldGlobalWay
public import Proofs.Plan.TypesBuiltin

/-! Part C9d of goal 5: the exactness of a finished global walk. The places of the own sets and of
the steps to wanted instances, with the edges of the walk, stand for exactly the global reads of
the member (`globals_sound`, `globals_complete`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomUnit Lemma.Ir.Hnf

variable {w : World} {A : Annotations} {L : Limits}

/-- **Edges with the keys `EdgesOk` asks have keys**: one key triple per edge. -/
theorem edges_rep_of {T : List Key} {heap : eval.heap.Heap} {es : List (Usize × Usize × Usize)}
    (hk : ∀ e ∈ es, EdgeKeyOk w T heap e) :
    ∃ Es : List (Key × Key × Key), List.Forall₂ (fun (e : Usize × Usize × Usize)
      (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2) es Es := by
  induction es with
  | nil => exact ⟨[], .nil⟩
  | cons e es ih =>
    obtain ⟨F, rel, F', h1, h2, h3, -⟩ := hk e (by simp)
    obtain ⟨Es, hEs⟩ := ih (fun e' he' => hk e' (by simp [he']))
    exact ⟨(F, rel, F') :: Es, .cons ⟨h1, h2, h3⟩ hEs⟩

/-- **The keys of edges with the keys `EdgesOk` asks have non-empty paths.** -/
theorem edges_rel_ne {heap : eval.heap.Heap} {es : List (Usize × Usize × Usize)}
    {Es : List (Key × Key × Key)}
    (hf : List.Forall₂ (fun (e : Usize × Usize × Usize) (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2) es Es)
    {T : List Key} (hk : ∀ e ∈ es, EdgeKeyOk w T heap e) : ∀ e ∈ Es, e.2.1 ≠ [] := by
  induction hf with
  | nil => intro e h; cases h
  | @cons e k es' E' hek _ ih =>
    intro x hm
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨F0, rel0, F0', -, h2, -, -, -, h6⟩ := hk e (by simp)
      rw [pathRep_fun hek.2.1 h2]
      exact h6.1
    · exact ih (fun e he => hk e (by simp [he])) x hm

/-- **The keys of edges with the keys `EdgesOk` asks under the roots met `T` go to first roots**
(`EdgesFirstMet`). -/
theorem edgesFirstMet_of_rep {T : List Key} {heap : eval.heap.Heap}
    {es : List (Usize × Usize × Usize)} {Es : List (Key × Key × Key)}
    (hf : List.Forall₂ (fun (e : Usize × Usize × Usize) (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2) es Es)
    (hk : ∀ e ∈ es, EdgeKeyOk w T heap e) : EdgesFirstMet w T Es := by
  induction hf with
  | nil => intro F rel F' h; cases h
  | @cons e k es' E' hek _ ih =>
    intro F rel F' hm
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨F0, rel0, F0', h1, h2, h3, -, -, -, h7, h8⟩ := hk e (by simp)
      obtain ⟨k1, k2, k3⟩ := hek
      have e1 := pathRep_fun h1 k1
      have e2 := pathRep_fun h2 k2
      have e3 := pathRep_fun h3 k3
      subst e1 e2 e3
      exact ⟨h7, h8.1⟩
    · exact ih (fun e he => hk e (by simp [he])) F rel F' hm

/-! ## The edges of a walk: distinct, each to a root a global walk meets (rw-run-6) -/

/-- **The edges `World::global_steps` pushed are distinct**: the table `made` holds them, in order
(`made.insert` adds an edge only when it is new, world.rs 1630). -/
theorem edges_nodup_of_table {t : eval.table.KeyTable} {es : List (Usize × Usize × Usize)}
    (h : Lemma.Machine.TableHolds t es) : es.Nodup := by
  have hn := h.1.1
  rw [← h.2]
  have he : (t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)) =
      (t.entries.val.map (·.key)).map fun k => (k.1.val, k.2.1.val, k.2.2.val) := by
    rw [List.map_map]; rfl
  rw [he] at hn
  exact hn.of_map _

/-- **Distinct edges of a well formed heap have distinct keys** (one cell per path,
`WfHeap`). -/
theorem keys_nodup_of_rep {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {es : List (Usize × Usize × Usize)} {Es : List (Key × Key × Key)}
    (hf : List.Forall₂ (fun (e : Usize × Usize × Usize) (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2) es Es)
    (hn : es.Nodup) : Es.Nodup := by
  have hpi := (wfHeap_iff.mp hw).2.1.path
  induction hf with
  | nil => exact List.nodup_nil
  | @cons e k es' Es' hek hrest ih =>
    obtain ⟨hne, hn'⟩ := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨fun hk => hne ?_, ih hn'⟩
    obtain ⟨e', he', h1, h2, h3⟩ := forall₂_mem_right_roots hrest hk
    have e1 := hpi _ _ _ hek.1 h1
    have e2 := hpi _ _ _ hek.2.1 h2
    have e3 := hpi _ _ _ hek.2.2 h3
    have : e = e' := Prod.ext (usize_ext e1) (Prod.ext (usize_ext e2) (usize_ext e3))
    exact this ▸ he'

/-- **The keys of edges with the keys `EdgesOk` asks go to roots a global walk meets.** -/
theorem keys_globalRoot_of_rep {T : List Key} {heap : eval.heap.Heap}
    {es : List (Usize × Usize × Usize)} {Es : List (Key × Key × Key)}
    (hf : List.Forall₂ (fun (e : Usize × Usize × Usize) (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2) es Es)
    (hk : ∀ e ∈ es, EdgeKeyOk w T heap e) :
    ∀ e ∈ Es, ∃ d l, GlobalRootAt w d l T (e.1 ++ e.2.1) := by
  intro x hx
  obtain ⟨e, he, h1, h2, -⟩ := forall₂_mem_right_roots hf hx
  obtain ⟨F, rel, F', k1, k2, -, -, -, -, -, -, hg⟩ := hk e he
  rw [← pathRep_fun k1 h1, ← pathRep_fun k2 h2]
  exact hg

/-! ## The memo of the global reads: its room and its write -/

/-- **The memo has room for one more entry**: its entries are at distinct members of the program,
below `definitions.length` and `nameLimit` (`Representable`), so at most
`(nameLimit - 1) * nameLimit` of them. -/
theorem globals_room {heap : eval.heap.Heap} {W : eval.query.world.World} {ps : List Place}
    {T : List Key} (h : GlobalsMemo heap W w ps T) (hr : w.ctx.prog.Representable)
    (h64 : Usize.max = 2 ^ 64 - 1) : W.globals.entries.val.length + 2 ≤ Usize.max := by
  set es := W.globals.entries.val
  let f : eval.table.KeyEntry → Nat × Nat := fun e => (e.key.1.val, e.key.2.1.val)
  have hmap : es.map (fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)) =
      (es.map f).map (fun p => (p.1, p.2, 0)) := by
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp [f, (h.2.2.1 e he).1]
  have hnd : (es.map f).Nodup := by
    have := h.1.1
    rw [hmap] at this
    exact this.of_map _
  have hsub : (es.map f).toFinset ⊆
      Finset.range w.ctx.prog.definitions.length ×ˢ Finset.range nameLimit := by
    intro p hp
    simp only [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    obtain ⟨-, D, m, hD, hm⟩ := h.2.2.1 e he
    have hmem : m ∈ D.members := List.mem_of_find?_eq_some hm
    have hlab : m.label = e.key.2.1.val := by simpa using List.find?_some hm
    have hl := label_lt_of_repr hr hD m hmem
    rw [hlab] at hl
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨(List.getElem?_eq_some_iff.mp hD).1, hl⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_product, Finset.card_range,
    Finset.card_range, List.length_map] at hcard
  have hdl : w.ctx.prog.definitions.length < nameLimit := hr.2.2.1.1
  have hm := Nat.mul_le_mul_right nameLimit (Nat.le_sub_one_of_lt hdl)
  rw [h64]
  unfold nameLimit at hm hcard
  omega

/-- **The write of the memo** (`global_reads_of`): at a member `(d, l)` the memo has no entry for,
an entry with the index of a new `Globals` pushed, which stands for exactly the global reads of the
member, keeps the memo. -/
theorem globalsMemo_write {heap : eval.heap.Heap} {W W' : eval.query.world.World}
    {ps : List Place} {T : List Key} (h : GlobalsMemo heap W w ps T) {d l : Nat} {D : Definition}
    {m : MemberDecl}
    (hD : w.ctx.prog.definitions[d]? = some D) (hm : D.member l = some m)
    (hmiss : keyGet W.globals d l 0 = none) {key : Usize × Usize × Usize} (hk1 : key.1.val = d)
    (hk2 : key.2.1.val = l) (hk3 : key.2.2.val = 0) {i : Usize}
    (hi : i.val = W.global_sets.val.length) {added : Bool}
    (hins : Inserted W.globals key i (added, W'.globals)) (hwf : WfKeyTable W'.globals)
    {G : eval.query.world.Globals} (hv : W'.global_sets.val = W.global_sets.val ++ [G])
    {P : List Nat} {E : List (Key × Key × Key)} (hG : GlobalsRep heap G P E)
    (hP : ∀ x ∈ P, x < ps.length) (hEw : EdgesWf w E) (hPw : PlacesWf w ps T P E)
    (hEF : EdgesFirstMet w T E) (hEr : ∀ e ∈ E, e.1 = [] ∨ e.1 ∈ T) (hEn : E.Nodup)
    (hEg : ∀ e ∈ E, ∃ d' l', GlobalRootAt w d' l' T (e.1 ++ e.2.1))
    (hiff : ∀ ρ, GlobalRead w d l ρ ↔ GlobalsHold ps P E ρ) :
    GlobalsMemo heap W' w ps T := by
  rcases hins with ⟨-, -, hent⟩ | ⟨-, ⟨e, he, hek⟩, -⟩
  · refine ⟨hwf, by rw [hv, hent]; simp [h.2.1], fun e he => ?_, fun a b c k hk => ?_⟩
    · rw [hent] at he
      rcases List.mem_append.mp he with he | he
      · exact h.2.2.1 e he
      · simp only [List.mem_singleton] at he
        subst he
        exact ⟨hk3, D, m, by rw [hk1]; exact hD, by rw [hk2]; exact hm⟩
    · unfold keyGet at hk
      rw [hent, List.find?_append] at hk
      by_cases hab : a = d ∧ b = l ∧ c = 0
      · obtain ⟨rfl, rfl, rfl⟩ := hab
        have hn : W.globals.entries.val.find? (fun e => e.key.1.val == a && e.key.2.1.val == b &&
            e.key.2.2.val == 0) = none := by
          unfold keyGet at hmiss
          simpa using hmiss
        rw [hn] at hk
        simp [hk1, hk2, hk3] at hk
        subst hk
        refine ⟨rfl, G, P, E, ?_, hG, hP, hEw, hPw, hEF, hEr, hEn, hEg, hiff⟩
        rw [hv, hi]
        simp
      · have hne : [({ key := key, value := i } : eval.table.KeyEntry)].find? (fun e =>
            e.key.1.val == a && e.key.2.1.val == b && e.key.2.2.val == c) = none := by
          simp only [List.find?_cons, List.find?_nil]
          split
          · rename_i hx
            simp only [Bool.and_eq_true, beq_iff_eq] at hx
            exact absurd ⟨hx.1.1.symm.trans hk1, hx.1.2.symm.trans hk2, hx.2.symm.trans hk3⟩ hab
          · rfl
        rw [hne, Option.or_none] at hk
        obtain ⟨hc, G0, P0, E0, h1, h2, h3, h5, h6, h7, h8, h9, h10, h4⟩ := h.2.2.2 a b c k hk
        refine ⟨hc, G0, P0, E0, ?_, h2, h3, h5, h6, h7, h8, h9, h10, h4⟩
        rw [hv]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]
        exact h1
  · exfalso
    have hx : (W.globals.entries.val.find? (fun e => e.key.1.val == d && e.key.2.1.val == l &&
        e.key.2.2.val == 0)).isSome := by
      rw [List.find?_isSome]
      exact ⟨e, he, by simp [hek, hk1, hk2, hk3]⟩
    unfold keyGet at hmiss
    rw [Option.map_eq_none_iff] at hmiss
    rw [hmiss] at hx
    exact absurd hx (by simp)

/-- **`Globals::copy`** stands for what it copies. -/
theorem globals_copy_spec {heap : eval.heap.Heap} {G : eval.query.world.Globals} {P : List Nat}
    {E : List (Key × Key × Key)} (h : GlobalsRep heap G P E) (hroom : P.length + 2 ≤ Usize.max) :
    eval.query.world.Globals.copy G ⦃ r => GlobalsRep heap r P E ⦄ := by
  unfold eval.query.world.Globals.copy
  obtain ⟨is, his, hr⟩ := spec_imp_exists (idSet_copy_spec h.1 hroom)
  rw [his, bind_ok, vec_clone (Tt_builtin_clone _), bind_ok, spec_ok]
  exact ⟨hr, h.2⟩

/-- **A hit of the memo** (`global_reads_of`, `Some(k)`): the copy of the `Globals` at `k` stands
for exactly the global reads of the member, over ids of the table. -/
theorem globals_hit {heap : eval.heap.Heap} {W : eval.query.world.World} {ps : List Place}
    {T : List Key} (h : GlobalsMemo heap W w ps T) {d l : Nat} {k : Usize} (hk : keyGet W.globals d l 0 = some k.val)
    (hroom : ps.length + 2 ≤ Usize.max) :
    (do
      let g ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        eval.query.world.Globals) W.global_sets k
      eval.query.world.Globals.copy g) ⦃ r => ∃ P E, GlobalsRep heap r P E ∧
        (∀ x ∈ P, x < ps.length) ∧ EdgesWf w E ∧ PlacesWf w ps T P E ∧ EdgesFirstMet w T E ∧
          (∀ e ∈ E, e.1 = [] ∨ e.1 ∈ T) ∧ E.Nodup ∧
          (∀ e ∈ E, ∃ d' l', GlobalRootAt w d' l' T (e.1 ++ e.2.1)) ∧
          ∀ ρ, GlobalRead w d l ρ ↔ GlobalsHold ps P E ρ ⦄ := by
  obtain ⟨-, G, P, E, h1, h2, h3, h5, h6, h7, h8, h9, h10, h4⟩ := h.2.2.2 d l 0 k.val hk
  rw [alloc.vec.Vec.index_slice_index, (vec_index_usize_eq_ok_iff _ _ _).mpr h1, bind_ok]
  have hl : P.length ≤ ps.length := length_le_of_rep h2.1 h3
  exact WP.spec_mono (globals_copy_spec h2 (by omega)) fun r hr =>
    ⟨P, E, hr, h3, h5, h6, h7, h8, h9, h10, h4⟩

/-- **A member without units has no global reads** (`global_reads_of`, `units.is_empty()`): a
global read reads a unit that a value of the shape of the member names, which is one of
`nameable_units` under `NUGate` (`named_units`). -/
theorem globalRead_of_empty {d l : Nat} {units : List (Usize × Usize × Usize)}
    (hu : units.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (he : units = []) {ρ : Place} : ¬ GlobalRead w d l ρ := by
  rintro ⟨D, m, rv, f, rs, hD, hm, hsh, hf, -, -⟩
  obtain ⟨hg, dd, -, hmem⟩ := named_units (w := w) ⟨D, m, rv, hD, hm, hsh, hf⟩
  simp only [he, List.map_nil, hg, ↓reduceIte] at hu
  rw [← hu] at hmem
  simp at hmem

section End

variable {nodes : List ir.program.Node} (E : Env w A L) {d l : Nat}
    {edges : List (alloc.vec.Vec (eval.heap.Seg × Usize))}
    (hok : ∀ d v, edges[d]? = some v → ∀ x ∈ v.val, EdgeOk w.ctx.prog w.ctx.ann d x)
    (hall : ∀ d f, Hnf.SiteEdge w.ctx.prog w.ctx.ann d f →
      ∃ v, edges[d]? = some v ∧ ∃ x ∈ v.val, x.2.val = f)
    {units : List (Usize × Usize × Usize)}
    (hu : units.map vals3 =
      if NUGate w.ctx.prog w.ctx.ann d l then nameableUnits w.ctx.prog w.ctx.ann d l else [])
    (hne : units ≠ [])
    {leads : List Bool}
    (hleads : ∀ x b, leads[x]? = some b → (b = true ↔ LeadsE edges (UnitDef units) x))
    (hlen : leads.length = w.ctx.prog.definitions.length)
    {T : List Key} (hGM : GoodMet w T) {heap : eval.heap.Heap} (hw : WfHeap nodes heap)
    {ps : List Place} {insts : List Usize} {index : eval.table.KeyTable}
    (hix : InstIndex insts index)
    {gedges : List (Usize × Usize × Usize)} (hek : ∀ e ∈ gedges, EdgeKeyOk w T heap e)
    (hins : ∀ x ∈ insts, ∃ J, InstanceRep nodes heap x.val J ∧ WalkInst w J ∧
      RootsFirst w T J.path)
    {own : alloc.vec.Vec eval.query.table.IdSet}
    {Ls : List (List (Usize × Usize × eval.query.table.IdSet))}
    (hLs : Ls.length = own.val.length) (hol : own.val.length = insts.length)
    (hwk : ∀ (j : Usize) mine news, own.val[j.val]? = some mine → Ls[j.val]? = some news →
      Walked nodes w leads units T heap ps insts gedges j mine news)
    (h0 : ∃ ci, insts[0]? = some ci ∧ InstanceRep nodes heap ci.val (.mk w.ctx.prog.root [] []))

include E hok hall hu hne hleads hlen hGM hw hix hek hins hLs hol hwk h0 in
/-- **Exactness of a finished walk**: the places of the own sets of the instances and of the steps
to the instances wanted (the marks `w0` of the own sets, closed along the steps), with the keys of
the edges of the walk, stand for exactly the global reads of the member; the keys of the edges are
`EdgesWf` (of the walk, no empty path). -/
theorem globals_exact (w0 : List Bool)
    (hw0 : ∀ (j : Nat) b, w0[j]? = some b →
      ∃ s ys, own.val[j]? = some s ∧ IdSetRep s ys ∧ b = !ys.isEmpty)
    (hw0l : w0.length = own.val.length) {P : List Nat}
    (hP : ∀ x, x ∈ P ↔ (∃ (i : Nat) (s : eval.query.table.IdSet) (ys : List Nat),
      own.val[i]? = some s ∧ IdSetRep s ys ∧ x ∈ ys) ∨
      ∃ st ∈ Ls.flatten, Wanted w0 Ls.flatten st.2.1.val ∧ ∃ ys, IdSetRep st.2.2 ys ∧ x ∈ ys) :
    ∃ Es : List (Key × Key × Key), List.Forall₂ (fun (e : Usize × Usize × Usize)
      (k : Key × Key × Key) =>
      PathRep heap e.1.val k.1 ∧ PathRep heap e.2.1.val k.2.1 ∧ PathRep heap e.2.2.val k.2.2)
      gedges Es ∧ EdgesWf w Es ∧ ∀ ρ, GlobalRead w d l ρ ↔ GlobalsHold ps P Es ρ := by
  obtain ⟨Es, hEs⟩ := edges_rep_of hek
  refine ⟨Es, hEs, ⟨edgesOk_of_rep hEs hek, edges_rel_ne hEs hek⟩, fun ρ => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · exact globals_complete E hok hall hu hleads hlen hGM hw (instIndex_nodup hix) hEs hins hLs hol
      hwk w0 hw0 hw0l h0 (fun j s ys hs hys x hx => (hP x).2 (Or.inl ⟨j, s, ys, hs, hys, hx⟩))
      (fun st hst hwt ys hys x hx => (hP x).2 (Or.inr ⟨st, hst, hwt, ys, hys, hx⟩)) h
  · exact globals_sound E hok hall hu hne hleads hGM hLs hwk hw0 (fun x hx => (hP x).1 hx)
      (edgesOk_of_rep hEs hek) h

end End

end Lemma.Link.QueryWorld
