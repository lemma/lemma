module
public import Proofs.Machine.BytesKeyed
public import Proofs.Table.AppsTable
public import Proofs.Encode.New
public import Proofs.Bytes.InsLoop

/-! Package M (the machine): the vectors of the loops of `Prepared::new` (the kind K2 of the
classification in the notes, `engine/src/core/eval/context.rs`). `Prepared::new` runs only on a planned
program, so the bounds take the caps of the planner (`¬ TooLarge`, a field of `Planned`) beside
`Representable`: at most `largest` definitions and at most `largest` members in each. Under
`Representable` alone the applications are not bounded in bytes (the notes, run 8: `2 ^ 32 - 1`
definitions of `2 ^ 28` names give about `2 ^ 60` applications of 24 bytes).

The vectors and their bounds:
- `intern_sizes` (context.rs:74-91): the pairs of one definition, at most the rows of all tables
  (`Program.Counted`, below `2 ^ 32`); the nodes, at most the nodes before and those pairs;
- `member_table` (99, 102): entries at most the members of all definitions, `largest ^ 2`;
- `member_ann_table` (165): entries at most the annotated members, below `2 ^ 32` (`WfAnnotations`);
- `unit_rank_table` (177): entries at most the spots (`AnnAtSpots`), the rows of all tables;
- `application_table` and `walk` (205, 221, 240-252): applications and their entries at most
  `2 ^ 28` per definition (`SearchOk`), so at most `largest * 2 ^ 28`, and `seen`, one per node.
The slots of `member_table`, `member_ann_table` and `unit_rank_table` are at most
`max 16 (4 * entries)` (`Lemma.Bytes.member_table_slots_spec` and the others of
`Proofs.Bytes.InsLoop`), so they fit with the entries (`Lemma.Bytes.slots_fits`); so do those of
the table of the applications (`TabInv`) and of the table of expressions in every state of
`intern_sizes` (`NewInv`, from `CtxDataRep` and kept by `Exprs::intern`). The buffer of the stack of the walk keeps its high water,
at most `stackCap` (`WInv`, `BInv`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.TableSpec

namespace Lemma.Machine

open Lemma.Link Lemma.Ir

/-- The size in bytes of an `Application` (Rust `size_of::<Application>()`, pinned by the size test
of the heap). -/
def applicationBytes : Nat := 24

/-- The size in bytes of a `Node`, an expression of the program (Rust `size_of::<Node>()`, pinned by
the size test of the heap). -/
def nodeBytes : Nat := 96

/-! ## The caps of the planner -/

/-- A planned program has at most `largest` definitions (`¬ TooLarge`). -/
theorem defs_le_largest {P : Program} {A : Annotations} (hs : ¬ TooLarge P A) :
    P.definitions.length ≤ largest := by
  by_contra h
  exact hs (Or.inl (by omega))

/-- Each definition of a planned program has at most `largest` members (`¬ TooLarge`). -/
theorem members_le_largest {P : Program} {A : Annotations} (hs : ¬ TooLarge P A) {D : Definition}
    (hD : D ∈ P.definitions) : D.members.length ≤ largest := by
  obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp hD
  by_contra h
  exact hs (Or.inr (Or.inr (Or.inr (Or.inr ⟨d, D, hd, Or.inl (by omega)⟩))))

/-- The members of all the definitions of a planned program are at most `largest ^ 2`. -/
theorem members_sum_le {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    {A : Annotations} (hs : ¬ TooLarge P A) :
    (rp.definitions.val.map fun D => D.members.val.length).sum ≤ largest * largest := by
  have he := Encode.sum_forall₂_length (f := fun D : ir.program.Definition => D.members.val.length)
    (g := fun D : Definition => D.members.length) (fun _ _ hab => hab.1.length_eq) h.1
  rw [he]
  have h1 := List.sum_le_length_nsmul (P.definitions.map fun D => D.members.length) largest
    (fun x hx => by
      obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
      exact members_le_largest hs hD)
  simp only [List.length_map, smul_eq_mul] at h1
  have h2 := defs_le_largest hs
  exact h1.trans (Nat.mul_le_mul_right _ h2)

/-! ## The vectors of `Prepared::new` -/

/-- **`member_table`** (context.rs:99, 102): every state of both loops has at most the members of
the definitions before it and of the one it is in (`member_table_spec`: `entries ≤` the members of
the first `i` definitions; the inner loop adds one per member), at most `largest ^ 2` for a planned
program, so the entries fit. -/
theorem memberTable_fits {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    {A : Annotations} (hs : ¬ TooLarge P A) (t : eval.table.KeyTable)
    (ht : t.entries.val.length ≤ (rp.definitions.val.map fun D => D.members.val.length).sum) :
    VecFits t.entries.val.length keyEntryBytes := by
  have := members_sum_le h hs
  unfold largest at this
  exact keyed_vec_fits (by omega) (by simp [keyEntryBytes, cellBytes])

/-- The members of well formed annotations are fewer than `2 ^ 32`: their roots are distinct nodes
(`WfAnnotations`). -/
theorem ann_members_lt {ra : ir.annotations.Annotations} (hw : WfAnnotations ra) :
    ra.members.val.length < 2 ^ 32 := by
  have hnd : (ra.members.val.map (·.root.val)).Nodup :=
    hw.2.2.2.1.sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  have hsub : (ra.members.val.map (·.root.val)).toFinset ⊆ Finset.range ra.nodes.val.length := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact Finset.mem_range.mpr (hw.2.1 m hm)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range, List.length_map] at hcard
  have := hw.2.2.2.2
  omega

/-- **`member_ann_table`** (context.rs:165): every state has at most one entry per annotated member
read (`ins_loop_spec` of `member_ann_table_spec`), fewer than `2 ^ 32`, so the entries fit. -/
theorem memberAnnTable_fits {ra : ir.annotations.Annotations} (hw : WfAnnotations ra)
    (t : eval.table.KeyTable) (ht : t.entries.val.length ≤ ra.members.val.length) :
    VecFits t.entries.val.length keyEntryBytes := by
  have := ann_members_lt hw
  exact keyed_vec_fits (by omega) (by simp [keyEntryBytes, cellBytes])

/-- **`unit_rank_table`** (context.rs:177): every state has distinct keys among the spots of the
program (`ins_loop_set_spec` of `unit_rank_table_spec`, `unitRanks_in_spots`), at most the rows of
all its tables, below `2 ^ 32` (`Program.Counted`), so the entries fit. -/
theorem unitRankTable_fits {P : Program} (hP : P.Representable) (t : eval.table.KeyTable)
    (hw : WfKeyTable t) (hin : ∀ e ∈ t.entries.val,
      (e.key.1.val, e.key.2.1.val, e.key.2.2.val) ∈ Encode.spotKeys P) :
    VecFits t.entries.val.length keyEntryBytes := by
  have hnd := hw.1
  have hsub : (t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)).toFinset ⊆
      (Encode.spotKeys P).toFinset := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (hin e he)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at hcard
  have h2 := List.toFinset_card_le (Encode.spotKeys P)
  rw [Encode.spotKeys_length] at h2
  have h3 := hP.2.2.1.2.2.2.2.1
  simp only [nameLimit] at h3
  exact keyed_vec_fits (by omega) (by simp [keyEntryBytes, cellBytes])

/-- **`intern_sizes`** (context.rs:74-91): the pairs of a definition (`new_loop00_spec`: at most the
rows of the tables of all definitions, `defsPairs`, below `2 ^ 32` by `Program.Counted`) fit, and
the nodes after the interning (`intern_sizes_spec`: at most the nodes before, below `2 ^ 32`
(`CtxDataRep`), and those pairs) fit. -/
theorem internSizes_fits {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Representable) (hn : rp.exprs.nodes.val.length < nameLimit) {n m : Nat}
    (hpairs : n ≤ (Encode.defsPairs rp.definitions.val).length)
    (hnodes : m ≤ rp.exprs.nodes.val.length + (Encode.defsPairs rp.definitions.val).length) :
    VecFits n pairBytes ∧ VecFits m nodeBytes := by
  have h3 := Encode.defsPairs_lt h hP.2.2.1.2.2.2.2.1
  simp only [nameLimit] at h3 hn
  exact ⟨keyed_vec_fits (by omega) (by simp [pairBytes, cellBytes]),
    keyed_vec_fits (by omega) (by simp [nodeBytes, cellBytes])⟩

/-- The buffer of the stack of the search, at most `stackCap` ids, fits. -/
theorem stackCap_fits {n : Nat} (h : n ≤ stackCap) : VecFits n idBytes := by
  unfold stackCap at h
  unfold VecFits isizeMax idBytes
  omega

/-- **`application_table`, between two walks** (context.rs:240-252, `BInv` of `members_loop_spec`
and the loops of the rows and tables): the applications are the entries of the table
(`TabInv`), at most those of the definitions before (`prefixCount`, at most `2 ^ 28` each by
`SearchOk`) and the nodes marked, with at most `max 16 (4 * entries)` slots; `seen` has one item
per node; the buffer of the stack is at most `stackCap`. For a planned program, with at most
`largest` definitions and fewer than `2 ^ 33` nodes, they fit. -/
theorem applicationSearch_fits {rp : ir.program.Program} (hok : SearchOk rp)
    (hdefs : rp.definitions.val.length ≤ largest) (hnodes : rp.exprs.nodes.val.length < 2 ^ 33)
    {d k : Nat} (hd : d < rp.definitions.val.length) {R : List (Option Usize × Usize)}
    {S : eval.context.ApplicationSearch} (hB : BInv rp d R k (prefixCount rp d) S) :
    VecFits S.applications.val.length applicationBytes ∧
      VecFits S.table.entries.val.length keyEntryBytes ∧ VecFits S.seen.val.length slotBytes ∧
      VecFits S.table.slots.val.length slotBytes ∧ VecFits S.stack.items.val.length idBytes := by
  obtain ⟨htab, hent, hseen, -, -, -, -, hits⟩ := hB
  have happ := htab.2.1
  have hpre := prefixCount_le hok.2.2.1 d
  have hst : stampW S.seen.val (d + 1) (fun _ => 1) ≤ S.seen.val.length := by
    have := stampW_le S.seen.val (d + 1) (fun _ => 1)
    simpa using this
  have hdB : d * 2 ^ 28 ≤ largest * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
  unfold largest at hdB
  refine ⟨keyed_vec_fits (by omega) (by simp [applicationBytes, cellBytes]),
    keyed_vec_fits (by omega) (by simp [keyEntryBytes, cellBytes]),
    keyed_vec_fits (by omega) (by simp [slotBytes, cellBytes]),
    Lemma.Bytes.vecFits_slots htab.2.2.1 (by omega), stackCap_fits hits⟩

/-- **`walk`** (context.rs:205, 221): in every state of the walk (`WInv`), the applications are the
entries of the table, at most those of the definitions before and the nodes marked, with at most
`max 16 (4 * entries)` slots, and the buffer of the stack is at most `stackCap`; they fit as
between the walks. -/
theorem applicationWalk_fits {rp : ir.program.Program} (hok : SearchOk rp)
    (hdefs : rp.definitions.val.length ≤ largest) (hnodes : rp.exprs.nodes.val.length < 2 ^ 33)
    {d k ρ : Nat} (hd : d < rp.definitions.val.length) {R : List (Option Usize × Usize)}
    {kt : eval.table.KeyTable} {apps : List eval.context.Application} {seen : List Usize}
    {st : eval.stacks.IdStack} (hseen : seen.length = rp.exprs.nodes.val.length)
    (hW : WInv rp d R k ρ (prefixCount rp d) kt apps seen st) :
    VecFits apps.length applicationBytes ∧ VecFits kt.entries.val.length keyEntryBytes ∧
      VecFits kt.slots.val.length slotBytes ∧ VecFits st.items.val.length idBytes := by
  obtain ⟨htab, hent, -, -, -, hits, -⟩ := hW
  have happ := htab.2.1
  have hpre := prefixCount_le hok.2.2.1 d
  have hst : stampW seen (d + 1) (fun _ => 1) ≤ seen.length := by
    have := stampW_le seen (d + 1) (fun _ => 1)
    simpa using this
  have hdB : d * 2 ^ 28 ≤ largest * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
  unfold largest at hdB
  exact ⟨keyed_vec_fits (by omega) (by simp [applicationBytes, cellBytes]),
    keyed_vec_fits (by omega) (by simp [keyEntryBytes, cellBytes]),
    Lemma.Bytes.vecFits_slots htab.2.2.1 (by omega), stackCap_fits hits⟩

/-- The nodes of the program after `intern_sizes` are fewer than `2 ^ 33`: those before are fewer
than `2 ^ 32` (`CtxDataRep`) and it adds at most the rows of all tables (`intern_sizes_spec`,
below `2 ^ 32` by `Program.Counted`). The premise `hnodes` of the search above. -/
theorem nodes_after_sizes_lt {rp : ir.program.Program} {P : Program} (h : ProgramRep rp P)
    (hP : P.Representable) (hn : rp.exprs.nodes.val.length < nameLimit) {E : ir.program.Exprs}
    (hE : E.nodes.val.length ≤
      rp.exprs.nodes.val.length + (Encode.defsPairs rp.definitions.val).length) :
    E.nodes.val.length < 2 ^ 33 := by
  have h3 := Encode.defsPairs_lt h hP.2.2.1.2.2.2.2.1
  simp only [nameLimit] at h3 hn
  omega

/-- **`intern_sizes`, the index of the table of expressions** (context.rs:87, `Exprs::intern`): in
every state of the loops (`NewInv` of `new_loop1_spec` and `new_loop0_spec`) the index has at most
16 slots or four times the nodes, which are fewer than `2 ^ 33` (`nodes_after_sizes_lt`), so the
slots fit. -/
theorem internSlots_fits {E0 E : ir.program.Exprs} (hinv : Encode.NewInv E0 E)
    (hn : E.nodes.val.length < 2 ^ 33) : VecFits E.slots.val.length slotBytes :=
  Lemma.Bytes.vecFits_slots hinv.slots (by omega)

/-! ## Every state of `Prepared::new` -/

/-- **Every state of every loop of `Prepared::new`** for the data `rp`, `ra` of a context of the
program `P`, where `p1` is the program after `intern_sizes`. Each clause quantifies over the states
of a loop, given by what its invariant holds:
- `intern_sizes` (context.rs:74-91): the pairs of a definition (at most the rows of all tables,
  `new_loop00_spec`) and, for every table of expressions of the loops (`NewInv`, with at most the
  nodes before and those pairs: `new_loop0_spec`, `new_loop1_spec`), its nodes and the slots of its
  index (context.rs:87);
- `member_table` (99, 102), `member_ann_table` (165), `unit_rank_table` (177): every table with at
  most the entries the loop has read (`member_table_slots_spec` and the others of
  `Proofs.Bytes.InsLoop`) and at most `max 16 (4 * entries)` slots;
- `application_table` between two walks (240-252, `BInv`) and `walk` (205, 221, `WInv`): the
  applications, the table and its slots, `seen` and the buffer of the stack. -/
def PreparedStatesFit (rp p1 : ir.program.Program) (ra : ir.annotations.Annotations)
    (P : Program) : Prop :=
  (∀ n, n ≤ (Encode.defsPairs rp.definitions.val).length → VecFits n pairBytes) ∧
  (∀ E : ir.program.Exprs, Encode.NewInv rp.exprs E →
    E.nodes.val.length ≤ rp.exprs.nodes.val.length + (Encode.defsPairs rp.definitions.val).length →
    VecFits E.nodes.val.length nodeBytes ∧ VecFits E.slots.val.length slotBytes) ∧
  (∀ t : eval.table.KeyTable,
    t.entries.val.length ≤ (p1.definitions.val.map fun D => D.members.val.length).sum →
    t.slots.val.length ≤ max 16 (4 * t.entries.val.length) →
    VecFits t.entries.val.length keyEntryBytes ∧ VecFits t.slots.val.length slotBytes) ∧
  (∀ t : eval.table.KeyTable, t.entries.val.length ≤ ra.members.val.length →
    t.slots.val.length ≤ max 16 (4 * t.entries.val.length) →
    VecFits t.entries.val.length keyEntryBytes ∧ VecFits t.slots.val.length slotBytes) ∧
  (∀ t : eval.table.KeyTable, WfKeyTable t →
    (∀ e ∈ t.entries.val, (e.key.1.val, e.key.2.1.val, e.key.2.2.val) ∈ Encode.spotKeys P) →
    t.slots.val.length ≤ max 16 (4 * t.entries.val.length) →
    VecFits t.entries.val.length keyEntryBytes ∧ VecFits t.slots.val.length slotBytes) ∧
  (∀ (d k : Nat) (R : List (Option Usize × Usize)) (S : eval.context.ApplicationSearch),
    d < p1.definitions.val.length → BInv p1 d R k (prefixCount p1 d) S →
    VecFits S.applications.val.length applicationBytes ∧
      VecFits S.table.entries.val.length keyEntryBytes ∧ VecFits S.seen.val.length slotBytes ∧
      VecFits S.table.slots.val.length slotBytes ∧ VecFits S.stack.items.val.length idBytes) ∧
  (∀ (d k ρ : Nat) (R : List (Option Usize × Usize)) (kt : eval.table.KeyTable)
    (apps : List eval.context.Application) (seen : List Usize) (st : eval.stacks.IdStack),
    d < p1.definitions.val.length → seen.length = p1.exprs.nodes.val.length →
    WInv p1 d R k ρ (prefixCount p1 d) kt apps seen st →
    VecFits apps.length applicationBytes ∧ VecFits kt.entries.val.length keyEntryBytes ∧
      VecFits kt.slots.val.length slotBytes ∧ VecFits st.items.val.length idBytes)

/-- **`Prepared::new` fits in bytes**: for the data of every representable context whose program is
within the caps of the planner (`¬ TooLarge`, which `Planned` holds as `hsmall`), `intern_sizes`
and `Prepared::new` return (`intern_sizes_spec`, `prepared_new_spec`) and every state of every loop
of them fits (`PreparedStatesFit`). -/
def PreparedBytes : Prop :=
  ∀ (d : CtxData) (c : Ctx), CtxDataRep d c → c.Representable → ¬ TooLarge c.prog c.ann →
    ∃ (p1 : ir.program.Program) (p : eval.context.Prepared),
      eval.context.intern_sizes d.program = .ok p1 ∧
      eval.context.Prepared.new d.program d.annotations = .ok p ∧ p.program = p1 ∧
      PreparedStatesFit d.program p1 d.annotations c.prog

theorem preparedBytes : PreparedBytes := by
  intro d c hrep hc hs
  have hcap := Encode.newBound d c hrep hc
  obtain ⟨hpr, hwp, -, hwa, hspots, -, -, -, hnl, hsl⟩ := hrep
  have hv : ∀ n ∈ d.program.exprs.nodes.val, NodeValid n := fun n hn => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
    exact hwp.1.2.2 i n hi
  obtain ⟨p1, hp1, E, rfl, hinv, hvE, hpre, hlen, -⟩ :=
    spec_imp_exists (Encode.intern_sizes_spec d.program hv hwp.1 (Encode.defsPairs_names hpr)
      hwp.2 hsl hcap)
  have hwE : WfExprs E.nodes.val := Encode.wfExprs_new hwp.1 hinv hvE
  have hprE := Encode.programRep_mono hpr hpre
  have hP : c.prog.Representable := hc.1
  have hmax := Encode.usize_max_of_platform hP.1
  have hd2 := Encode.defsPairs_lt hpr hP.2.2.1.2.2.2.2.1
  have hnl' := hnl
  simp only [nameLimit] at hnl' hd2
  have hS : (Encode.spotKeys c.prog).length + 1 ≤ Usize.max := by
    have := hP.2.2.1.2.2.2.2.1
    rw [Encode.spotKeys_length]
    simp only [nameLimit] at this
    omega
  have hok := Encode.searchOk_of hprE hwE hP c.ann
  obtain ⟨p, hp, hpp, -, -⟩ := spec_imp_exists (TableSpec.prepared_new_spec d.program
    d.annotations hp1 hok (Encode.members_room hprE hP) (Encode.tables_room hprE hP)
    (Encode.rows_room hprE hP) (by simp only; omega) (Encode.ann_members_room hwa hP.1)
    (Encode.spotKeys c.prog) (Encode.unitRanks_in_spots hspots) hS)
  refine ⟨_, p, hp1, hp, hpp, ?_⟩
  have hdefs : d.program.definitions.val.length ≤ largest := by
    have := hpr.1.length_eq
    have := defs_le_largest hs
    omega
  have hnodes : E.nodes.val.length < 2 ^ 33 := nodes_after_sizes_lt hpr hP hnl hlen
  have hmem := members_sum_le hprE hs
  have hann := ann_members_lt hwa
  unfold largest at hmem
  refine ⟨fun n hn => (internSizes_fits hpr hP hnl hn (le_refl _)).1, fun E' hE' hl' => ?_,
    fun t ht hts => ?_, fun t ht hts => ?_, fun t hw hin hts => ?_,
    fun dd k R S hd hB => applicationSearch_fits hok hdefs hnodes hd hB,
    fun dd k ρ R kt apps seen st hd hseen hW => applicationWalk_fits hok hdefs hnodes hd hseen hW⟩
  · have hn' : E'.nodes.val.length < 2 ^ 33 := nodes_after_sizes_lt hpr hP hnl hl'
    exact ⟨(internSizes_fits hpr hP hnl (le_refl _) hl').2, internSlots_fits hE' hn'⟩
  · have h1 := memberTable_fits hprE hs t ht
    exact ⟨h1, Lemma.Bytes.slots_fits hts (by omega)⟩
  · have h1 := memberAnnTable_fits hwa t ht
    exact ⟨h1, Lemma.Bytes.slots_fits hts (by omega)⟩
  · have h1 := unitRankTable_fits hP t hw hin
    have hnd := hw.1
    have hsub : (t.entries.val.map fun e => (e.key.1.val, e.key.2.1.val, e.key.2.2.val)).toFinset ⊆
        (Encode.spotKeys c.prog).toFinset := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact List.mem_toFinset.mpr (hin e he)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hcard
    have h2 := List.toFinset_card_le (Encode.spotKeys c.prog)
    rw [Encode.spotKeys_length] at h2
    have h3 := hP.2.2.1.2.2.2.2.1
    simp only [nameLimit] at h3
    exact ⟨h1, Lemma.Bytes.slots_fits hts (by omega)⟩

end Lemma.Machine
