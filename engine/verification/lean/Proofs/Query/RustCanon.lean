module
public import Proofs.Query.RustCanonPath
public import Proofs.Steps.HeapReads
public import Proofs.Table.Insert
public import Proofs.Table.Get
public import Proofs.Steps.ListsHeapFun

/-! The renaming of `engine/src/core/eval/query/canon.rs`: the swap of
two roots (`Swap`, Lean `swapK`) applied to the cells of the heap (Lean `rV`, `rT`, `rI`, `rF`,
`rP`), memoised per pair of roots (`Renamer`).

A cell `j` is a cell `i` renamed by `fk` when it stands for the key, value, thunk, instance or frame
of `i` with every key renamed (`CellRenamed`). The memo of a `Renamer` holds, for the key `(a, b, i)`
with `a ≤ b`, a cell `i` renamed by the swap of the roots of the paths `a` and `b`, which are equal
or neither a prefix of the other (`Incomparable`, so that the swap of `a` and `b` is that of `b` and
`a`) (`RenamerRep`). These relations hold the Lean renaming of `Proofs/`, which `Specification/`
does not import, so they are here and not in `Specification/Link/QueryReps.lean`.

`kids` gives the cells that a cell holds (`cellKids`); every kid of a cell that stands for
something stands for something (`stands_kids`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryCanon

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren

/-! ## Relations -/

/-- Two roots of a swap: equal, or neither a prefix of the other. -/
def Incomparable (Ra Rb : Key) : Prop := Ra = Rb ∨ (¬ Ra <+: Rb ∧ ¬ Rb <+: Ra)

/-- The cell `j` is the cell `i` with every key renamed by `fk`: the key, value, thunk, instance
or frame that `i` stands for, renamed. -/
def CellRenamed (nodes : List ir.program.Node) (heap : eval.heap.Heap) (fk : Key → Key)
    (i j : Nat) : Prop :=
  (∃ k, PathRep heap i k ∧ PathRep heap j (fk k)) ∨
  (∃ v, ValueRep nodes heap i v ∧ ValueRep nodes heap j (rV fk v)) ∨
  (∃ t, ThunkRep nodes heap i t ∧ ThunkRep nodes heap j (rT fk t)) ∨
  (∃ I, InstanceRep nodes heap i I ∧ InstanceRep nodes heap j (rI fk I)) ∨
  (∃ Φ, FrameRep nodes heap i Φ ∧ FrameRep nodes heap j (rF fk Φ))

/-- The memo of a `Renamer`: for `(a, b, i)`, `a ≤ b` are cells of two roots that are equal or
incomparable, and the value is the cell `i` renamed by their swap. -/
def RenamerRep (nodes : List ir.program.Node) (heap : eval.heap.Heap)
    (r : eval.query.canon.Renamer) : Prop :=
  WfKeyTable r.memo ∧ ∀ a b i j, keyGet r.memo a b i = some j → a ≤ b ∧
    ∃ Ra Rb, PathRep heap a Ra ∧ PathRep heap b Rb ∧ Incomparable Ra Rb ∧
      CellRenamed nodes heap (swapK Ra Rb) i j

/-- The swap of two roots `Ra` and `Rb` that are equal or incomparable is that of `Rb` and
`Ra`. -/
theorem swapK_comm {Ra Rb : Key} (h : Incomparable Ra Rb) : swapK Ra Rb = swapK Rb Ra := by
  funext k
  rcases h with rfl | ⟨h12, h21⟩
  · rfl
  by_cases h1 : Ra <+: k
  · have h2 : ¬ Rb <+: k := by
      intro h2
      rcases prefix_cases h1 h2 with h | h
      · exact h12 h
      · exact h21 h
    rw [swap_one h1, swap_two h2 h1]
  · by_cases h2 : Rb <+: k
    · rw [swap_two h1 h2, swap_one h2]
    · rw [swap_none h1 h2, swap_none h2 h1]

theorem incomparable_comm {Ra Rb : Key} (h : Incomparable Ra Rb) : Incomparable Rb Ra := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h2, h1⟩

/-- The relations are kept when the heap is extended. -/
theorem cellRenamed_extend {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (he : HeapExtends h h') {fk : Key → Key} {i j : Nat} (hr : CellRenamed nodes h fk i j) :
    CellRenamed nodes h' fk i j := by
  rcases hr with ⟨k, a, b⟩ | ⟨v, a, b⟩ | ⟨t, a, b⟩ | ⟨I, a, b⟩ | ⟨Φ, a, b⟩
  · exact Or.inl ⟨k, heapExtends_path he a, heapExtends_path he b⟩
  · exact Or.inr (Or.inl ⟨v, heapExtends_value he a, heapExtends_value he b⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, heapExtends_thunk he a, heapExtends_thunk he b⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨I, heapExtends_instance he a,
      heapExtends_instance he b⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Φ, heapExtends_frame he a, heapExtends_frame he b⟩)))

theorem renamerRep_extend {nodes : List ir.program.Node} {h h' : eval.heap.Heap}
    (he : HeapExtends h h') {r : eval.query.canon.Renamer} (hr : RenamerRep nodes h r) :
    RenamerRep nodes h' r := by
  refine ⟨hr.1, fun a b i j hk => ?_⟩
  obtain ⟨hab, Ra, Rb, ha, hb, hi, hc⟩ := hr.2 a b i j hk
  exact ⟨hab, Ra, Rb, heapExtends_path he ha, heapExtends_path he hb, hi,
    cellRenamed_extend he hc⟩

/-! ## `Renamer::new`, `key`, `get` -/

/-- `Renamer::new`: the empty memo. -/
theorem renamer_new_spec (nodes : List ir.program.Node) (heap : eval.heap.Heap) :
    eval.query.canon.Renamer.new ⦃ r => RenamerRep nodes heap r ∧ r.memo.entries.val = [] ⦄ := by
  unfold eval.query.canon.Renamer.new
  obtain ⟨k, hk, hke, hw⟩ := spec_imp_exists new_spec
  rw [hk, bind_ok, spec_ok]
  refine ⟨⟨hw, fun a b i j h => ?_⟩, hke⟩
  have : keyGet k a b i ≠ none := by rw [h]; simp
  rw [keyGet_eq, hke] at this
  simp at this

/-- `Renamer::key`: the roots in increasing order, then the cell. -/
theorem renamer_key_spec (s : eval.query.canon.Swap) (id : Usize) :
    eval.query.canon.Renamer.key s id ⦃ t =>
      t = (if s.a ≤ s.b then (s.a, s.b, id) else (s.b, s.a, id)) ⦄ := by
  unfold eval.query.canon.Renamer.key
  split <;> simp [*]

/-- The key of the memo of the swap `s` and the cell `i`, as numbers. -/
def memoKey (s : eval.query.canon.Swap) (i : Nat) : Nat × Nat × Nat :=
  if s.a.val ≤ s.b.val then (s.a.val, s.b.val, i) else (s.b.val, s.a.val, i)

/-- The cell of the memo of the swap `s` for the cell `i`, if any. -/
def memoGet (r : eval.query.canon.Renamer) (s : eval.query.canon.Swap) (i : Nat) : Option Nat :=
  keyGet r.memo (memoKey s i).1 (memoKey s i).2.1 (memoKey s i).2.2

theorem keyGet_key (r : eval.query.canon.Renamer) (s : eval.query.canon.Swap) (id : Usize) :
    keyGet r.memo (if s.a ≤ s.b then (s.a, s.b, id) else (s.b, s.a, id)).1.val
      (if s.a ≤ s.b then (s.a, s.b, id) else (s.b, s.a, id)).2.1.val
      (if s.a ≤ s.b then (s.a, s.b, id) else (s.b, s.a, id)).2.2.val = memoGet r s id.val := by
  unfold memoGet memoKey
  by_cases h : s.a ≤ s.b
  · have h' : s.a.val ≤ s.b.val := by scalar_tac
    simp [h, h']
  · have h' : ¬ s.a.val ≤ s.b.val := by scalar_tac
    simp [h, h']

/-- `KeyTable::get` of the memo at the key of a swap and a cell. -/
theorem memo_get_spec {r : eval.query.canon.Renamer} (hw : WfKeyTable r.memo)
    (s : eval.query.canon.Swap) (id : Usize) :
    (do let t ← eval.query.canon.Renamer.key s id; eval.table.KeyTable.get r.memo t) ⦃ o =>
      o.map (·.val) = memoGet r s id.val ⦄ := by
  refine spec_bind (renamer_key_spec s id) ?_
  rintro t rfl
  refine spec_mono (get_spec r.memo _ hw) ?_
  intro o ho
  rw [ho, keyGet_key]

/-- `Renamer::get`: the cell of the memo, which it has. -/
theorem renamer_get_spec {r : eval.query.canon.Renamer} (hw : WfKeyTable r.memo)
    (s : eval.query.canon.Swap) (id : Usize) {j : Nat} (hj : memoGet r s id.val = some j) :
    eval.query.canon.Renamer.get r s id ⦃ x => x.val = j ⦄ := by
  unfold eval.query.canon.Renamer.get
  refine spec_bind (renamer_key_spec s id) ?_
  rintro t rfl
  refine spec_bind (get_spec r.memo _ hw) ?_
  intro o ho
  rw [keyGet_key, hj] at ho
  cases o with
  | none => simp at ho
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at ho
    simp only [spec_ok]
    exact ho

/-- The memo of a swap whose roots are those of the renamer holds a renamed cell. -/
theorem memoGet_renamed {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {r : eval.query.canon.Renamer} (hr : RenamerRep nodes heap r) {s : eval.query.canon.Swap}
    {Ra Rb : Key} (ha : PathRep heap s.a.val Ra) (hb : PathRep heap s.b.val Rb)
    {i j : Nat} (hj : memoGet r s i = some j) :
    CellRenamed nodes heap (swapK Ra Rb) i j := by
  unfold memoGet memoKey at hj
  split at hj
  · obtain ⟨-, Ra', Rb', ha', hb', -, hc⟩ := hr.2 _ _ _ _ hj
    rw [Lists.pathFun ha _ ha', Lists.pathFun hb _ hb']
    exact hc
  · obtain ⟨-, Ra', Rb', ha', hb', hi, hc⟩ := hr.2 _ _ _ _ hj
    rw [Lists.pathFun ha _ hb', Lists.pathFun hb _ ha', swapK_comm (incomparable_comm hi)]
    exact hc

/-! ## The cells a cell holds -/

/-- The ids that `kids` gives for a cell: the cells it holds, and none for a key. -/
def cellKids (heap : eval.heap.Heap) : eval.heap.Cell → List Nat
  | .PathPush _ _ | .Radical _ _ | .Pair _ _ => []
  | c => cellParts heap c

/-- A cell whose kids `kids` reads: no subject, source or violation, and its ranges within the
arrays. -/
def KidsOk (heap : eval.heap.Heap) : eval.heap.Cell → Prop
  | .List s => SpanIn heap.ids.val s
  | .Keyed r v => SpanIn heap.rows.val r ∧ SpanIn heap.ids.val v
  | .Instance _ _ s => SpanIn heap.args.val s
  | .Subject _ _ _ => False
  | .Source _ _ => False
  | .Violation _ => False
  | _ => True

theorem extend_ids_spec (v : alloc.vec.Vec Usize) (s : Slice Usize)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneUsize v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  have hl : v.length + s.length ≤ Usize.max := by simpa using h
  simp only [hl, ↓reduceDIte]
  have hc := List.clone_spec (clone := core.clone.CloneUsize.clone) (l := s.val)
    (fun x _ => by simp)
  refine spec_bind hc ?_
  intro s' hs'
  simp [hs'.1]

theorem kids_loop0_spec (rows : Slice eval.heap.Row) (out : alloc.vec.Vec Usize) (k : Usize)
    (hk : k.val ≤ rows.val.length) (hroom : out.val.length + rows.val.length ≤ Usize.max) :
    eval.query.canon.kids_loop0 out rows k ⦃ r =>
      r.val = out.val ++ (rows.val.drop k.val).map (·.instance) ⦄ := by
  unfold eval.query.canon.kids_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => rows.val.length - q.2.val)
    (inv := fun q => k.val ≤ q.2.val ∧ q.2.val ≤ rows.val.length ∧
      q.1.val = out.val ++ ((rows.val.drop k.val).take (q.2.val - k.val)).map (·.instance))
  · rintro ⟨o, j⟩ ⟨hkj, hj, ho⟩
    simp only at hkj hj ho ⊢
    unfold eval.query.canon.kids_loop0.body
    by_cases hlt : j < Slice.len rows
    · have hlt' : j.val < rows.val.length := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      step as ⟨x, hx⟩
      have hol : o.val.length < Usize.max := by
        rw [ho]; simp; omega
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [ho1, ho, hj1, show j.val + 1 - k.val = (j.val - k.val) + 1 by omega, List.take_add_one]
      simp only [List.map_append, List.append_assoc, List.getElem?_drop]
      rw [show k.val + (j.val - k.val) = j.val by omega, List.getElem?_eq_getElem hlt', hx]
      rfl
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hjs : j.val = rows.val.length := by
        have : ¬ j.val < rows.val.length := by simpa using hlt
        omega
      rw [ho, hjs]
      simp
  · exact ⟨le_refl _, hk, by simp⟩

theorem kids_loop1_spec (args : Slice eval.heap.Arg) (out : alloc.vec.Vec Usize) (k : Usize)
    (hk : k.val ≤ args.val.length) (hroom : out.val.length + args.val.length ≤ Usize.max) :
    eval.query.canon.kids_loop1 out args k ⦃ r =>
      r.val = out.val ++ (args.val.drop k.val).map (·.thunk) ⦄ := by
  unfold eval.query.canon.kids_loop1
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec Usize × Usize) => args.val.length - q.2.val)
    (inv := fun q => k.val ≤ q.2.val ∧ q.2.val ≤ args.val.length ∧
      q.1.val = out.val ++ ((args.val.drop k.val).take (q.2.val - k.val)).map (·.thunk))
  · rintro ⟨o, j⟩ ⟨hkj, hj, ho⟩
    simp only at hkj hj ho ⊢
    unfold eval.query.canon.kids_loop1.body
    by_cases hlt : j < Slice.len args
    · have hlt' : j.val < args.val.length := by simpa using hlt
      simp only [hlt, ↓reduceIte]
      step as ⟨x, hx⟩
      have hol : o.val.length < Usize.max := by
        rw [ho]; simp; omega
      step as ⟨o1, ho1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [ho1, ho, hj1, show j.val + 1 - k.val = (j.val - k.val) + 1 by omega, List.take_add_one]
      simp only [List.map_append, List.append_assoc, List.getElem?_drop]
      rw [show k.val + (j.val - k.val) = j.val by omega, List.getElem?_eq_getElem hlt', hx]
      rfl
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hjs : j.val = args.val.length := by
        have : ¬ j.val < args.val.length := by simpa using hlt
        omega
      rw [ho, hjs]
      simp
  · exact ⟨le_refl _, hk, by simp⟩

/-- `kids`: the cells that a cell holds (`cellKids`), for a cell whose kids it reads. -/
theorem kids_spec (heap : eval.heap.Heap) (id : Usize) {c : eval.heap.Cell}
    (hc : heap.cells.val[id.val]? = some c) (hk : KidsOk heap c)
    (hroom : (cellKids heap c).length < Usize.max) :
    eval.query.canon.kids heap id ⦃ ks => ks.val.map (·.val) = cellKids heap c ⦄ := by
  unfold eval.query.canon.kids
  rw [vec_index_ok hc, bind_ok]
  have hnew : (alloc.vec.Vec.new Usize).val = [] := rfl
  cases c <;> simp only [KidsOk] at hk
  all_goals
    try (simp only [spec_ok, alloc.vec.Vec.new, cellKids, cellParts]; rfl)
  case Range a b =>
    step as ⟨o, ho⟩
    step as ⟨o1, ho1⟩
    simp [ho1, ho, hnew, cellKids, cellParts]
  case List sp =>
    step with ids_of_spec heap sp hk as ⟨sl, hsl⟩
    simp only [cellKids, cellParts, spanIds] at hroom ⊢
    refine spec_mono (extend_ids_spec _ sl (by simp [hnew, hsl]; simpa using hroom.le)) ?_
    intro r hr
    simp [hr, hnew, hsl]
  case Inst j =>
    step as ⟨o, ho⟩
    simp [ho, hnew, cellKids, cellParts]
  case Keyed r v =>
    simp only [cellKids, cellParts, spanIds, List.length_append, List.length_map] at hroom
    step with rows_of_spec heap r hk.1 as ⟨rs, hrs⟩
    step with kids_loop0_spec rs (alloc.vec.Vec.new Usize) 0#usize (by simp)
      (by simp [hnew, hrs]; omega) as ⟨o, ho⟩
    step with ids_of_spec heap v hk.2 as ⟨sl, hsl⟩
    refine spec_mono (extend_ids_spec o sl (by simp [ho, hnew, hrs, hsl]; omega)) ?_
    intro x hx
    simp [hx, ho, hnew, hrs, hsl, cellKids, cellParts, spanIds]
  case Ready v =>
    step as ⟨o, ho⟩
    simp [ho, hnew, cellKids, cellParts]
  case Pending e f =>
    step as ⟨o, ho⟩
    simp [ho, hnew, cellKids, cellParts]
  case Instance d p sp =>
    simp only [cellKids, cellParts, List.length_cons, List.length_map] at hroom
    step as ⟨o, ho⟩
    step with args_of_spec heap sp hk as ⟨ag, hag⟩
    step with kids_loop1_spec ag o 0#usize (by simp)
      (by simp [ho, hnew, hag]; omega) as ⟨o1, ho1⟩
    simp [ho1, ho, hnew, hag, cellKids, cellParts]
  case FrameRoot j o =>
    step as ⟨x, hx⟩
    simp [hx, hnew, cellKids, cellParts]
  case Frame j o b p =>
    step as ⟨x, hx⟩
    step as ⟨x1, hx1⟩
    step as ⟨x2, hx2⟩
    simp [hx2, hx1, hx, hnew, cellKids, cellParts]

/-! ## Kids of a cell that stands for something -/

/-- The cell `i` stands for a key, a value, a thunk, an instance or a frame. -/
def Stands (nodes : List ir.program.Node) (heap : eval.heap.Heap) (i : Nat) : Prop :=
  (∃ k, PathRep heap i k) ∨ (∃ v, ValueRep nodes heap i v) ∨ (∃ t, ThunkRep nodes heap i t) ∨
    (∃ I, InstanceRep nodes heap i I) ∨ (∃ Φ, FrameRep nodes heap i Φ)

theorem forall₂_left_ex {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {x : α} (hx : x ∈ l) : ∃ y, R x y := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, hr⟩
    · exact ih hx

theorem instArgs_stand {nodes : List ir.program.Node} {heap : eval.heap.Heap} :
    ∀ (xs : List eval.heap.Arg) (al : List (Nat × Thunk)), InstArgsRep nodes heap xs al →
      ∀ a ∈ xs, ∃ t, ThunkRep nodes heap a.thunk.val t
  | [], _, _, a, ha => by cases ha
  | x :: xs, al, h, a, ha => by
    cases h with
    | cons hl ht hr =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_, ht⟩
      · exact instArgs_stand xs _ hr a ha

theorem rows_stand {nodes : List ir.program.Node} {heap : eval.heap.Heap} {VS : List Nat} :
    ∀ (rs : List eval.heap.Row) (rl : List (Instance × List Value)), RowsRep nodes heap VS rs rl →
      ∀ r ∈ rs, ∃ I, InstanceRep nodes heap r.instance.val I
  | [], _, _, r, hr => by cases hr
  | x :: rs, rl, h, r, hr => by
    cases h with
    | cons hi hs hk hrest =>
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨_, hi⟩
      · exact rows_stand rs _ hrest r hr

/-- Every value of a table laid out by its rows stands for a value: the `Inst` cell of the
instance of a row, or a part of its key. -/
theorem layout_stands {nodes : List ir.program.Node} {heap : eval.heap.Heap} {VS : List Nat} :
    ∀ (rs : List eval.heap.Row) (o : Nat) (rl : List (Instance × List Value)),
      KeyedLayout heap o rs (VS.drop o) → RowsRep nodes heap VS rs rl →
      ∀ x ∈ VS.drop o, ∃ v, ValueRep nodes heap x v
  | [], o, rl, hl, _, x, hx => by
    simp only [KeyedLayout] at hl
    rw [hl] at hx
    cases hx
  | r :: rs, o, rl, hl, hr, x, hx => by
    cases hr with
    | cons hi hs hk hr' =>
      cases hd : VS.drop o with
      | nil =>
        rw [hd] at hl
        simp [KeyedLayout] at hl
      | cons v vs' =>
        rw [hd] at hl hx
        obtain ⟨hv, hst, hlen, hl'⟩ := hl
        have hd1 : VS.drop (o + 1) = vs' := by
          have : VS.drop (o + 1) = (VS.drop o).drop 1 := by simp [List.drop_drop]
          rw [this, hd]
          rfl
        have hd2 : VS.drop (o + 1 + r.key_len.val) = vs'.drop r.key_len.val := by
          rw [← hd1, List.drop_drop]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨_, ValueRep.inst hv hi⟩
        · rw [← List.take_append_drop r.key_len.val vs', List.mem_append] at hx
          rcases hx with hx | hx
          · rw [← hd1, ← hst] at hx
            exact forall₂_left_ex hk hx
          · rw [← hd2] at hx hl'
            exact layout_stands rs _ _ hl' hr' x hx

/-- Every kid of a cell that stands for something stands for something and is an earlier cell,
and `kids` reads the cell. -/
theorem stands_kids {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {i : Nat} {c : eval.heap.Cell} (hs : Stands nodes heap i)
    (hc : heap.cells.val[i]? = some c) :
    KidsOk heap c ∧ ∀ j ∈ cellKids heap c, Stands nodes heap j ∧ j < i := by
  have hlt : ∀ j ∈ cellKids heap c, j < i := by
    intro j hj
    apply hw.2.1 i c hc j
    cases c <;> first | exact hj | simp [cellKids] at hj
  suffices h : KidsOk heap c ∧ ∀ j ∈ cellKids heap c, Stands nodes heap j from
    ⟨h.1, fun j hj => ⟨h.2 j hj, hlt j hj⟩⟩
  rcases hs with ⟨k, hp⟩ | ⟨v, hv⟩ | ⟨t, ht⟩ | ⟨I, hI⟩ | ⟨Φ, hΦ⟩
  · cases hp with
    | nil h0 => cases Lists.cell_eq hc h0; exact ⟨trivial, fun j hj => by cases hj⟩
    | push h0 _ _ => cases Lists.cell_eq hc h0; exact ⟨trivial, fun j hj => by cases hj⟩
  · cases hv with
    | bool h0 => cases Lists.cell_eq hc h0; exact ⟨trivial, fun j hj => by cases hj⟩
    | num h0 | radical h0 | pair h0 => cases Lists.cell_eq hc h0; exact ⟨trivial, fun j hj => by cases hj⟩
    | amt h0 => cases Lists.cell_eq hc h0; exact ⟨trivial, fun j hj => by cases hj⟩
    | text h0 => cases Lists.cell_eq hc h0; exact ⟨trivial, fun j hj => by cases hj⟩
    | range h0 hx hy =>
      cases Lists.cell_eq hc h0
      refine ⟨trivial, fun j hj => ?_⟩
      change j ∈ [_, _] at hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inl ⟨_, hx⟩)
      · rw [List.mem_singleton.mp hj]; exact Or.inr (Or.inl ⟨_, hy⟩)
    | list h0 hsp hts =>
      cases Lists.cell_eq hc h0
      refine ⟨hsp, fun j hj => ?_⟩
      obtain ⟨t, h⟩ := forall₂_left_ex hts hj
      exact Or.inr (Or.inr (Or.inl ⟨t, h⟩))
    | inst h0 hj =>
      cases Lists.cell_eq hc h0
      refine ⟨trivial, fun j' hj' => ?_⟩
      change j' ∈ [_] at hj'
      rw [List.mem_singleton.mp hj']
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hj⟩)))
    | keyed h0 hsr hsv hr =>
      cases Lists.cell_eq hc h0
      refine ⟨⟨hsr, hsv⟩, fun j hj => ?_⟩
      change j ∈ _ ++ _ at hj
      rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hj
        obtain ⟨I, hI⟩ := rows_stand _ _ hr r hr'
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨I, hI⟩)))
      · have hlay := hw.inv.2.2.2.2.2.2.2.2.2.1 i _ hc
        simp only [CellValid] at hlay
        obtain ⟨v', hv'⟩ := layout_stands (VS := spanIds heap _) _ 0 _ (by simpa using hlay) hr j
          (by simpa using hj)
        exact Or.inr (Or.inl ⟨v', hv'⟩)
  · cases ht with
    | ready h0 hv =>
      cases Lists.cell_eq hc h0
      refine ⟨trivial, fun j hj => ?_⟩
      change j ∈ [_] at hj
      rw [List.mem_singleton.mp hj]
      exact Or.inr (Or.inl ⟨_, hv⟩)
    | pending h0 he hf =>
      cases Lists.cell_eq hc h0
      refine ⟨trivial, fun j hj => ?_⟩
      change j ∈ [_] at hj
      rw [List.mem_singleton.mp hj]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hf⟩)))
  · cases hI with
    | mk h0 hd hp hsp ha =>
      cases Lists.cell_eq hc h0
      refine ⟨hsp, fun j hj => ?_⟩
      change j ∈ _ :: _ at hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inl ⟨_, hp⟩
      · obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hj
        obtain ⟨t, ht⟩ := instArgs_stand _ _ ha a ha'
        exact Or.inr (Or.inr (Or.inl ⟨t, ht⟩))
  · cases hΦ with
    | root h0 hj ho =>
      cases Lists.cell_eq hc h0
      refine ⟨trivial, fun j' hj' => ?_⟩
      change j' ∈ [_] at hj'
      rw [List.mem_singleton.mp hj']
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hj⟩)))
    | cons h0 hj ho ht hn he hp =>
      cases Lists.cell_eq hc h0
      refine ⟨trivial, fun j' hj' => ?_⟩
      change j' ∈ [_, _, _] at hj'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
      rcases hj' with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hj⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨_, ht⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hp⟩)))

end Lemma.Link.QueryCanon
