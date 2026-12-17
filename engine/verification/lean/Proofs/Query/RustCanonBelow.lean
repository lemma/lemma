module
public import Proofs.Query.RustCanonCell
public import Proofs.QueryRenameOwn
import all Aeneas.Data.List.List

/-! `all_below` of `engine/src/core/eval/query/canon.rs`: whether every instance that a
cell holds, at any depth, is at a key below the root.

`all_below_spec` proves it exactly against a statement of the heap (`AllBelow`): every `Instance`
cell that the cell reaches through the cells that `kids` gives (`Reach`) has a key that the root
begins. The search is depth first with a table of the cells seen and a path: the kid at the next
index of the top is looked at, and the first time it is seen its key is checked and it is pushed;
the top is popped once its kids are looked at. Each cell of the path is a kid of the one before it
(`BChain`), so the path strictly decreases and holds at most `id + 1` cells (the room of each push is
the cell count). The measure is the number of cells not seen, then the length of the path and the
kids of the path still to look at. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryCanon

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren

/-! ## Reaching cells (`Reach`, `reach_snoc`: `RustCanonCell.lean`) -/

/-- An `Instance` cell has a key that the root `R` begins. -/
def InstBelow (heap : eval.heap.Heap) (R : Key) (j : Nat) : Prop :=
  ∀ d p sp, heap.cells.val[j]? = some (.Instance d p sp) → ∀ k, PathRep heap p.val k → R <+: k

/-- Every `Instance` cell that the cell `i` reaches has a key that the root `R` begins. -/
def AllBelow (heap : eval.heap.Heap) (R : Key) (i : Nat) : Prop :=
  ∀ j, Reach heap i j → InstBelow heap R j

section Reach

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem reach_stands (hw : WfHeap nodes heap) {i j : Nat} (h : Reach heap i j)
    (hs : Stands nodes heap i) : Stands nodes heap j := by
  induction h with
  | refl => exact hs
  | step hc hk _ ih => exact ih ((stands_kids hw hs hc).2 _ hk).1

/-- The key of an `Instance` cell that stands for something. -/
theorem stands_instance {j : Nat} (hs : Stands nodes heap j) {d p : Usize} {sp : eval.heap.Span}
    (hc : heap.cells.val[j]? = some (.Instance d p sp)) : ∃ k, PathRep heap p.val k := by
  rcases hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact (kind_ne h.kind ⟨_, hc, rfl⟩ (by simp [cellKind])).elim
  · exact (kind_ne h.kind ⟨_, hc, rfl⟩ (by simp [cellKind])).elim
  · exact (kind_ne h.kind ⟨_, hc, rfl⟩ (by simp [cellKind])).elim
  · cases h with
    | mk h' _ hp _ _ =>
      cases Lists.cell_eq hc h'
      exact ⟨_, hp⟩
  · exact (kind_ne h.kind ⟨_, hc, rfl⟩ (by simp [cellKind])).elim

end Reach

/-! ## Counting the cells not seen -/

/-- The sum of `f` over the cells below `n` that `p` holds of. -/
def wsum (f : Nat → Nat) (p : Nat → Bool) (n : Nat) : Nat :=
  (((List.range n).filter p).map f).sum

theorem wsum_succ (f : Nat → Nat) (p : Nat → Bool) (n : Nat) :
    wsum f p (n + 1) = wsum f p n + (if p n then f n else 0) := by
  unfold wsum
  rw [List.range_succ, List.filter_append]
  cases h : p n <;> simp [h]

theorem wsum_eq {f : Nat → Nat} {p p' : Nat → Bool} :
    ∀ {n : Nat}, (∀ j < n, p' j = p j) → wsum f p' n = wsum f p n
  | 0, _ => rfl
  | n + 1, h => by
    rw [wsum_succ, wsum_succ, h n (by omega), wsum_eq (fun j hj => h j (by omega))]

/-- Dropping the cell `t` from `p` lowers the sum by `f t`. -/
theorem wsum_drop {f : Nat → Nat} {p p' : Nat → Bool} {t : Nat}
    (hsame : ∀ j, j ≠ t → p' j = p j) (ht : p t = true) (ht' : p' t = false) :
    ∀ n, t < n → wsum f p' n + f t = wsum f p n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [wsum_succ, wsum_succ]
    by_cases e : n = t
    · subst e
      rw [wsum_eq (fun j hj => hsame j (by omega)), ht, ht']
      simp
    · rw [hsame n e, ← wsum_drop hsame ht ht' n (by omega)]
      omega

theorem wsum_le (f : Nat → Nat) (p : Nat → Bool) (n : Nat) :
    wsum f p n ≤ wsum f (fun _ => true) n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    rw [wsum_succ, wsum_succ]
    split <;> simp <;> omega

theorem kidsSum_eq (heap : eval.heap.Heap) (n : Nat) :
    wsum (fun j => (kidsAt heap j).length) (fun _ => true) n = kidsSum heap n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wsum_succ, kidsSum_succ, ih]; rfl

theorem wsum_one (n : Nat) : wsum (fun _ => 1) (fun _ => true) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wsum_succ, ih]; rfl

/-! ## The table of the cells seen -/

/-- Whether the table has no entry of the cell `j`. -/
def unseenAt (seen : eval.table.KeyTable) (j : Nat) : Bool := (keyGet seen j 0 0).isNone

theorem keyGet_none_iff (t : eval.table.KeyTable) (key : Usize × Usize × Usize) :
    keyGet t key.1.val key.2.1.val key.2.2.val = none ↔ ∀ e ∈ t.entries.val, e.key ≠ key := by
  rw [keyGet_eq, Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h e he hk
    exact h e he ((keyIs_iff key e).mpr hk)
  · intro h e he hk
    exact h e he ((keyIs_iff key e).mp (by simpa using hk))

/-- `KeyTable::insert` of a cell: whether the table had no entry of it, and the table with one. -/
theorem seen_insert {seen : eval.table.KeyTable} {top : Usize} {p : Bool × eval.table.KeyTable}
    (h : Inserted seen (top, 0#usize, 0#usize) 0#usize p) :
    (p.1 = unseenAt seen top.val) ∧
    (∀ j, unseenAt p.2 j = (unseenAt seen j && decide (j ≠ top.val))) ∧
    p.2.entries.val.length = seen.entries.val.length + (if unseenAt seen top.val then 1 else 0) := by
  have hk := keyGet_inserted h
  have hn : keyGet seen top.val 0 0 = none ↔ ∀ e ∈ seen.entries.val, e.key ≠ (top, 0#usize, 0#usize) :=
    keyGet_none_iff seen (top, 0#usize, 0#usize)
  obtain ⟨added, t'⟩ := p
  rcases h with ⟨rfl, hnew, he⟩ | ⟨rfl, ⟨e, he, hek⟩, ht⟩
  · have hu : unseenAt seen top.val = true := by
      unfold unseenAt
      rw [hn.mpr hnew]
      rfl
    refine ⟨hu.symm, fun j => ?_, by simp [he, hu]⟩
    unfold unseenAt
    rw [hk]
    by_cases e : j = top.val
    · subst e
      simp [hn.mpr hnew]
    · simp [e, Ne.symm e]
  · have hu : unseenAt seen top.val = false := by
      unfold unseenAt
      have : keyGet seen top.val 0 0 ≠ none := fun h0 => hn.mp h0 e he hek
      cases h0 : keyGet seen top.val 0 0
      · exact absurd h0 this
      · rfl
    subst ht
    refine ⟨hu.symm, fun j => ?_, by simp [hu]⟩
    by_cases e : j = top.val
    · subst e
      simp [hu]
    · simp [e]

/-! ## The path of the search -/

/-- Each cell of the path is the kid of the one before it, at the index before its next one. -/
def BChain (heap : eval.heap.Heap) : List (Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | f :: g :: rest => (0 < f.2 ∧ (kidsAt heap f.1)[f.2 - 1]? = some g.1) ∧ BChain heap (g :: rest)

section Chain

variable {heap : eval.heap.Heap}

theorem bchain_snoc :
    ∀ {l : List (Nat × Nat)} {x y : Nat × Nat}, BChain heap (l ++ [x]) →
      (0 < x.2 ∧ (kidsAt heap x.1)[x.2 - 1]? = some y.1) → BChain heap (l ++ [x] ++ [y])
  | [], _, _, _, h => ⟨h, trivial⟩
  | [_], _, _, ⟨ha, _⟩, h => ⟨ha, h, trivial⟩
  | _ :: b :: rest, _, _, ⟨ha, hr⟩, h => ⟨ha, bchain_snoc (l := b :: rest) hr h⟩

theorem bchain_set :
    ∀ {l : List (Nat × Nat)} {t k k' : Nat}, BChain heap (l ++ [(t, k)]) →
      BChain heap (l ++ [(t, k')])
  | [], _, _, _, _ => trivial
  | [_], _, _, _, ⟨h, _⟩ => ⟨h, trivial⟩
  | _ :: b :: rest, _, _, _, ⟨h, hr⟩ => ⟨h, bchain_set (l := b :: rest) hr⟩

theorem bchain_init :
    ∀ {l : List (Nat × Nat)} {x : Nat × Nat}, BChain heap (l ++ [x]) → BChain heap l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: b :: rest, _, ⟨h, hr⟩ => ⟨h, bchain_init (l := b :: rest) hr⟩

/-- The path strictly decreases: a cell holds only older cells. -/
theorem bchain_lt {nodes : List ir.program.Node} (hw : WfHeap nodes heap) :
    ∀ {fs : List (Nat × Nat)}, BChain heap fs → (fs.map (·.1)).Pairwise (fun x y => y < x)
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: rest, ⟨h, hr⟩ => by
    have ih := bchain_lt hw (fs := b :: rest) hr
    have hba : b.1 < a.1 := kidsAt_lt hw (List.mem_of_getElem? h.2)
    simp only [List.map_cons] at ih ⊢
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro y hy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hba
    · exact lt_trans ((List.pairwise_cons.mp ih).1 y hy) hba

end Chain

/-! ## The search -/

/-- What the search keeps: the cells seen are reached, and counted with the cells not seen; the
cell is seen; the path goes from the cell down, each cell of it seen, with the kids before its next
index seen; a cell seen and not on the path has its kids seen; while every key so far is below the
root, the cells seen have keys below the root, and once one is not, the cell is not all below. -/
def BelowInv (heap : eval.heap.Heap) (R : Key) (id : Nat)
    (q : eval.table.KeyTable × alloc.vec.Vec Usize × alloc.vec.Vec Usize × Bool) : Prop :=
  WfKeyTable q.1 ∧
  (∀ j, unseenAt q.1 j = false → j < heap.cells.val.length ∧ Reach heap id j) ∧
  q.1.entries.val.length + wsum (fun _ => 1) (unseenAt q.1) heap.cells.val.length =
    heap.cells.val.length ∧
  unseenAt q.1 id = false ∧
  (∃ fs : List (Nat × Nat), q.2.1.val.map (·.val) = fs.map (·.1) ∧
    q.2.2.1.val.map (·.val) = fs.map (·.2) ∧ (fs = [] ∨ (fs.map (·.1)).head? = some id) ∧
    BChain heap fs ∧
    (∀ f ∈ fs, unseenAt q.1 f.1 = false ∧ f.2 ≤ (kidsAt heap f.1).length ∧
      ∀ k < f.2, ∀ j, (kidsAt heap f.1)[k]? = some j → unseenAt q.1 j = false) ∧
    (∀ j, unseenAt q.1 j = false → (∀ f ∈ fs, f.1 ≠ j) →
      ∀ k ∈ kidsAt heap j, unseenAt q.1 k = false)) ∧
  (q.2.2.2 = true → ∀ j, unseenAt q.1 j = false → InstBelow heap R j) ∧
  (q.2.2.2 = false → ¬ AllBelow heap R id)

/-- The measure of the search: the cells not seen, then the length of the path and the kids of the
path still to look at. -/
def belowMeasure (heap : eval.heap.Heap)
    (q : eval.table.KeyTable × alloc.vec.Vec Usize × alloc.vec.Vec Usize × Bool) : Nat :=
  wsum (fun _ => 1) (unseenAt q.1) heap.cells.val.length *
      (kidsSum heap heap.cells.val.length + 2) +
    q.2.1.val.length + restOf heap (framesOf q.2.1 q.2.2.1)

section Dfs

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

/-- With an empty path, every cell the cell reaches is seen. -/
theorem dfs_closed {id : Nat} {seen : eval.table.KeyTable}
    (hcl : ∀ j, unseenAt seen j = false → ∀ c, heap.cells.val[j]? = some c →
      ∀ k ∈ cellKids heap c, unseenAt seen k = false)
    (hid : unseenAt seen id = false) : ∀ j, Reach heap id j → unseenAt seen j = false := by
  intro j h
  induction h with
  | refl => exact hid
  | step hc hk _ ih => exact ih (hcl _ hid _ hc _ hk)

theorem instBelow_not {R : Key} {j : Nat} {c : eval.heap.Cell} (hc : heap.cells.val[j]? = some c)
    (hn : cellKind c ≠ 3) : InstBelow heap R j := by
  intro d p sp h
  rw [hc] at h
  cases h
  simp [cellKind] at hn

theorem instBelow_inst {R : Key} {j : Nat} {d p : Usize} {sp : eval.heap.Span} {k : Key}
    (hc : heap.cells.val[j]? = some (.Instance d p sp)) (hpk : PathRep heap p.val k) :
    InstBelow heap R j ↔ R <+: k := by
  constructor
  · intro h
    exact h d p sp hc k hpk
  · intro h d' p' sp' hc' k' hk'
    rw [hc] at hc'
    cases hc'
    rw [← Lists.pathFun hpk _ hk']
    exact h

end Dfs

section Loop

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem unseen_lt {seen : eval.table.KeyTable} {j : Nat} (hu : unseenAt seen j = true)
    (hj : j < heap.cells.val.length) :
    1 ≤ wsum (fun _ => 1) (unseenAt seen) heap.cells.val.length := by
  have := wsum_drop (f := fun _ => 1) (p' := fun x => unseenAt seen x && decide (x ≠ j))
    (fun x hx => by simp [hx]) hu (by simp) _ hj
  omega

abbrev BelowTrace (h : eval.heap.Heap) (R : Key) (id : Nat) (pre : alloc.vec.Vec eval.heap.Seg)
    (first : eval.table.KeyTable) :=
  Lemma.Machine.History (fun (t,p,n,b) =>
    eval.query.canon.all_below_loop.body h.cells h.ids h.words h.dims h.rows h.args
      h.enclosings h.types h.index h.lookups h.lookup_of pre t p n b)
    (fun z _ => Lemma.Machine.Inserts first z.1 ∧ BelowInv h R id z)

def BelowRun (h : eval.heap.Heap) (id root : Usize) (R : Key) (b : Bool) : Prop :=
  ∃ pre first added seen, ∃ p n : alloc.vec.Vec Usize, ∃ keep,
    eval.cells.path_segments h root = ok pre ∧ eval.table.KeyTable.new = ok first ∧
    first.insert (id,0#usize,0#usize) 0#usize = ok (added,seen) ∧
    p.val = [id] ∧ n.val = [0#usize] ∧ BelowTrace h R id.val pre first (seen,p,n,keep) b

/-- The search of `all_below`. -/
theorem all_below_loop_spec (hw : WfHeap nodes heap) {id : Nat} (hs : Stands nodes heap id)
    {R : Key} (pre : alloc.vec.Vec eval.heap.Seg) (hpre : List.Forall₂ SegRep pre.val R)
    (hroomK : KidsFit heap (id + 1) 0)
    (seen : eval.table.KeyTable) (path next : alloc.vec.Vec Usize) (ok1 : Bool)
    {first : eval.table.KeyTable} (inserts : Lemma.Machine.Inserts first seen)
    (hinv : BelowInv heap R id (seen, path, next, ok1)) :
    eval.query.canon.all_below_loop heap.cells heap.ids heap.words heap.dims heap.rows heap.args
      heap.enclosings heap.types heap.index heap.lookups heap.lookup_of pre seen path next ok1
      ⦃ b => BelowTrace heap R id pre first (seen,path,next,ok1) b ∧ (b = true ↔ AllBelow heap R id) ⦄ := by
  unfold eval.query.canon.all_below_loop
  have hid : id < heap.cells.val.length := stands_lt hs
  have hcap : heap.cells.val.length ≤ Usize.max := heap.cells.property
  apply QueryWorld.invariantHistory (measure := belowMeasure heap)
    (inv := fun z => Lemma.Machine.Inserts first z.1 ∧ BelowInv heap R id z)
  · rintro ⟨seen, P, N, ok1⟩ ⟨prior,hinv⟩
    unfold eval.query.canon.all_below_loop.body
    obtain ⟨hwk, hseen, hent, hidS, ⟨fs, hP, hN, hhd, hB, hfr, hcl⟩, hok, hnok⟩ := hinv
    simp only at hwk hseen hent hidS hP hN hhd hB hfr hcl hok hnok
    cases ok1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
      simpa using hnok rfl
    | true =>
      simp only [↓reduceIte]
      have hemp : alloc.vec.Vec.is_empty P = ok (decide (P.length = 0)) := rfl
      rw [hemp, bind_ok]
      have hib := hok rfl
      rcases List.eq_nil_or_concat fs with rfl | ⟨pre0, ft, hfs⟩
      · -- the path is empty: every cell the cell reaches is seen
        have he : P.val = [] := by simpa using hP
        have hd : decide (P.length = 0) = true := by simp [alloc.vec.Vec.length, he]
        simp only [hd, ↓reduceIte, spec_ok, true_iff]
        have hcl' : ∀ j, unseenAt seen j = false → ∀ c, heap.cells.val[j]? = some c →
            ∀ k ∈ cellKids heap c, unseenAt seen k = false := by
          intro j hj c hc k hk
          exact hcl j hj (by simp) k (by rw [kidsAt_of hc]; exact hk)
        intro j hj
        exact hib j (dfs_closed hcl' hidS j hj)
      rw [List.concat_eq_append] at hfs
      subst hfs
      obtain ⟨t, k⟩ := ft
      obtain ⟨hPl, tx, htx, htxv⟩ := last_of_map (show P.val.map (·.val) = pre0.map (·.1) ++ [t]
        by rw [hP]; simp)
      obtain ⟨hNl, kx, hkx, hkxv⟩ := last_of_map (show N.val.map (·.val) = pre0.map (·.2) ++ [k]
        by rw [hN]; simp)
      simp only [List.length_map] at hPl hNl htx hkx
      have hd : decide (P.length = 0) = false := by simp [alloc.vec.Vec.length, hPl]
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i, hi⟩
      have hi' : i.val = pre0.length := by scalar_tac
      rw [walk_index_usize (show P.val[i.val]? = some tx by rw [hi']; exact htx), bind_ok,
        walk_index_usize (show N.val[i.val]? = some kx by rw [hi']; exact hkx), bind_ok]
      -- the top of the path
      have hpw := bchain_lt hw hB
      have hhead : ((pre0 ++ [(t, k)]).map (·.1)).head? = some id := by
        rcases hhd with h | h
        · simp at h
        · exact h
      obtain ⟨hbnd, hlen⟩ := head_bound hpw hhead
      have htid : t ≤ id := hbnd t (by simp)
      obtain ⟨htS, htk, htkids⟩ := hfr (t, k) (by simp)
      simp only at htS htk htkids
      obtain ⟨htN, htR⟩ := hseen t htS
      have hts : Stands nodes heap t := reach_stands hw htR hs
      obtain ⟨c, hc⟩ : ∃ c, heap.cells.val[t]? = some c := ⟨_, List.getElem?_eq_getElem htN⟩
      obtain ⟨hko, hkst⟩ := stands_kids hw hts hc
      have hka : kidsAt heap t = cellKids heap c := kidsAt_of hc
      rw [← htxv] at hc
      rw [walk_index_usize hc, bind_ok]
      have hK : (kidsAt heap t).length ≤ kidsSum heap heap.cells.val.length := kidsAt_le heap htN
      have hmeas0 : belowMeasure heap (seen, P, N, true) =
          wsum (fun _ => 1) (unseenAt seen) heap.cells.val.length *
            (kidsSum heap heap.cells.val.length + 2) + (pre0.length + 1) + restOf heap pre0 +
            ((kidsAt heap t).length - k) := by
        unfold belowMeasure framesOf
        simp only
        rw [hP, hN, zip_map_fst_snd, restOf_snoc, hPl]
        simp only
        omega
      refine spec_bind (Pₘ := fun b1 => b1 = true → cellKids heap c = []) ?_ ?_
      · cases c <;> simp [cellKids, cellParts]
      intro b1 hb1
      refine spec_bind (Pₘ := fun n => n.val = (kidsAt heap t).length) ?_ ?_
      · cases b1 with
        | true =>
          simp only [↓reduceIte, spec_ok]
          rw [hka, hb1 rfl]; rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine spec_mono (kid_count_spec heap tx hc hko ?_) ?_
          · have := hroomK t (by omega) c (by rw [htxv] at hc; exact hc) hko
            omega
          · intro n hn; rw [hn, hka]
      intro cnt hcnt
      by_cases hlt : kx < cnt
      · have hlt' : k < (kidsAt heap t).length := by
          have : kx.val < cnt.val := by scalar_tac
          omega
        simp only [hlt, ↓reduceIte]
        step as ⟨i2, hi2⟩
        have hi2v : i2.val = k + 1 := by omega
        rw [walk_idx_mut i (show N.val[i.val]? = some kx by rw [hi']; exact hkx), bind_ok]
        refine spec_bind (kid_at_spec heap tx kx hc hko (by rw [← hka, hkxv]; exact hlt')) ?_
        intro kid hkid
        rw [← hka, hkxv] at hkid
        have hkidlt : kid.val < t := kidsAt_lt hw (List.mem_of_getElem? hkid)
        have hkidN : kid.val < heap.cells.val.length := by omega
        have hkidR : Reach heap id kid.val :=
          reach_snoc htR (by rw [htxv] at hc; exact hc) (by rw [← hka]; exact List.mem_of_getElem? hkid)
        have hNs : (N.set i i2).val.map (·.val) = pre0.map (·.2) ++ [k + 1] := by
          rw [set_last_map i i2 (show N.val.map (·.val) = pre0.map (·.2) ++ [k] by rw [hN]; simp)
            (by simpa using hi'), hi2v]
        refine spec_bind (QueryWorld.with_call (insert_spec' seen (kid, 0#usize, 0#usize) 0#usize hwk ?_)) ?_
        · intro hnew
          have h0 : keyGet seen kid.val 0 0 = none :=
            (keyGet_none_iff seen (kid, 0#usize, 0#usize)).mpr hnew
          have hu : unseenAt seen kid.val = true := by
            unfold unseenAt
            rw [h0]
            rfl
          have := unseen_lt hu hkidN
          omega
        rintro ⟨b2, seen1⟩ ⟨insert,hins, hwk1⟩
        obtain ⟨hb2, hu1, hl1⟩ := seen_insert hins
        simp only at hb2 hu1 hl1
        simp only [uncurry_apply_pair]
        have hmono : ∀ j, unseenAt seen j = false → unseenAt seen1 j = false := by
          intro j hj; rw [hu1, hj]; rfl
        have hkid1 : unseenAt seen1 kid.val = false := by rw [hu1]; simp
        have hseen1 : ∀ j, unseenAt seen1 j = false → j = kid.val ∨ unseenAt seen j = false := by
          intro j hj
          by_cases e : j = kid.val
          · exact Or.inl e
          · right; rw [hu1] at hj; simpa [e] using hj
        cases hbk : unseenAt seen kid.val with
        | true =>
          rw [hbk] at hb2
          subst hb2
          simp only [↓reduceIte]
          have hkS : Stands nodes heap kid.val := reach_stands hw hkidR hs
          obtain ⟨c1, hc1⟩ : ∃ c, heap.cells.val[kid.val]? = some c :=
            ⟨_, List.getElem?_eq_getElem hkidN⟩
          rw [walk_index_usize hc1, bind_ok]
          refine spec_bind (Pₘ := fun q => q.1 = N.set i i2 ∧
            (q.2 = true ↔ InstBelow heap R kid.val)) ?_ ?_
          · cases c1
            case Instance d p sp =>
              obtain ⟨kk, hpk⟩ := stands_instance hkS hc1
              dsimp only
              refine spec_bind (Encode.path_segments_spec heap hw p kk hpk) ?_
              intro v hv
              refine spec_bind (starts_with_spec (pre := alloc.vec.Vec.deref pre)
                (segs := alloc.vec.Vec.deref v) (by simpa [alloc.vec.Vec.deref] using hpre)
                (by simpa [alloc.vec.Vec.deref] using hv.1)) ?_
              intro b hb
              exact (spec_ok _).mpr ⟨rfl, by rw [hb, decide_eq_true_iff, instBelow_inst hc1 hpk]⟩
            all_goals
              dsimp only
              exact (spec_ok _).mpr
                ⟨rfl, iff_of_true rfl (instBelow_not hc1 (by simp [cellKind]))⟩
          rintro ⟨next1, ok2⟩ ⟨hn1, hok2⟩
          simp only at hn1 hok2
          subst hn1
          have hB2 : BChain heap (pre0 ++ [(t, k + 1)] ++ [(kid.val, 0)]) :=
            bchain_snoc (bchain_set hB) ⟨by simp, by simpa using hkid⟩
          have hpw2 := bchain_lt hw hB2
          have hhead2 : ((pre0 ++ [(t, k + 1)] ++ [(kid.val, 0)] : List (Nat × Nat)).map (·.1)).head? = some id := by
            rw [← hhead]; cases pre0 <;> simp
          have hlen2 : pre0.length + 2 ≤ id + 1 := by
            have := (head_bound hpw2 hhead2).2
            simpa using this
          refine spec_bind (alloc.vec.Vec.push_spec P kid (by omega)) ?_
          intro P2 hP2
          refine spec_bind (alloc.vec.Vec.push_spec (N.set i i2) 0#usize (by simp; omega)) ?_
          intro N2 hN2
          simp only [spec_ok]
          have hP2m : P2.val.map (·.val) = (pre0 ++ [(t, k + 1)] ++ [(kid.val, 0)] : List (Nat × Nat)).map (·.1) := by
            rw [hP2, List.map_append, hP]; simp
          have hN2m : N2.val.map (·.val) = (pre0 ++ [(t, k + 1)] ++ [(kid.val, 0)] : List (Nat × Nat)).map (·.2) := by
            rw [hN2, List.map_append, hNs]; simp
          have hfun : unseenAt seen1 = fun j => unseenAt seen j && decide (j ≠ kid.val) := by
            funext j; exact hu1 j
          have hws := wsum_drop (f := fun _ => 1) (p := unseenAt seen) (p' := unseenAt seen1)
            (fun j hj => by rw [hfun]; simp [hj]) hbk hkid1 _ hkidN
          rw [hbk] at hl1
          simp only [↓reduceIte] at hl1
          refine ⟨prior.step insert,⟨hwk1, ?_, ?_, hmono id hidS,
            ⟨pre0 ++ [(t, k + 1)] ++ [(kid.val, 0)], hP2m, hN2m, Or.inr hhead2, hB2, ?_, ?_⟩,
            ?_, ?_⟩, ?_⟩
          · intro j hj
            rcases hseen1 j hj with rfl | hj
            · exact ⟨hkidN, hkidR⟩
            · exact hseen j hj
          · simp only
            omega
          · intro f hf
            rw [List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at hf
            rcases hf with (hf | rfl) | rfl
            · obtain ⟨a, b, c⟩ := hfr f (by simp [hf])
              exact ⟨hmono _ a, b, fun k' hk' j hj => hmono j (c k' hk' j hj)⟩
            · refine ⟨hmono _ htS, by simp; omega, ?_⟩
              intro k' hk' j hj
              by_cases e : k' = k
              · subst e; rw [hkid] at hj; cases hj; exact hkid1
              · exact hmono j (htkids k' (by simp at hk'; omega) j hj)
            · exact ⟨hkid1, by simp, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
          · intro j hj hnot k' hk'
            rcases hseen1 j hj with rfl | hj'
            · exact absurd rfl (hnot (kid.val, 0) (by simp))
            · exact hmono k' (hcl j hj' (fun f hf => by
                rw [List.mem_append, List.mem_singleton] at hf
                rcases hf with hf | rfl
                · exact hnot f (by simp [hf])
                · exact hnot (t, k + 1) (by simp)) k' hk')
          · intro h2 j hj
            rcases hseen1 j hj with rfl | hj
            · exact hok2.mp h2
            · exact hib j hj
          · intro h2 hall
            simp only at h2
            have := hok2.mpr (hall _ hkidR)
            rw [h2] at this
            cases this
          · have hKk : (kidsAt heap kid.val).length ≤ kidsSum heap heap.cells.val.length :=
              kidsAt_le heap hkidN
            have hm2 : belowMeasure heap (seen1, P2, N2, ok2) =
                wsum (fun _ => 1) (unseenAt seen1) heap.cells.val.length *
                  (kidsSum heap heap.cells.val.length + 2) + (pre0.length + 2) + restOf heap pre0 +
                  ((kidsAt heap t).length - (k + 1)) + (kidsAt heap kid.val).length := by
              unfold belowMeasure framesOf
              simp only
              rw [hP2m, hN2m, zip_map_fst_snd, restOf_snoc, restOf_snoc, hP2]
              simp only [List.length_append, List.length_singleton, hPl]
              omega
            rw [hm2, hmeas0]
            have e : wsum (fun _ => 1) (unseenAt seen) heap.cells.val.length *
                (kidsSum heap heap.cells.val.length + 2) =
                wsum (fun _ => 1) (unseenAt seen1) heap.cells.val.length *
                  (kidsSum heap heap.cells.val.length + 2) + (kidsSum heap heap.cells.val.length + 2) := by
              rw [← hws, Nat.succ_mul]
            omega
        | false =>
          rw [hbk] at hb2
          subst hb2
          have hsame : unseenAt seen1 = unseenAt seen := by
            funext j
            rw [hu1]
            by_cases e : j = kid.val
            · subst e; simp [hbk]
            · simp [e]
          simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
          rw [hbk] at hl1
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hl1
          refine ⟨prior.step insert,⟨hwk1, by rw [hsame]; exact hseen, by rw [hsame, hl1]; exact hent,
            by rw [hsame]; exact hidS, ⟨pre0 ++ [(t, k + 1)], ?_, ?_, ?_, ?_, ?_, ?_⟩,
            fun _ => by rw [hsame]; exact hib, fun h => absurd h (by simp)⟩, ?_⟩
          · rw [hP]; simp
          · rw [hNs]; simp
          · right; rw [← hhead]; cases pre0 <;> simp
          · exact bchain_set hB
          · intro f hf
            rw [hsame]
            rw [List.mem_append, List.mem_singleton] at hf
            rcases hf with hf | rfl
            · exact hfr f (by simp [hf])
            · refine ⟨htS, by simp; omega, ?_⟩
              intro k' hk' j hj
              by_cases e : k' = k
              · subst e; rw [hkid] at hj; cases hj; rw [← hsame]; exact hkid1
              · exact htkids k' (by simp at hk'; omega) j hj
          · intro j hj hnot
            rw [hsame] at hj ⊢
            exact hcl j hj (fun f hf => by
              rw [List.mem_append, List.mem_singleton] at hf
              rcases hf with hf | rfl
              · exact hnot f (by simp [hf])
              · exact hnot (t, k + 1) (by simp))
          · have hm2 : belowMeasure heap (seen1, P, N.set i i2, true) =
                wsum (fun _ => 1) (unseenAt seen) heap.cells.val.length *
                  (kidsSum heap heap.cells.val.length + 2) + (pre0.length + 1) + restOf heap pre0 +
                  ((kidsAt heap t).length - (k + 1)) := by
              unfold belowMeasure
              simp only [hsame]
              rw [framesOf_eq (show P.val.map (·.val) = pre0.map (·.1) ++ [t] by rw [hP]; simp) hNs,
                restOf_snoc, hPl]
              simp only
              omega
            rw [hm2, hmeas0]
            omega
      · have hk_eq : k = (kidsAt heap t).length := by
          have : ¬ kx.val < cnt.val := fun h => hlt (by scalar_tac)
          omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨P3, hP3, hP3v⟩ := spec_imp_exists
          (alloc.vec.Vec.resize_spec core.clone.CloneUsize P i 0#usize (by rfl))
        rw [hP3, bind_ok]
        obtain ⟨N3, hN3, hN3v⟩ := spec_imp_exists
          (alloc.vec.Vec.resize_spec core.clone.CloneUsize N i 0#usize (by rfl))
        rw [hN3, bind_ok, spec_ok]
        rw [cellResize_take _ _ _ (by omega), hi'] at hP3v hN3v
        have hP3m : P3.val.map (·.val) = pre0.map (·.1) := by
          rw [hP3v]; simpa using take_last_map (show P.val.map (·.val) = pre0.map (·.1) ++ [t] by
            rw [hP]; simp)
        have hN3m : N3.val.map (·.val) = pre0.map (·.2) := by
          rw [hN3v]; simpa using take_last_map (show N.val.map (·.val) = pre0.map (·.2) ++ [k] by
            rw [hN]; simp)
        have hgt : ∀ f ∈ pre0, t < f.1 := by
          intro f hf
          have hpw' : (pre0.map (·.1) ++ [t]).Pairwise (fun x y => y < x) := by simpa using hpw
          exact (List.pairwise_append.mp hpw').2.2 f.1 (List.mem_map_of_mem hf) t (by simp)
        refine ⟨prior,⟨hwk, hseen, hent, hidS, ⟨pre0, hP3m, hN3m, ?_, bchain_init hB,
          fun f hf => hfr f (by simp [hf]), ?_⟩, fun _ => hib, fun h => absurd h (by simp)⟩, ?_⟩
        · rcases List.eq_nil_or_concat pre0 with rfl | ⟨pre2, f, hpre⟩
          · exact Or.inl rfl
          · rw [List.concat_eq_append] at hpre
            subst hpre
            right; rw [← hhead]; cases pre2 <;> simp
        · intro j hj hnot k' hk'
          by_cases e : j = t
          · subst e
            obtain ⟨m, hm, hmj⟩ := List.getElem_of_mem hk'
            exact htkids m (by omega) k' (by rw [List.getElem?_eq_getElem hm, hmj])
          · exact hcl j hj (fun f hf => by
              rw [List.mem_append, List.mem_singleton] at hf
              rcases hf with hf | rfl
              · exact hnot f hf
              · exact Ne.symm e) k' hk'
        · have hP3l : P3.val.length = pre0.length := by
            have := congrArg List.length hP3m; simpa using this
          have hm3 : belowMeasure heap (seen, P3, N3, true) =
              wsum (fun _ => 1) (unseenAt seen) heap.cells.val.length *
                (kidsSum heap heap.cells.val.length + 2) + pre0.length + restOf heap pre0 := by
            unfold belowMeasure framesOf
            simp only
            rw [hP3m, hN3m, zip_map_fst_snd, hP3l]
          rw [hm3, hmeas0, hk_eq, Nat.sub_self]
          omega
  · exact ⟨inserts,hinv⟩

end Loop

/-- `all_below`: whether every `Instance` cell that the cell reaches has a key that the root
begins (`AllBelow`), for a cell that stands for something. The room of the walk is the cell count;
each cell up to the cell needs only that its kids fit (`KidsFit`). -/
theorem all_below_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) (id root : Usize) (hs : Stands nodes heap id.val) {R : Key}
    (hR : PathRep heap root.val R)
    (hroomK : KidsFit heap (id.val + 1) 0) :
    eval.query.canon.all_below heap id root ⦃ b => BelowRun heap id root R b ∧ (b = true ↔ AllBelow heap R id.val) ⦄ := by
  unfold eval.query.canon.all_below
  refine spec_bind (QueryWorld.with_call (Encode.path_segments_spec heap hw root R hR)) ?_
  rintro pre ⟨segments,hpre, -⟩
  obtain ⟨seen, hseen, hse, hwk⟩ := spec_imp_exists new_spec
  rw [hseen, bind_ok]
  have hid : id.val < heap.cells.val.length := stands_lt hs
  have hcap : heap.cells.val.length ≤ Usize.max := heap.cells.property
  refine spec_bind (QueryWorld.with_call (insert_spec' seen (id, 0#usize, 0#usize) 0#usize hwk
    (fun _ => by rw [hse]; simp; omega))) ?_
  rintro ⟨b0, seen1⟩ ⟨insert,hins, hwk1⟩
  obtain ⟨-, hu1, hl1⟩ := seen_insert hins
  simp only at hu1 hl1
  simp only [uncurry_apply_pair]
  have hun : unseenAt seen = fun _ => true := by
    funext j
    simp [unseenAt, keyGet_eq, hse]
  rw [hun] at hl1
  simp only [↓reduceIte, hse, List.length_nil, Nat.zero_add] at hl1
  have hfun : unseenAt seen1 = fun j => decide (j ≠ id.val) := by
    funext j; rw [hu1, hun]; simp
  refine spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) id
    (by simp [alloc.vec.Vec.new]; scalar_tac)) ?_
  intro P hP
  refine spec_bind (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) 0#usize
    (by simp [alloc.vec.Vec.new]; scalar_tac)) ?_
  intro N hN
  obtain ⟨c, hc⟩ : ∃ c, heap.cells.val[id.val]? = some c := ⟨_, List.getElem?_eq_getElem hid⟩
  rw [vec_index_ok hc, bind_ok]
  have hws := wsum_drop (f := fun _ => 1) (p := fun _ => true) (p' := unseenAt seen1)
    (fun j hj => by rw [hfun]; simp [hj]) rfl (by rw [hfun]; simp) _ hid
  rw [wsum_one] at hws
  have hinv : ∀ ok1 : Bool, (ok1 = true ↔ InstBelow heap R id.val) →
      BelowInv heap R id.val (seen1, P, N, ok1) := by
    intro ok1 hok1
    refine ⟨hwk1, ?_, by simp only; omega, by simp only; rw [hfun]; simp,
      ⟨[(id.val, 0)], by simp [hP, alloc.vec.Vec.new], by simp [hN, alloc.vec.Vec.new],
        Or.inr rfl, trivial, ?_, ?_⟩, ?_, ?_⟩
    · intro j hj
      rw [hfun] at hj
      have : j = id.val := by simpa using hj
      subst this
      exact ⟨hid, .refl _⟩
    · intro f hf
      rw [List.mem_singleton] at hf
      subst hf
      exact ⟨by rw [hfun]; simp, by simp, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    · intro j hj hnot
      rw [hfun] at hj
      have : j = id.val := by simpa using hj
      exact absurd this.symm (hnot (id.val, 0) (by simp))
    · intro h j hj
      rw [hfun] at hj
      have : j = id.val := by simpa using hj
      subst this
      exact hok1.mp h
    · intro h hall
      simp only at h
      have := hok1.mpr (hall _ (.refl _))
      rw [h] at this
      cases this
  refine spec_bind (Pₘ := fun ok1 => ok1 = true ↔ InstBelow heap R id.val) ?_ ?_
  · cases c
    case Instance d p sp =>
      obtain ⟨kk, hpk⟩ := stands_instance hs hc
      dsimp only
      refine spec_bind (Encode.path_segments_spec heap hw p kk hpk) ?_
      intro v hv
      refine spec_mono (starts_with_spec (pre := alloc.vec.Vec.deref pre)
        (segs := alloc.vec.Vec.deref v) (by simpa [alloc.vec.Vec.deref] using hpre)
        (by simpa [alloc.vec.Vec.deref] using hv.1)) ?_
      intro b hb
      rw [hb, decide_eq_true_iff, instBelow_inst hc hpk]
    all_goals
      dsimp only
      exact (spec_ok _).mpr (iff_of_true rfl (instBelow_not hc (by simp [cellKind])))
  intro ok1 hok1
  refine spec_mono (all_below_loop_spec hw hs pre hpre hroomK seen1 P N ok1
    (.step .refl insert) (hinv ok1 hok1)) ?_
  rintro b ⟨run,result⟩
  exact ⟨⟨pre,seen,b0,seen1,P,N,ok1,segments,hseen,insert,
    by simp [hP,alloc.vec.Vec.new],by simp [hN,alloc.vec.Vec.new],run⟩,result⟩

/-! ## `AllBelow` and `oP (Below R R)`

`AllBelow` asks only for the keys. `oV` asks also that every table is `Distinct`, which
`all_below` does not check: a place below the root is all below (`allBelow_of_oP`), and the
converse holds for a place whose tables are distinct (`oP (fun _ => True) π`, `oP_iff_allBelow`). -/

section Bridge

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem allBelow_cell {R : Key} {i : Nat} {c : eval.heap.Cell}
    (hc : heap.cells.val[i]? = some c) :
    AllBelow heap R i ↔ InstBelow heap R i ∧ ∀ k ∈ cellKids heap c, AllBelow heap R k := by
  constructor
  · intro h
    exact ⟨h i (.refl _), fun k hk j hj => h j (.step hc hk hj)⟩
  · rintro ⟨h0, h1⟩ j hj
    cases hj with
    | refl => exact h0
    | step hc' hk hr =>
      cases Lists.cell_eq hc hc'
      exact h1 _ hk j hr

theorem allBelow_kids {R : Key} {i : Nat} {c : eval.heap.Cell}
    (hc : heap.cells.val[i]? = some c) (hn : cellKind c ≠ 3) :
    AllBelow heap R i ↔ ∀ k ∈ cellKids heap c, AllBelow heap R k := by
  rw [allBelow_cell hc]
  exact ⟨fun h => h.2, fun h => ⟨instBelow_not hc hn, h⟩⟩

/-- A cell of a key holds no instance. -/
theorem allBelow_path {R : Key} {p : Nat} {k : Key} (hp : PathRep heap p k) :
    AllBelow heap R p := by
  intro j hj
  cases hj with
  | refl =>
    obtain ⟨c, hc, hk⟩ := hp.kind
    exact instBelow_not hc (by rw [hk]; decide)
  | step hc hk _ =>
    cases hp with
    | nil h0 => cases Lists.cell_eq hc h0; simp [cellKids, cellParts] at hk
    | push h0 _ _ => cases Lists.cell_eq hc h0; simp [cellKids] at hk

/-- The values of a table laid out by its rows: the `Inst` cell of the instance of a row, or a
part of the key of a row. -/
theorem layout_cover {VS : List Nat} :
    ∀ (rs : List eval.heap.Row) (o : Nat), KeyedLayout heap o rs (VS.drop o) →
      ∀ x ∈ VS.drop o, ∃ r ∈ rs, heap.cells.val[x]? = some (.Inst r.instance) ∨
        x ∈ (VS.drop r.key_start.val).take r.key_len.val
  | [], o, hl, x, hx => by
    simp only [KeyedLayout] at hl
    rw [hl] at hx
    cases hx
  | r :: rs, o, hl, x, hx => by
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
      · exact ⟨r, List.mem_cons_self, Or.inl hv⟩
      · rw [← List.take_append_drop r.key_len.val vs', List.mem_append] at hx
        rcases hx with hx | hx
        · rw [← hd1, ← hst] at hx
          exact ⟨r, List.mem_cons_self, Or.inr hx⟩
        · rw [← hd2] at hx hl'
          obtain ⟨r', hr', h⟩ := layout_cover rs _ hl' x hx
          exact ⟨r', List.mem_cons_of_mem _ hr', h⟩

end Bridge

section Bridge

variable {nodes : List ir.program.Node} {heap : eval.heap.Heap}

theorem below_self (R k : Key) : Below R R k ↔ R <+: k := by simp [Below]

set_option hygiene false in
/-- The cases of the induction of `frame_allBelow` and `inst_allBelow` over the mutual `FrameRep`
(the recursors of the mutual types share their minor premises; the motives are those of the two
theorems). Not hygienic: it reads the `R`, `heap` and `hw` of the theorem. -/
local macro "allBelow_cases" : tactic => `(tactic| (
    case k_bool =>
      intro i b h
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, cellParts, List.not_mem_nil, false_imp_iff, imp_true_iff,
        iff_true] at e
      exact ⟨fun _ => e, fun _ _ => by simp [oV]⟩
    case k_num =>
      intro i x r q h _ _ _
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, cellParts, List.not_mem_nil, false_imp_iff, imp_true_iff,
        iff_true] at e
      exact ⟨fun _ => e, fun _ _ => by simp [oV]⟩
    case k_amt =>
      intro i x r m q n h _ _ _ _
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, cellParts, List.not_mem_nil, false_imp_iff, imp_true_iff,
        iff_true] at e
      exact ⟨fun _ => e, fun _ _ => by simp [oV]⟩
    case k_radical =>
      intro i id s d a D h hm hd c k r _ _ _
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, List.not_mem_nil, false_imp_iff, imp_true_iff,
        iff_true] at e
      exact ⟨fun _ => e, fun _ _ => by simp [oV]⟩
    case k_pair =>
      intro i id s d e a D h hm hd he c k r z t u _ _ _ _ _ _
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, List.not_mem_nil, false_imp_iff, imp_true_iff,
        iff_true] at e
      exact ⟨fun _ => e, fun _ _ => by simp [oV]⟩
    case k_text =>
      intro i s ps h _ _
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, cellParts, List.not_mem_nil, false_imp_iff, imp_true_iff,
        iff_true] at e
      exact ⟨fun _ => e, fun _ _ => by simp [oV]⟩
    case k_range =>
      intro i a b x y h _ _ ihx ihy
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at e
      simp only [oV_range]
      exact ⟨fun ⟨h1, h2⟩ => e.mpr ⟨ihx.1 h1, ihy.1 h2⟩,
        fun ⟨h1, h2⟩ hab => ⟨ihx.2 h1 (e.mp hab).1, ihy.2 h2 (e.mp hab).2⟩⟩
    case k_list =>
      intro i s ts h _ _ ih
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, cellParts] at e
      simp only [oV]
      exact ⟨fun h1 => e.mpr (ih.1 h1), fun h1 hab => ih.2 h1 (e.mp hab)⟩
    case k_inst =>
      intro i j I h _ ih
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at e
      simp only [oV_inst]
      exact ⟨fun h1 => e.mpr (ih.1 h1), fun h1 hab => ih.2 h1 (e.mp hab)⟩
    case k_keyed =>
      intro i s v rl h _ _ hr ih
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, cellParts, List.mem_append, List.mem_map] at e
      have hl : KeyedLayout heap 0 (spanOf heap.rows.val s) (spanIds heap v) := hw.inv.valid i _ h
      have hcov := layout_cover (VS := spanIds heap v) _ 0 (by simpa using hl)
      simp only [List.drop_zero] at hcov
      simp only [oV]
      constructor
      · rintro ⟨h1, -⟩
        obtain ⟨hri, hrk⟩ := ih.1 h1
        refine e.mpr fun k hk => ?_
        rcases hk with ⟨r, hr, rfl⟩ | hk
        · exact hri r hr
        · obtain ⟨r, hr, hx | hx⟩ := hcov k hk
          · rw [allBelow_kids hx (by simp [cellKind])]
            simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq]
            exact hri r hr
          · exact hrk r hr k hx
      · rintro ⟨h1, hd⟩ hab
        have hk := e.mp hab
        refine ⟨ih.2 h1 (fun r hr => hk _ (Or.inl ⟨r, hr, rfl⟩)) (fun r _ x hx => hk x (Or.inr ?_)),
          hd⟩
        exact (List.drop_subset _ _) ((List.take_subset _ _) hx)
    case k_ready =>
      intro i v x h _ ih
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at e
      simp only [oT_ready]
      exact ⟨fun h1 => e.mpr (ih.1 h1), fun h1 hab => ih.2 h1 (e.mp hab)⟩
    case k_pending =>
      intro i e' f x Φ h _ _ ih
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at e
      simp only [oT_pending]
      exact ⟨fun h1 => e.mpr (ih.1 h1), fun h1 hab => ih.2 h1 (e.mp hab)⟩
    case k_mk =>
      intro i d p s dl k al h _ hp _ _ ih
      have e := allBelow_cell (R := R) h
      simp only [cellKids, cellParts, List.mem_cons, List.mem_map, forall_eq_or_imp,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at e
      have hib : InstBelow heap R i ↔ R <+: k := by
        constructor
        · intro hb
          exact hb _ _ _ h k hp
        · intro hk d' p' s' hc' k' hk'
          rw [h] at hc'
          cases hc'
          rw [← Lists.pathFun hp _ hk']
          exact hk
      have hpa : AllBelow heap R p.val := allBelow_path hp
      simp only [oI_mk, below_self]
      rw [e, hib]
      have hargs : oArgs (Below R R) al ↔ ∀ a ∈ al, oT (Below R R) a.2 := oArgs_iff _ al
      have hargsT : oArgs (fun _ => True) al ↔ ∀ a ∈ al, oT (fun _ => True) a.2 := oArgs_iff _ al
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, hpa, ih.1 (hargs.mpr h2)⟩
      · rintro ⟨-, h2⟩ ⟨h1, -, h3⟩
        exact ⟨h1, hargs.mp (ih.2 (hargsT.mpr h2) h3)⟩
    case k_root =>
      intro i j o I ol h _ _ ihj
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at e
      simp only [oF, oBs, and_true]
      exact ⟨fun h1 => e.mpr (ihj.1 h1), fun h1 hab => ihj.2 h1 (e.mp hab)⟩
    case k_cons =>
      intro i j p o b I bl ol t n e' h _ _ _ _ _ _ ihj iht ihp
      have e := allBelow_kids (R := R) h (by simp [cellKind])
      simp only [cellKids, cellParts, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at e
      simp only [oF, oBs] at ihp ⊢
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact e.mpr ⟨ihj.1 h1, iht.1 h2, ihp.1 ⟨h1, h3⟩⟩
      · rintro ⟨h1, h2, h3⟩ hab
        obtain ⟨a1, a2, a3⟩ := e.mp hab
        have hI := ihj.2 h1 a1
        exact ⟨hI, iht.2 h2 a2, (ihp.2 ⟨h1, h3⟩ a3).2⟩
    case k_argsNil =>
      refine ⟨fun _ a ha => ?_, fun _ _ => by simp [oArgs]⟩
      cases ha
    case k_argsCons =>
      intro a xs l t rest _ _ _ iht ihr
      simp only [oArgs, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2⟩ => ⟨iht.1 h1, ihr.1 h2⟩,
        fun ⟨h1, h2⟩ ⟨a1, a2⟩ => ⟨iht.2 h1 a1, ihr.2 h2 a2⟩⟩
    case k_rowsNil =>
      intro vs
      refine ⟨fun _ => ⟨fun r hr => ?_, fun r hr => ?_⟩, fun _ _ _ => by simp [oRows]⟩
      · cases hr
      · cases hr
    case k_rowsCons =>
      intro vs r xs I ks rest _ _ _ _ ihi ihk ihr
      simp only [oRows, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        obtain ⟨a1, a2⟩ := ihr.1 h3
        exact ⟨⟨ihi.1 h1, a1⟩, ⟨ihk.1 h2, a2⟩⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
        exact ⟨⟨ihi.2 h1 b1, ihk.2 h2 c1⟩, ihr.2 h3 b2 c2⟩
    case k_thNil =>
      refine ⟨fun _ x hx => ?_, fun _ _ => by simp [oTs]⟩
      cases hx
    case k_thCons =>
      intro a b l1 l2 _ _ ih1 ih2
      simp only [oTs, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2⟩ => ⟨ih1.1 h1, ih2.1 h2⟩,
        fun ⟨h1, h2⟩ ⟨a1, a2⟩ => ⟨ih1.2 h1 a1, ih2.2 h2 a2⟩⟩
    case k_vNil =>
      refine ⟨fun _ x hx => ?_, fun _ _ => by simp [oVs]⟩
      cases hx
    case k_vCons =>
      intro a b l1 l2 _ _ ih1 ih2
      simp only [oVs, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨h1, h2⟩ => ⟨ih1.1 h1, ih2.1 h2⟩,
        fun ⟨h1, h2⟩ ⟨a1, a2⟩ => ⟨ih1.2 h1 a1, ih2.2 h2 a2⟩⟩))

/-- A frame below the root is all below, and a frame whose tables are distinct is below the root
when it is all below. -/
theorem frame_allBelow (hw : WfHeap nodes heap) (R : Key) {i : Nat} {Φ : Frame}
    (h : FrameRep nodes heap i Φ) :
    (oF (Below R R) Φ → AllBelow heap R i) ∧
      (oF (fun _ => True) Φ → AllBelow heap R i → oF (Below R R) Φ) := by
  refine FrameRep.rec
    (motive_1 := fun i x _ => (oV (Below R R) x → AllBelow heap R i) ∧
      (oV (fun _ => True) x → AllBelow heap R i → oV (Below R R) x))
    (motive_2 := fun i x _ => (oT (Below R R) x → AllBelow heap R i) ∧
      (oT (fun _ => True) x → AllBelow heap R i → oT (Below R R) x))
    (motive_3 := fun i x _ => (oI (Below R R) x → AllBelow heap R i) ∧
      (oI (fun _ => True) x → AllBelow heap R i → oI (Below R R) x))
    (motive_4 := fun i x _ => (oF (Below R R) x → AllBelow heap R i) ∧
      (oF (fun _ => True) x → AllBelow heap R i → oF (Below R R) x))
    (motive_5 := fun xs al _ => (oArgs (Below R R) al → ∀ a ∈ xs, AllBelow heap R a.thunk.val) ∧
      (oArgs (fun _ => True) al → (∀ a ∈ xs, AllBelow heap R a.thunk.val) →
        oArgs (Below R R) al))
    (motive_6 := fun vs rs rl _ => (oRows (Below R R) rl →
        (∀ r ∈ rs, AllBelow heap R r.instance.val) ∧
        ∀ r ∈ rs, ∀ x ∈ (vs.drop r.key_start.val).take r.key_len.val, AllBelow heap R x) ∧
      (oRows (fun _ => True) rl → (∀ r ∈ rs, AllBelow heap R r.instance.val) →
        (∀ r ∈ rs, ∀ x ∈ (vs.drop r.key_start.val).take r.key_len.val, AllBelow heap R x) →
        oRows (Below R R) rl))
    (motive_7 := fun a b _ => (oTs (Below R R) b → ∀ x ∈ a, AllBelow heap R x) ∧
      (oTs (fun _ => True) b → (∀ x ∈ a, AllBelow heap R x) → oTs (Below R R) b))
    (motive_8 := fun a b _ => (oVs (Below R R) b → ∀ x ∈ a, AllBelow heap R x) ∧
      (oVs (fun _ => True) b → (∀ x ∈ a, AllBelow heap R x) → oVs (Below R R) b))
    ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
    ?k_vCons h
  allBelow_cases

/-- **An instance below the root is all below** (the instance case of `frame_allBelow`), and an
instance whose tables are distinct is below the root when it is all below. -/
theorem inst_allBelow (hw : WfHeap nodes heap) (R : Key) {i : Nat} {I : Instance}
    (h : InstanceRep nodes heap i I) :
    (oI (Below R R) I → AllBelow heap R i) ∧
      (oI (fun _ => True) I → AllBelow heap R i → oI (Below R R) I) := by
  refine InstanceRep.rec
    (motive_1 := fun i x _ => (oV (Below R R) x → AllBelow heap R i) ∧
      (oV (fun _ => True) x → AllBelow heap R i → oV (Below R R) x))
    (motive_2 := fun i x _ => (oT (Below R R) x → AllBelow heap R i) ∧
      (oT (fun _ => True) x → AllBelow heap R i → oT (Below R R) x))
    (motive_3 := fun i x _ => (oI (Below R R) x → AllBelow heap R i) ∧
      (oI (fun _ => True) x → AllBelow heap R i → oI (Below R R) x))
    (motive_4 := fun i x _ => (oF (Below R R) x → AllBelow heap R i) ∧
      (oF (fun _ => True) x → AllBelow heap R i → oF (Below R R) x))
    (motive_5 := fun xs al _ => (oArgs (Below R R) al → ∀ a ∈ xs, AllBelow heap R a.thunk.val) ∧
      (oArgs (fun _ => True) al → (∀ a ∈ xs, AllBelow heap R a.thunk.val) →
        oArgs (Below R R) al))
    (motive_6 := fun vs rs rl _ => (oRows (Below R R) rl →
        (∀ r ∈ rs, AllBelow heap R r.instance.val) ∧
        ∀ r ∈ rs, ∀ x ∈ (vs.drop r.key_start.val).take r.key_len.val, AllBelow heap R x) ∧
      (oRows (fun _ => True) rl → (∀ r ∈ rs, AllBelow heap R r.instance.val) →
        (∀ r ∈ rs, ∀ x ∈ (vs.drop r.key_start.val).take r.key_len.val, AllBelow heap R x) →
        oRows (Below R R) rl))
    (motive_7 := fun a b _ => (oTs (Below R R) b → ∀ x ∈ a, AllBelow heap R x) ∧
      (oTs (fun _ => True) b → (∀ x ∈ a, AllBelow heap R x) → oTs (Below R R) b))
    (motive_8 := fun a b _ => (oVs (Below R R) b → ∀ x ∈ a, AllBelow heap R x) ∧
      (oVs (fun _ => True) b → (∀ x ∈ a, AllBelow heap R x) → oVs (Below R R) b))
    ?k_bool ?k_num ?k_amt ?k_radical ?k_pair ?k_text ?k_range ?k_list ?k_inst ?k_keyed ?k_ready ?k_pending ?k_mk
    ?k_root ?k_cons ?k_argsNil ?k_argsCons ?k_rowsNil ?k_rowsCons ?k_thNil ?k_thCons ?k_vNil
    ?k_vCons h
  allBelow_cases

/-- A place below the root is all below: the premise of `world_rename` passes the check. -/
theorem allBelow_of_oP (hw : WfHeap nodes heap) {R : Key} {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (h : oP (Below R R) π) : AllBelow heap R p.frame.val :=
  (frame_allBelow hw R hp.1).1 h

/-- For a place whose tables are distinct (`oP (fun _ => True) π`), all below is below the
root. -/
theorem oP_iff_allBelow (hw : WfHeap nodes heap) {R : Key} {p : eval.outcome.Place} {π : Place}
    (hp : PlaceRep nodes heap p π) (hd : oP (fun _ => True) π) :
    AllBelow heap R p.frame.val ↔ oP (Below R R) π :=
  ⟨(frame_allBelow hw R hp.1).2 hd, (frame_allBelow hw R hp.1).1⟩

end Bridge

end Lemma.Link.QueryCanon
