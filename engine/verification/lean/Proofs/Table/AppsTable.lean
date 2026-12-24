module
public import Proofs.Table.AppsWalk
public import Proofs.Table.BuildRows
public import Proofs.Table.UnitCounts
public import Proofs.Encode.IntakeBounds
public import Proofs.CommonRust

/-! The table of applications (`application_table` of `eval/context.rs`): the walks from the roots of
each definition, in the order of `defRoots`, give the table that `ApplicationsRep` says
(`application_table_spec`), and `Prepared::make` gives the tables that `TablesRep` says
(`prepared_make_spec`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.Encode

/-! ## The roots of a definition -/

/-- The number of the rows of the tables before the position `t`. -/
def rowsBefore (D : ir.program.Definition) (t : Nat) : Nat :=
  ((D.tables.val.take t).map fun T => T.rows.val.length).sum

theorem flatMap_getElem? {α β : Type} (l : List α) (f : α → List β) {t r : Nat} {a : α}
    (ha : l[t]? = some a) (hr : r < (f a).length) :
    (l.flatMap f)[((l.take t).map fun x => (f x).length).sum + r]? = (f a)[r]? := by
  induction l generalizing t with
  | nil => simp at ha
  | cons x xs ih =>
    cases t with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      simp [List.flatMap_cons, List.getElem?_append_left hr]
    | succ t =>
      simp only [List.getElem?_cons_succ] at ha
      rw [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact ih ha

theorem defRoots_member (D : ir.program.Definition) {i : Nat} {m : ir.program.Member}
    (hm : D.members.val[i]? = some m) : (defRoots D)[i]? = some (some m.label, m.expr) := by
  have hi := (List.getElem?_eq_some_iff.mp hm).1
  unfold defRoots
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hm]

theorem defRoots_row (D : ir.program.Definition) {t r : Nat} {T : ir.program.Table}
    {row : ir.program.UnitRow} (hT : D.tables.val[t]? = some T) (hrow : T.rows.val[r]? = some row) :
    (defRoots D)[D.members.val.length + rowsBefore D t + r]? = some (none, row.size) := by
  have hr := (List.getElem?_eq_some_iff.mp hrow).1
  unfold defRoots
  rw [Nat.add_assoc, List.getElem?_append_right (by simp), List.length_map,
    Nat.add_sub_cancel_left]
  have := flatMap_getElem? D.tables.val (fun T => T.rows.val.map fun r => ((none : Option Usize), r.size)) hT
    (r := r) (by simpa using hr)
  simp only [List.length_map] at this
  rw [rowsBefore, this]
  simp [hrow]

theorem rowsBefore_succ (D : ir.program.Definition) {t : Nat} {T : ir.program.Table}
    (hT : D.tables.val[t]? = some T) : rowsBefore D (t + 1) = rowsBefore D t + T.rows.val.length := by
  unfold rowsBefore
  rw [List.take_add_one, hT]
  simp

theorem defRoots_length (D : ir.program.Definition) :
    (defRoots D).length = D.members.val.length + rowsBefore D D.tables.val.length := by
  unfold defRoots rowsBefore
  simp [List.length_flatMap]

/-! ## From a definition to the next -/

/-- `BInv` before any walk of the definition does not depend on its roots. -/
theorem binv_zero_roots {rp : ir.program.Program} {d base : Nat}
    {R R' : List (Option Usize × Usize)} {S : eval.context.ApplicationSearch}
    (h : BInv rp d R 0 base S) : BInv rp d R' 0 base S := by
  obtain ⟨⟨hw, hl, hsl, hfin, hgt, hc, hpart⟩, hcnt, hlen, hle, hiff, htop, hok, hnames⟩ := h
  refine ⟨⟨hw, hl, hsl, hfin, hgt, hc, fun n => ?_⟩, hcnt, hlen, hle, fun e => ?_, htop, hok,
    by simpa using hnames⟩
  · have := hpart n
    unfold KeyPartial at this ⊢
    split
    · next k' hk =>
      rw [hk] at this
      obtain ⟨-, i, -, -, hi, -⟩ := this
      omega
    · next hk => rw [hk] at this; exact this
  · rw [hiff e]
    simp [Reached]

/-- The number of the nodes that the roots of each of the first `d` definitions reach, summed. -/
noncomputable def prefixCount (rp : ir.program.Program) (d : Nat) : Nat :=
  ((rp.definitions.val.take d).map fun D => reachedCount rp.exprs.nodes.val (defRoots D)).sum

theorem prefixCount_succ {rp : ir.program.Program} {d : Nat} {D : ir.program.Definition}
    (hD : rp.definitions.val[d]? = some D) :
    prefixCount rp (d + 1) = prefixCount rp d + reachedCount rp.exprs.nodes.val (defRoots D) := by
  unfold prefixCount
  rw [List.take_add_one, hD]
  simp

theorem prefixCount_mono (rp : ir.program.Program) {d n : Nat} (h : d ≤ n) :
    prefixCount rp d ≤ prefixCount rp n := by
  unfold prefixCount
  rw [← Nat.add_sub_cancel' h, List.take_add, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- After the walks from all the roots of the definition `d`, the search is before the walks of
the definition `d + 1`. -/
theorem binv_next {rp : ir.program.Program} {d : Nat} {D : ir.program.Definition}
    {S : eval.context.ApplicationSearch} (hD : rp.definitions.val[d]? = some D)
    (h : BInv rp d (defRoots D) (defRoots D).length (prefixCount rp d) S) :
    BInv rp (d + 1) [] 0 (prefixCount rp (d + 1)) S := by
  obtain ⟨⟨hw, hl, hsl, hfin, hgt, hc, hpart⟩, hcnt, hlen, hle, hiff, htop, hok, hnames⟩ := h
  have hC : stampW S.seen.val (d + 1) (fun _ => 1) ≤ reachedCount rp.exprs.nodes.val (defRoots D) :=
    stampW_le_count hlen fun e he => by
      obtain ⟨r, hr, hre⟩ := (hiff e).mp he
      exact ⟨r, List.mem_of_mem_take hr, hre⟩
  have hz : stampW S.seen.val (d + 1 + 1) (fun _ => 1) = 0 :=
    stampW_zero _ _ _ fun e x hx => by have := hle e x hx; omega
  have hns : ∀ e, ¬ Stamped S.seen.val (d + 1 + 1) e := by
    intro e he
    unfold Stamped at he
    cases hx : S.seen.val[e]? with
    | none => rw [hx] at he; simp at he
    | some x => rw [hx] at he; simp at he; have := hle e x hx; omega
  refine ⟨⟨hw, hl, hsl, fun a n c ha => ?_, fun a n c ha => hgt a n c (by omega),
    fun n c hc0 => hgt _ n c (by omega), fun n => ?_⟩, ?_, hlen,
    fun e x hx => by have := hle e x hx; omega, fun e => ?_, htop, hok,
    fun a D' ha hD' => ?_, ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
    · exact hfin a n c ha
    · have hp := hpart n
      unfold KeyFinal
      unfold KeyPartial at hp
      by_cases hc0 : c = 0
      · subst hc0
        split
        · next k hk =>
          rw [hk] at hp
          obtain ⟨ap, i, r, ha', hi, hr, ho, hf, hne⟩ := hp
          exact ⟨rfl, D, ap, i, r, hD, ha', hr, ho, hf, hne⟩
        · next hk =>
          rw [hk] at hp
          intro _ D' hD' r hr e hae
          rw [hD] at hD'
          cases hD'
          have hst := (hiff e).mpr ⟨r, by rw [List.take_length]; exact hr, hae.1⟩
          exact hp e hst hae.2
      · rw [hc n c hc0]
        intro h0
        exact absurd h0 hc0
  · unfold KeyPartial
    rw [hgt _ n 0 (by omega)]
    intro e he
    exact absurd he (hns e)
  · rw [hz, prefixCount_succ hD]
    omega
  · simp only [List.take_zero, Reached, List.not_mem_nil, false_and, exists_const, iff_false]
    exact hns e
  · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
    · exact hnames.1 a D' ha hD'
    · obtain rfl : D = D' := Option.some.inj (hD.symm.trans hD')
      simpa using hnames.2
  · exact entryNames_nil fun n c => hgt _ n c (Nat.lt_succ_self _)

/-! ## The loops of the search -/

/-- The search keeps one stack, of the parts of the nodes that a definition reaches, and one entry for
each application. -/
def SearchRoom (rp : ir.program.Program) : Prop :=
  ∀ d D, rp.definitions.val[d]? = some D →
    1 + reachedParts rp.exprs.nodes.val (defRoots D) ≤ Usize.max ∧
      prefixCount rp d + reachedCount rp.exprs.nodes.val (defRoots D) + 2 ≤ Usize.max

def SearchOk (rp : ir.program.Program) : Prop :=
  SearchRoom rp ∧ WfExprs rp.exprs.nodes.val ∧
  (∀ D ∈ rp.definitions.val, ∀ r ∈ defRoots D, r.2.val < rp.exprs.nodes.val.length)

/-- The walk needs the order of operands, including after size nodes
have been appended. It never consults the expression hash slots. -/
def DiscoveryReady (rp : ir.program.Program) : Prop :=
  SearchRoom rp ∧ PartsBelow rp.exprs.nodes.val ∧
  (∀ D ∈ rp.definitions.val, ∀ r ∈ defRoots D, r.2.val < rp.exprs.nodes.val.length)

theorem SearchOk.ready {rp : ir.program.Program} (h : SearchOk rp) : DiscoveryReady rp :=
  ⟨h.1,Encode.partsBelow_of_wf h.2.1,h.2.2⟩

open PlanRoom eval.context

def SearchFits (rp : ir.program.Program) : Prop :=
  ∀ d D, rp.definitions.val[d]? = some D →
    WalkFits rp.exprs.nodes.val (defRoots D) (prefixCount rp d)

/-- The walk from the root `k` of the definition `d`. -/
theorem walk_root_spec (rp : ir.program.Program) (hok : DiscoveryReady rp) {d k : Nat}
    {D : ir.program.Definition} (hD : rp.definitions.val[d]? = some D) {owner : Option Usize}
    {ρ : Usize} (hR : (defRoots D)[k]? = some (owner, ρ)) (du : Usize) (hdu : du.val = d)
    (S : eval.context.ApplicationSearch) (hB : BInv rp d (defRoots D) k (prefixCount rp d) S) :
    eval.context.ApplicationSearch.walk directSearch S (alloc.vec.Vec.deref rp.exprs.nodes) du owner ρ ()
      ⦃ p => p.1 = .Ok () ∧ SearchReplay (WalkFits rp.exprs.nodes.val (defRoots D) (prefixCount rp d))
        p.2.1 (rootCall S (alloc.vec.Vec.deref rp.exprs.nodes) du owner ρ) ∧
        BInv rp d (defRoots D) (k + 1) (prefixCount rp d) p.2.1 ⦄ := by
  obtain ⟨hroom, hwf, hroots⟩ := hok
  have hDm : D ∈ rp.definitions.val := List.mem_of_getElem? hD
  have hdl : d < rp.definitions.val.length := (List.getElem?_eq_some_iff.mp hD).1
  have hd : d < Usize.max := hdl.trans_le rp.definitions.property
  obtain ⟨stackRoom, tableRoom⟩ := hroom d D hD
  refine walk_spec rp S _ (Lemma.Proofs.deref_val _) du hdu hR (hroots D hDm _ (List.mem_of_getElem? hR))
    hwf (prefixCount rp d) hd stackRoom tableRoom (fun e n he hn j hj => ?_) hB
  have hlt := hwf e n hn j hj
  have := (List.getElem?_eq_some_iff.mp hn).1
  omega

def membersCall (rp : ir.program.Program) (du : Usize) (D : ir.program.Definition)
    (s : ApplicationSearch) (pos : Usize) : SearchCall :=
  fun host state => ApplicationSearch.discover_members_loop (SearchBuffer.Blanket host)
    s (alloc.vec.Vec.deref rp.exprs.nodes) du D state pos

theorem members_loop_spec (rp : ir.program.Program) (hok : DiscoveryReady rp) {d : Nat}
    {D : ir.program.Definition} (hD : rp.definitions.val[d]? = some D) (du : Usize)
    (hdu : du.val = d) (S : eval.context.ApplicationSearch) (i : Usize)
    (hi : i.val ≤ D.members.val.length) (hB : BInv rp d (defRoots D) i.val (prefixCount rp d) S) :
    eval.context.ApplicationSearch.discover_members_loop directSearch S
      (alloc.vec.Vec.deref rp.exprs.nodes) du D () i ⦃ p => p.1 = .Ok () ∧
      SearchReplay (WalkFits rp.exprs.nodes.val (defRoots D) (prefixCount rp d)) p.2.1
        (membersCall rp du D S i) ∧
      BInv rp d (defRoots D) D.members.val.length (prefixCount rp d) p.2.1 ⦄ := by
  unfold eval.context.ApplicationSearch.discover_members_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.context.ApplicationSearch × Lemma.plan.occurrences.Direct × Usize => D.members.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ D.members.val.length ∧ BInv rp d (defRoots D) q.2.2.val (prefixCount rp d) q.1 ∧
      ∀ out, SearchReplay (WalkFits rp.exprs.nodes.val (defRoots D) (prefixCount rp d)) out
        (membersCall rp du D q.1 q.2.2) →
        SearchReplay (WalkFits rp.exprs.nodes.val (defRoots D) (prefixCount rp d)) out
          (membersCall rp du D S i))
  · rintro ⟨S, ⟨⟩, i⟩ ⟨hi, hB, pre⟩
    dsimp only at hi hB ⊢
    unfold eval.context.ApplicationSearch.discover_members_loop.body
    by_cases hlt : i < alloc.vec.Vec.len D.members
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < D.members.val.length := by scalar_tac
      obtain ⟨m, hm⟩ : ∃ m, D.members.val[i.val]? = some m :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hm, bind_ok]
      obtain ⟨⟨_,S1,⟨⟩⟩,step1,rfl,paid,hB1⟩ := spec_imp_exists (walk_root_spec rp hok hD (defRoots_member D hm) du hdu S hB)
      rw [step1, bind_ok]
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      rw [hi2, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, by rw [hi2v']; exact hB1,?_⟩, by omega⟩
      intro out tail
      apply pre
      refine paid.prepend tail ?_ ?_
      · intro M host state next run
        unfold rootCall at run
        unfold membersCall ApplicationSearch.discover_members_loop
        rw [loop.eq_def]
        simp only [ApplicationSearch.discover_members_loop.body,vec_index_ok hm,hlt,ite_true,bind_ok,uncurry,
          run,core.result.Result.Insts.CoreOpsTry.branch,hi2]
      · intro M host state next reason partialState run
        unfold rootCall at run
        unfold membersCall ApplicationSearch.discover_members_loop
        rw [loop.eq_def]
        simp only [ApplicationSearch.discover_members_loop.body,vec_index_ok hm,hlt,ite_true,bind_ok,uncurry,
          run,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = D.members.val.length := by scalar_tac
      rw [this] at hB
      refine ⟨trivial,pre _ (SearchReplay.done ?_),hB⟩
      intro M host state
      unfold membersCall ApplicationSearch.discover_members_loop
      rw [loop.eq_def]
      simp only [ApplicationSearch.discover_members_loop.body,hlt,ite_false,bind_ok]
  · exact ⟨hi, hB,fun _ h => h⟩

def rowsCall (rp : ir.program.Program) (du : Usize) (T : ir.program.Table)
    (s : ApplicationSearch) (pos : Usize) : SearchCall :=
  fun host state => ApplicationSearch.discover_rows_loop (SearchBuffer.Blanket host)
    s (alloc.vec.Vec.deref rp.exprs.nodes) du T state pos

theorem rows_loop_spec (rp : ir.program.Program) (hok : DiscoveryReady rp) {d t : Nat}
    {D : ir.program.Definition} (hD : rp.definitions.val[d]? = some D) {T : ir.program.Table}
    (hT : D.tables.val[t]? = some T) (du : Usize) (hdu : du.val = d)
    (S : eval.context.ApplicationSearch) (r : Usize) (hr : r.val ≤ T.rows.val.length)
    (hB : BInv rp d (defRoots D) (D.members.val.length + rowsBefore D t + r.val) (prefixCount rp d) S) :
    eval.context.ApplicationSearch.discover_rows_loop directSearch S
      (alloc.vec.Vec.deref rp.exprs.nodes) du T () r ⦃ p => p.1 = .Ok () ∧
      SearchReplay (WalkFits rp.exprs.nodes.val (defRoots D) (prefixCount rp d)) p.2.1
        (rowsCall rp du T S r) ∧
      BInv rp d (defRoots D) (D.members.val.length + rowsBefore D t + T.rows.val.length)
        (prefixCount rp d) p.2.1 ⦄ := by
  unfold eval.context.ApplicationSearch.discover_rows_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.context.ApplicationSearch × Lemma.plan.occurrences.Direct × Usize => T.rows.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ T.rows.val.length ∧
      BInv rp d (defRoots D) (D.members.val.length + rowsBefore D t + q.2.2.val)
        (prefixCount rp d) q.1 ∧
      ∀ out, SearchReplay (WalkFits rp.exprs.nodes.val (defRoots D) (prefixCount rp d)) out
        (rowsCall rp du T q.1 q.2.2) →
        SearchReplay (WalkFits rp.exprs.nodes.val (defRoots D) (prefixCount rp d)) out
          (rowsCall rp du T S r))
  · rintro ⟨S, ⟨⟩, r⟩ ⟨hr, hB, pre⟩
    dsimp only at hr hB ⊢
    unfold eval.context.ApplicationSearch.discover_rows_loop.body
    by_cases hlt : r < alloc.vec.Vec.len T.rows
    · simp only [hlt, ↓reduceIte]
      have hlt' : r.val < T.rows.val.length := by scalar_tac
      obtain ⟨row, hrow⟩ : ∃ row, T.rows.val[r.val]? = some row :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hrow, bind_ok]
      obtain ⟨⟨_,S1,⟨⟩⟩,step1,rfl,paid,hB1⟩ := spec_imp_exists (walk_root_spec rp hok hD (defRoots_row D hT hrow) du hdu S hB)
      rw [step1, bind_ok]
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨r2, hr2, hr2v⟩ := usize_add_ok (x := r) (y := 1#usize) (by simp; scalar_tac)
      have hr2v' : r2.val = r.val + 1 := by simpa using hr2v
      rw [hr2, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, by rw [hr2v', ← Nat.add_assoc]; exact hB1,?_⟩, by omega⟩
      intro out tail
      apply pre
      refine paid.prepend tail ?_ ?_
      · intro M host state next run
        unfold rootCall at run
        unfold rowsCall ApplicationSearch.discover_rows_loop
        rw [loop.eq_def]
        simp only [ApplicationSearch.discover_rows_loop.body,vec_index_ok hrow,hlt,ite_true,bind_ok,uncurry,
          run,core.result.Result.Insts.CoreOpsTry.branch,hr2]
      · intro M host state next reason partialState run
        unfold rootCall at run
        unfold rowsCall ApplicationSearch.discover_rows_loop
        rw [loop.eq_def]
        simp only [ApplicationSearch.discover_rows_loop.body,vec_index_ok hrow,hlt,ite_true,bind_ok,uncurry,
          run,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : r.val = T.rows.val.length := by scalar_tac
      rw [this] at hB
      refine ⟨trivial,pre _ (SearchReplay.done ?_),hB⟩
      intro M host state
      unfold rowsCall ApplicationSearch.discover_rows_loop
      rw [loop.eq_def]
      simp only [ApplicationSearch.discover_rows_loop.body,hlt,ite_false,bind_ok]
  · exact ⟨hr, hB,fun _ h => h⟩

def tablesCall (rp : ir.program.Program) (du : Usize) (D : ir.program.Definition)
    (s : ApplicationSearch) (pos : Usize) : SearchCall :=
  fun host state => ApplicationSearch.discover_tables_loop (SearchBuffer.Blanket host)
    s (alloc.vec.Vec.deref rp.exprs.nodes) du (alloc.vec.Vec.deref D.tables) state pos

theorem tables_loop_spec (rp : ir.program.Program) (hok : DiscoveryReady rp) {d : Nat}
    {D : ir.program.Definition} (hD : rp.definitions.val[d]? = some D) (du : Usize)
    (hdu : du.val = d) (S : eval.context.ApplicationSearch) (t : Usize)
    (ht : t.val ≤ D.tables.val.length)
    (hB : BInv rp d (defRoots D) (D.members.val.length + rowsBefore D t.val) (prefixCount rp d) S) :
    eval.context.ApplicationSearch.discover_tables_loop directSearch S
      (alloc.vec.Vec.deref rp.exprs.nodes) du (alloc.vec.Vec.deref D.tables) () t ⦃ p => p.1 = .Ok () ∧
      SearchReplay (WalkFits rp.exprs.nodes.val (defRoots D) (prefixCount rp d)) p.2.1
        (tablesCall rp du D S t) ∧
      BInv rp d (defRoots D) (defRoots D).length (prefixCount rp d) p.2.1 ⦄ := by
  unfold eval.context.ApplicationSearch.discover_tables_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.context.ApplicationSearch × Lemma.plan.occurrences.Direct × Usize => D.tables.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ D.tables.val.length ∧
      BInv rp d (defRoots D) (D.members.val.length + rowsBefore D q.2.2.val)
        (prefixCount rp d) q.1 ∧
      ∀ out, SearchReplay (WalkFits rp.exprs.nodes.val (defRoots D) (prefixCount rp d)) out
        (tablesCall rp du D q.1 q.2.2) →
        SearchReplay (WalkFits rp.exprs.nodes.val (defRoots D) (prefixCount rp d)) out
          (tablesCall rp du D S t))
  · rintro ⟨S, ⟨⟩, t⟩ ⟨ht, hB, pre⟩
    dsimp only at ht hB ⊢
    unfold eval.context.ApplicationSearch.discover_tables_loop.body
    have len : (alloc.vec.Vec.deref D.tables).len = D.tables.len := by apply usize_ext; simp [deref_val]
    rw [len]
    by_cases hlt : t < alloc.vec.Vec.len D.tables
    · simp only [hlt, ↓reduceIte]
      have hlt' : t.val < D.tables.val.length := by scalar_tac
      obtain ⟨T, hT⟩ : ∃ T, D.tables.val[t.val]? = some T :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      have read := slice_index_ok (v := alloc.vec.Vec.deref D.tables) (by rw [deref_val]; exact hT)
      rw [read,bind_ok]
      unfold eval.context.ApplicationSearch.discover_rows
      obtain ⟨⟨_,S1,⟨⟩⟩,step1,rfl,paid,hB1⟩ := spec_imp_exists (rows_loop_spec rp hok hD hT du hdu S 0#usize (by simp) (by simpa using hB))
      rw [step1, bind_ok]
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨t2, ht2, ht2v⟩ := usize_add_ok (x := t) (y := 1#usize) (by simp; scalar_tac)
      have ht2v' : t2.val = t.val + 1 := by simpa using ht2v
      rw [ht2, bind_ok, spec_ok]
      dsimp only
      refine ⟨⟨by omega, by rw [ht2v', rowsBefore_succ D hT, ← Nat.add_assoc]; exact hB1,?_⟩, by omega⟩
      intro out tail
      apply pre
      refine paid.prepend tail ?_ ?_
      · intro M host state next run
        unfold rowsCall at run
        unfold tablesCall ApplicationSearch.discover_tables_loop
        rw [loop.eq_def]
        simp only [ApplicationSearch.discover_tables_loop.body,len,ApplicationSearch.discover_rows,read,hlt,ite_true,bind_ok,uncurry,
          run,core.result.Result.Insts.CoreOpsTry.branch,ht2]
      · intro M host state next reason partialState run
        unfold rowsCall at run
        unfold tablesCall ApplicationSearch.discover_tables_loop
        rw [loop.eq_def]
        simp only [ApplicationSearch.discover_tables_loop.body,len,ApplicationSearch.discover_rows,read,hlt,ite_true,bind_ok,uncurry,
          run,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        simp
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : t.val = D.tables.val.length := by scalar_tac
      rw [this, ← defRoots_length] at hB
      refine ⟨trivial,pre _ (SearchReplay.done ?_),hB⟩
      intro M host state
      unfold tablesCall ApplicationSearch.discover_tables_loop
      rw [loop.eq_def]
      simp only [ApplicationSearch.discover_tables_loop.body,len,hlt,ite_false,bind_ok]
  · exact ⟨ht, hB,fun _ h => h⟩

open Lemma.Ir.Execution

abbrev ApplicationIndex := eval.table.KeyTable × alloc.vec.Vec Application

def DiscoveryResult {M : Type} (m : Machine) (live : M → List Event → Prop) (history : List Event)
    (out : ApplicationIndex) (call : Result (core.result.Result ApplicationIndex eval.storage.Stop × M)) : Prop :=
  ∃ next, (call = ok (.Ok out,next) ∧ live next history ∧ Passed m history) ∨
    ∃ reason, call = ok (.Err reason,next) ∧ GrowthStop m history reason

/-- The order of member and row visits determines the requests independently
of which of them the host grants. -/
def DiscoveryReplay (rp : ir.program.Program) (s : ApplicationSearch) (d : Usize)
    (out : ApplicationIndex) : Prop :=
  ∀ (g : SearchGrowth) (word entry app : Usize), ∃ trail : SearchTrail,
    let events := trail.events g word entry app
    (SearchFits rp → word.val ≤ 8 → entry.val ≤ 32 → app.val ≤ 24 → Addressable Usize.numBits events) ∧
    ∀ {M : Type} {host : eval.storage.Storage M} {m : Machine} {live : M → List Event → Prop}
      {state : M} {prior : List Event}, SearchPlatform host m live word →
        trail.Observed host m live word entry app g prior →
        live state prior → Passed m prior → DiscoveryResult m live (prior ++ events) out
          (discover_loop (SearchBuffer.Blanket host) rp.definitions s state rp.exprs.nodes d)

theorem defs_loop_spec (rp : ir.program.Program) (hok : DiscoveryReady rp)
    (S : eval.context.ApplicationSearch) (d : Usize) (hd : d.val ≤ rp.definitions.val.length)
    (hB : BInv rp d.val [] 0 (prefixCount rp d.val) S) :
    eval.context.discover_loop directSearch rp.definitions S () rp.exprs.nodes d ⦃ p =>
      ∃ S' : eval.context.ApplicationSearch, p.1 = .Ok (S'.table,S'.applications) ∧
      DiscoveryReplay rp S d (S'.table,S'.applications) ∧
      BInv rp rp.definitions.val.length [] 0 (prefixCount rp rp.definitions.val.length) S' ⦄ := by
  unfold eval.context.discover_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.context.ApplicationSearch × Lemma.plan.occurrences.Direct × Usize =>
      rp.definitions.val.length - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ rp.definitions.val.length ∧ BInv rp q.2.2.val [] 0 (prefixCount rp q.2.2.val) q.1 ∧
      ∀ out, DiscoveryReplay rp q.1 q.2.2 out → DiscoveryReplay rp S d out)
  · rintro ⟨S, ⟨⟩, d⟩ ⟨hd, hB, pre⟩
    dsimp only at hd hB ⊢
    unfold eval.context.discover_loop.body
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · simp only [hlt, ↓reduceIte]
      have hlt' : d.val < rp.definitions.val.length := by scalar_tac
      obtain ⟨D, hD⟩ : ∃ D, rp.definitions.val[d.val]? = some D :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hD, bind_ok]
      unfold eval.context.ApplicationSearch.discover_members
      obtain ⟨⟨_,S1,⟨⟩⟩,step1,rfl,paid1,hB1⟩ := spec_imp_exists (members_loop_spec rp hok hD d rfl S 0#usize (by simp)
        (binv_zero_roots (R' := defRoots D) hB))
      rw [step1, bind_ok]
      simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,eval.context.ApplicationSearch.discover_tables]
      obtain ⟨⟨_,S2,⟨⟩⟩,step2,rfl,paid2,hB2⟩ := spec_imp_exists (tables_loop_spec rp hok hD d rfl S1 0#usize (by simp)
        (by simpa [rowsBefore] using hB1))
      rw [step2, bind_ok]
      obtain ⟨d2, hd2, hd2v⟩ := usize_add_ok (x := d) (y := 1#usize) (by simp; scalar_tac)
      have hd2v' : d2.val = d.val + 1 := by simpa using hd2v
      simp only [hd2,bind_ok,spec_ok,uncurry]
      refine ⟨⟨by omega, by rw [hd2v']; exact binv_next hD hB2,?_⟩, by omega⟩
      intro out tail
      apply pre
      intro g word entry app
      obtain ⟨xs,a,first⟩ := paid1 g word entry app
      obtain ⟨ys,b,second⟩ := paid2 g word entry app
      obtain ⟨zs,c,rest⟩ := tail g word entry app
      refine ⟨.seq (.seq xs ys) zs,fun f w e v =>
        ((a (f _ _ hD) w e v).append (b (f _ _ hD) w e v)).append (c f w e v),?_⟩
      intro M host m live state prior physical obs here passed
      rw [SearchTrail.events,SearchTrail.events,← List.append_assoc,← List.append_assoc]
      rw [SearchTrail.Observed,SearchTrail.Observed,SearchTrail.events,← List.append_assoc] at obs
      unfold discover_loop
      rw [loop.eq_def]
      simp only [discover_loop.body,hlt,ite_true,vec_index_ok hD,bind_ok,
        ApplicationSearch.discover_members]
      obtain ⟨next,h⟩ := first physical obs.1.1 here passed
      rcases h with ⟨one,alive,pass⟩ | ⟨reason,partialState,one,stop⟩
      · unfold membersCall at one
        simp only [one,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          ApplicationSearch.discover_tables]
        obtain ⟨last,h⟩ := second physical obs.1.2 alive pass
        rcases h with ⟨two,alive',pass'⟩ | ⟨reason,partialState,two,stop⟩
        · unfold tablesCall at two
          simp only [two,bind_ok,uncurry,hd2]
          exact rest physical obs.2 alive' pass'
        · unfold tablesCall at two
          exact ⟨last,.inr ⟨reason,by simp [two,uncurry,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from],stop.extend (zs.events g word entry app)⟩⟩
      · unfold membersCall at one
        exact ⟨next,.inr ⟨reason,by simp [one,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],(stop.extend (ys.events g word entry app)).extend (zs.events g word entry app)⟩⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : d.val = rp.definitions.val.length := by scalar_tac
      rw [this] at hB
      refine ⟨S,rfl,pre _ ?_,hB⟩
      intro g word entry app
      refine ⟨.empty,by simp [SearchTrail.events,Addressable],?_⟩
      intro M host m live state prior physical obs here passed
      rw [SearchTrail.events,List.append_nil]
      unfold discover_loop
      rw [loop.eq_def]
      simp only [discover_loop.body,hlt,ite_false,bind_ok]
      exact ⟨state,.inl ⟨rfl,here,passed⟩⟩
  · exact ⟨hd, hB,fun _ h => h⟩

/-! ## The table of applications -/

/-- The search before any walk. -/
theorem binv_init (rp : ir.program.Program) (kt : eval.table.KeyTable)
    (hkt : kt.entries.val = []) (hw : WfKeyTable kt) (seen : alloc.vec.Vec Usize)
    (hseen : seen.val = List.replicate rp.exprs.nodes.val.length 0#usize)
    (hsl : kt.slots.val.length = 16) :
    BInv rp 0 [] 0 (prefixCount rp 0)
      { table := kt, applications := alloc.vec.Vec.new eval.context.Application, seen := seen,
        stack := { items := alloc.vec.Vec.new Usize, top := 0#usize } } := by
  have hnone : ∀ a n c, keyGet kt a n c = none := by
    intro a n c
    simp [keyGet_eq, hkt]
  have hns : ∀ e, ¬ Stamped seen.val (0 + 1) e := by
    intro e he
    simp only [Stamped, hseen, List.getElem?_replicate] at he
    split at he <;> simp at he
  refine ⟨⟨hw, by simp [hkt], by rw [hsl, hkt]; simp, fun a n c ha => absurd ha (Nat.not_lt_zero _),
    fun a n c _ => hnone a n c, fun n c _ => hnone 0 n c, fun n => ?_⟩, by simp [hkt],
    by simp [hseen], fun e x hx => ?_, fun e => ?_, rfl, by simp [StackOk],
    fun a D ha => absurd ha (Nat.not_lt_zero _), entryNames_nil fun n c => hnone 0 n c⟩
  · unfold KeyPartial
    rw [hnone]
    intro e he
    exact absurd he (hns e)
  · simp only [hseen, List.getElem?_replicate] at hx
    split at hx
    · cases hx; simp
    · simp at hx
  · simp only [List.take_zero, Reached, List.not_mem_nil, false_and, exists_const, iff_false]
    exact hns e

/-- The search after the walks of all the definitions gives the table of applications that
`ApplicationsRep` says. -/
theorem applicationsRep_of_binv {rp : ir.program.Program} {S : eval.context.ApplicationSearch}
    (h : BInv rp rp.definitions.val.length [] 0 (prefixCount rp rp.definitions.val.length) S)
    (t : eval.context.Tables) (ht : t.application_of = S.table)
    (ha : t.applications = S.applications) : ApplicationsRep rp t := by
  obtain ⟨⟨hw, -, -, hfin, hgt, hc, hpart⟩, -⟩ := h
  unfold ApplicationsRep
  rw [ht]
  refine ⟨hw, fun a n c => ?_⟩
  by_cases hal : a < rp.definitions.val.length
  · have := hfin a n c hal
    unfold KeyFinal at this
    rw [ha]
    exact this
  · have hnone : keyGet S.table a n c = none := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hal) with hlt | heq
      · exact hgt a n c hlt
      · subst heq
        by_cases hc0 : c = 0
        · subst hc0
          have hp := hpart n
          unfold KeyPartial at hp
          split at hp
          · obtain ⟨-, i, -, -, hi, -⟩ := hp
            omega
          · assumption
        · exact hc n c hc0
    rw [hnone]
    intro _ D hD
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hal)] at hD
    cases hD

def freshSearch (slots seen : alloc.vec.Vec Usize) : ApplicationSearch :=
  ⟨⟨alloc.vec.Vec.new eval.table.KeyEntry,slots⟩,alloc.vec.Vec.new Application,seen,
    ⟨alloc.vec.Vec.new Usize,0#usize⟩⟩

theorem application_table_binv (rp : ir.program.Program) (hok : DiscoveryReady rp) :
    eval.context.application_table rp ⦃ p => ∃ S : eval.context.ApplicationSearch,
      p = (S.table,S.applications) ∧
      (∀ slots seen : alloc.vec.Vec Usize, slots.val = List.replicate 16 0#usize →
        seen.val = List.replicate rp.exprs.nodes.val.length 0#usize →
        DiscoveryReplay rp (freshSearch slots seen) 0#usize p) ∧ BInv rp rp.definitions.val.length [] 0
        (prefixCount rp rp.definitions.val.length) S ⦄ := by
  unfold eval.context.application_table
  obtain ⟨kt, hkt, hkte, hktw⟩ := spec_imp_exists new_spec
  rw [hkt, bind_ok]
  dsimp only
  obtain ⟨seen, hs, hsv, -⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize (alloc.vec.Vec.len rp.exprs.nodes)
      (by rfl))
  rw [hs, bind_ok]
  have hsv' : seen.val = List.replicate rp.exprs.nodes.val.length 0#usize := by
    rw [hsv]; simp
  simp only [eval.stacks.IdStack.new, bind_ok]
  unfold eval.context.discover
  obtain ⟨⟨_,⟨⟩⟩,run,S,rfl,paid,hS⟩ := spec_imp_exists (defs_loop_spec rp hok _ 0#usize (by simp)
    (binv_init rp kt hkte hktw seen hsv' (Lemma.Bytes.table_new_slots_of_eq hkt)))
  simp only [run,bind_ok,uncurry,spec_ok]
  refine ⟨S,rfl,?_,hS⟩
  intro sl marks zeros empty
  have eq : marks = seen := alloc.vec.Vec.ext _ _ (empty.trans hsv'.symm)
  subst marks
  have tab : kt = ⟨alloc.vec.Vec.new eval.table.KeyEntry,sl⟩ := by
    unfold eval.table.KeyTable.new at hkt
    obtain ⟨v,hv,hvv,-⟩ := spec_imp_exists
      (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize 16#usize (by rfl))
    rw [hv,bind_ok] at hkt
    have same : v = sl := alloc.vec.Vec.ext _ _ (by rw [hvv,zeros]; rfl)
    rw [← ok_injective hkt,same]
  subst kt
  exact paid

/-- `application_table` gives the table of applications that `ApplicationsRep` says. -/
theorem application_table_spec (rp : ir.program.Program) (hok : SearchOk rp) :
    eval.context.application_table rp ⦃ p => ∀ t : eval.context.Tables,
      t.application_of = p.1 → t.applications = p.2 → ApplicationsRep rp t ⦄ := by
  refine spec_mono (application_table_binv rp hok.ready) ?_
  rintro _ ⟨S,rfl,_,hS⟩
  exact applicationsRep_of_binv hS

/-! ## The tables of a prepared program -/

theorem indexed_tables_spec (annotations : ir.annotations.Annotations) (p1 : ir.program.Program)
    (hok : SearchOk p1)
    (t1 t5 : eval.table.KeyTable) (h1 : KeyTableRep t1 (onTwo (memberAt p1)))
    (htables : (p1.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max)
    (hrows : (p1.definitions.val.map rowsOf).sum + 1 ≤ Usize.max)
    (hnodes : p1.exprs.nodes.val.length + 1 ≤ Usize.max)
    (h5 : KeyTableRep t5 (onTwo (memberAnnAt annotations)))
    (S : List (Nat × Nat × Nat))
    (hin : ∀ x ∈ annotations.unit_ranks.val, (x.definition.val, x.measure.val, x.unit.val) ∈ S)
    (hroom : S.length + 1 ≤ Usize.max) :
    eval.context.indexed_tables p1 annotations t1 t5 ⦃ t => TablesRep p1 annotations t ⦄ := by
  apply unit_tables_bind p1 annotations htables hrows
  intro units hmeas hrow hrank hsize
  obtain ⟨⟨ao,apps⟩,app,hA⟩ := spec_imp_exists (application_table_spec p1 hok)
  rw [app,bind_ok]
  unfold eval.context.finish_tables
  step with measure_table_spec p1 htables _ hmeas.1 hmeas.2 as ⟨t2, h2⟩
  step with unit_row_table_spec p1 hrows _ hrow.1 hrow.2 as ⟨t3, h3⟩
  step with size_of_table_spec p1 hnodes _ hsize.1 hsize.2 as ⟨t4, h4⟩
  step with unit_rank_table_spec annotations S hin hroom _ hrank.1 as ⟨t6, h6⟩
  exact ⟨h1, h2, h3, h4, hA _ rfl rfl, h5, h6⟩

theorem tables_of_spec (annotations : ir.annotations.Annotations) (p1 : ir.program.Program)
    (hok : SearchOk p1)
    (hmembers : (p1.definitions.val.map fun D => D.members.val.length).sum + 1 ≤ Usize.max)
    (htables : (p1.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max)
    (hrows : (p1.definitions.val.map rowsOf).sum + 1 ≤ Usize.max)
    (hnodes : p1.exprs.nodes.val.length + 1 ≤ Usize.max)
    (hanns : annotations.members.val.length + 1 ≤ Usize.max)
    (S : List (Nat × Nat × Nat))
    (hin : ∀ x ∈ annotations.unit_ranks.val, (x.definition.val, x.measure.val, x.unit.val) ∈ S)
    (hroom : S.length + 1 ≤ Usize.max) :
    eval.context.tables_of p1 annotations ⦃ t => TablesRep p1 annotations t ⦄ := by
  unfold eval.context.tables_of
  step with member_table_spec p1 hmembers as ⟨t1, h1⟩
  step with member_ann_table_spec annotations hanns as ⟨t5, h5⟩
  exact indexed_tables_spec annotations p1 hok t1 t5 h1 htables hrows hnodes h5 S hin hroom

theorem counted_tables_bind (p1 : ir.program.Program) (annotations : ir.annotations.Annotations)
    (hmembers : (p1.definitions.val.map fun D => D.members.val.length).sum + 1 ≤ Usize.max)
    (hanns : annotations.members.val.length + 1 ≤ Usize.max)
    {post : eval.context.Tables → Prop}
    (next : ∀ t1 t5, KeyTableRep t1 (onTwo (memberAt p1)) →
      KeyTableRep t5 (onTwo (memberAnnAt annotations)) →
      eval.context.indexed_tables p1 annotations t1 t5 ⦃ t => post t ⦄) :
    eval.context.counted_tables p1 annotations ⦃ t => post t ⦄ := by
  unfold eval.context.counted_tables
  obtain ⟨n,run,_⟩ := spec_imp_exists (PlanRoom.declaration_count_raw p1 hmembers)
  obtain ⟨a,allocA,ea,_,repA⟩ := spec_imp_exists (PlanRoom.sized_initial n)
  obtain ⟨b,allocB,eb,_,repB⟩ := spec_imp_exists
    (PlanRoom.sized_initial (alloc.vec.Vec.len annotations.members))
  rw [run,bind_ok,allocA,bind_ok]
  refine spec_bind (index_declarations_spec p1 a repA (by rw [ea]; rfl) hmembers) ?_
  intro t1 h1
  dsimp only
  rw [allocB,bind_ok]
  refine spec_bind (index_members_spec annotations b repB (by rw [eb]; rfl) hanns) ?_
  exact fun t5 h5 => next t1 t5 h1 h5

/-- `Prepared::make` keeps the program that `intern_sizes` gives and the annotations, and makes the
tables that `TablesRep` says. -/
theorem prepared_make_spec (program : ir.program.Program) (annotations : ir.annotations.Annotations)
    {p1 : ir.program.Program} (hint : eval.context.intern_sizes program = ok p1)
    (hok : SearchOk p1)
    (hmembers : (p1.definitions.val.map fun D => D.members.val.length).sum + 1 ≤ Usize.max)
    (htables : (p1.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max)
    (hrows : (p1.definitions.val.map rowsOf).sum + 1 ≤ Usize.max)
    (hnodes : p1.exprs.nodes.val.length + 1 ≤ Usize.max)
    (hanns : annotations.members.val.length + 1 ≤ Usize.max)
    (S : List (Nat × Nat × Nat))
    (hin : ∀ x ∈ annotations.unit_ranks.val, (x.definition.val, x.measure.val, x.unit.val) ∈ S)
    (hroom : S.length + 1 ≤ Usize.max) :
    eval.context.Prepared.make program annotations ⦃ p =>
      p.program = p1 ∧ p.annotations = annotations ∧ TablesRep p1 annotations p.tables ⦄ := by
  unfold eval.context.Prepared.make
  rw [hint, bind_ok]
  refine spec_bind (counted_tables_bind p1 annotations hmembers hanns
    (post := TablesRep p1 annotations) ?_) ?_
  · intro t1 t5 h1 h5
    exact indexed_tables_spec annotations p1 hok t1 t5 h1 htables hrows hnodes h5 S hin hroom

  · intro t ht
    simpa only [spec_ok, true_and] using ht

end Lemma.Link.TableSpec
