module
public import Proofs.Table.AppsWalk
public import Proofs.Table.BuildRows
public import Proofs.Table.BuildAnn
public import Proofs.Encode.IntakeBounds

/-! The table of applications (`application_table` of `eval/context.rs`): the walks from the roots of
each definition, in the order of `defRoots`, give the table that `ApplicationsRep` says
(`application_table_spec`), and `Prepared::new` gives the tables that `TablesRep` says
(`prepared_new_spec`). -/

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
  obtain ⟨⟨hw, hl, hsl, hfin, hgt, hc, hpart⟩, hcnt, hlen, hle, hiff, htop, hok, hits⟩ := h
  refine ⟨⟨hw, hl, hsl, hfin, hgt, hc, fun n => ?_⟩, hcnt, hlen, hle, fun e => ?_, htop, hok, hits⟩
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

theorem prefixCount_le {rp : ir.program.Program} {B : Nat}
    (h : ∀ D ∈ rp.definitions.val, reachedCount rp.exprs.nodes.val (defRoots D) ≤ B) (d : Nat) :
    prefixCount rp d ≤ d * B := by
  unfold prefixCount
  have := List.sum_le_length_nsmul
    ((rp.definitions.val.take d).map fun D => reachedCount rp.exprs.nodes.val (defRoots D)) B
    (by
      intro x hx
      obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hx
      exact h D (List.mem_of_mem_take hD))
  simp only [List.length_map, List.length_take, smul_eq_mul] at this
  have h2 : min d rp.definitions.val.length * B ≤ d * B := Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
  omega

/-- After the walks from all the roots of the definition `d`, the search is before the walks of
the definition `d + 1`. -/
theorem binv_next {rp : ir.program.Program} {d : Nat} {D : ir.program.Definition}
    {S : eval.context.ApplicationSearch} (hD : rp.definitions.val[d]? = some D)
    (h : BInv rp d (defRoots D) (defRoots D).length (prefixCount rp d) S) :
    BInv rp (d + 1) [] 0 (prefixCount rp (d + 1)) S := by
  obtain ⟨⟨hw, hl, hsl, hfin, hgt, hc, hpart⟩, hcnt, hlen, hle, hiff, htop, hok, hits⟩ := h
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
    fun e x hx => by have := hle e x hx; omega, fun e => ?_, htop, hok, hits⟩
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

/-! ## The loops of the search -/

/-- The search keeps one stack and one entry per application. On narrow
targets both bounds depend on the program being prepared. -/
def SearchRoom (rp : ir.program.Program) : Prop :=
  Usize.max = 2 ^ 64 - 1 ∨
    (1 + partsTotal rp.exprs.nodes.val ≤ Usize.max ∧
     ∀ d D, rp.definitions.val[d]? = some D →
       prefixCount rp d + reachedCount rp.exprs.nodes.val (defRoots D) + 2 ≤ Usize.max)

theorem SearchRoom.of_counts {rp : ir.program.Program}
    (parts : 1 + partsTotal rp.exprs.nodes.val ≤ Usize.max)
    (count : prefixCount rp rp.definitions.val.length + 2 ≤ Usize.max) : SearchRoom rp := by
  refine Or.inr ⟨parts, fun d D hD => ?_⟩
  rw [← prefixCount_succ hD]
  apply Nat.le_trans _ count
  apply Nat.add_le_add_right
  unfold prefixCount
  rw [List.take_length]
  conv_rhs => rw [← List.take_append_drop (d + 1) rp.definitions.val, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

def SearchOk (rp : ir.program.Program) : Prop :=
  SearchRoom rp ∧ rp.definitions.val.length < 2 ^ 32 ∧
  (∀ D ∈ rp.definitions.val, reachedCount rp.exprs.nodes.val (defRoots D) ≤ 2 ^ 32 - 1) ∧
  (∀ D ∈ rp.definitions.val, ∀ (e : Nat) (n : ir.program.Node),
    Reached rp.exprs.nodes.val (defRoots D) e → rp.exprs.nodes.val[e]? = some n →
    (partsOutside n).length ≤ 2 ^ 32 - 1) ∧
  WfExprs rp.exprs.nodes.val ∧
  (∀ D ∈ rp.definitions.val, ∀ r ∈ defRoots D, r.2.val < rp.exprs.nodes.val.length)

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-- The walk from the root `k` of the definition `d`. -/
theorem walk_root_spec (rp : ir.program.Program) (hok : SearchOk rp) {d k : Nat}
    {D : ir.program.Definition} (hD : rp.definitions.val[d]? = some D) {owner : Option Usize}
    {ρ : Usize} (hR : (defRoots D)[k]? = some (owner, ρ)) (du : Usize) (hdu : du.val = d)
    (S : eval.context.ApplicationSearch) (hB : BInv rp d (defRoots D) k (prefixCount rp d) S) :
    eval.context.ApplicationSearch.walk S (alloc.vec.Vec.deref rp.exprs.nodes) du owner ρ
      ⦃ S' => BInv rp d (defRoots D) (k + 1) (prefixCount rp d) S' ⦄ := by
  obtain ⟨hmax, hlen, hcount, hpw, hwf, hroots⟩ := hok
  have hDm : D ∈ rp.definitions.val := List.mem_of_getElem? hD
  have hdl : d < rp.definitions.val.length := (List.getElem?_eq_some_iff.mp hD).1
  have hpre := prefixCount_le hcount d
  have hdB : d * (2 ^ 32 - 1) ≤ (2 ^ 32 - 2) * (2 ^ 32 - 1) := Nat.mul_le_mul_right _ (by omega)
  have hd : d < Usize.max := hdl.trans_le rp.definitions.property
  have stackRoom : stackCap ≤ Usize.max ∨ 1 + partsTotal rp.exprs.nodes.val ≤ Usize.max := by
    rcases hmax with h | h
    · left; unfold stackCap; omega
    · exact Or.inr h.1
  have tableRoom : prefixCount rp d + reachedCount rp.exprs.nodes.val (defRoots D) + 2 ≤ Usize.max := by
    rcases hmax with h | h
    · have := hcount D hDm
      omega
    · exact h.2 d D hD
  refine walk_spec rp S _ (deref_val _) du hdu hR (hroots D hDm _ (List.mem_of_getElem? hR))
    (Encode.partsBelow_of_wf hwf) (prefixCount rp d) hd stackRoom tableRoom (hcount D hDm) (fun e n he hn => ⟨hpw D hDm e n he hn,
      fun j hj => ?_⟩) hB
  have hlt := hwf.1 e n hn j (partsOutside_sub n j hj)
  have := (List.getElem?_eq_some_iff.mp hn).1
  omega

theorem members_loop_spec (rp : ir.program.Program) (hok : SearchOk rp) {d : Nat}
    {D : ir.program.Definition} (hD : rp.definitions.val[d]? = some D) (du : Usize)
    (hdu : du.val = d) (S : eval.context.ApplicationSearch) (i : Usize)
    (hi : i.val ≤ D.members.val.length) (hB : BInv rp d (defRoots D) i.val (prefixCount rp d) S) :
    eval.context.application_table_loop0_loop0 rp.exprs.nodes S du D i ⦃ p =>
      BInv rp d (defRoots D) D.members.val.length (prefixCount rp d) p.1 ∧ p.2 = D.tables ⦄ := by
  unfold eval.context.application_table_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : eval.context.ApplicationSearch × Usize => D.members.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.members.val.length ∧ BInv rp d (defRoots D) q.2.val (prefixCount rp d) q.1)
  · rintro ⟨S, i⟩ ⟨hi, hB⟩
    dsimp only at hi hB ⊢
    unfold eval.context.application_table_loop0_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len D.members
    · simp only [hlt, ↓reduceIte]
      have hlt' : i.val < D.members.val.length := by scalar_tac
      obtain ⟨m, hm⟩ : ∃ m, D.members.val[i.val]? = some m :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hm, bind_ok]
      step with walk_root_spec rp hok hD (defRoots_member D hm) du hdu S hB as ⟨S1, hB1⟩
      obtain ⟨i2, hi2, hi2v⟩ := usize_add_ok (x := i) (y := 1#usize) (by simp; scalar_tac)
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      rw [hi2, bind_ok, spec_ok]
      dsimp only
      refine ⟨by omega, by rw [hi2v']; exact hB1, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : i.val = D.members.val.length := by scalar_tac
      rw [this] at hB
      exact ⟨hB, by trivial⟩
  · exact ⟨hi, hB⟩

theorem rows_loop_spec (rp : ir.program.Program) (hok : SearchOk rp) {d t : Nat}
    {D : ir.program.Definition} (hD : rp.definitions.val[d]? = some D) {T : ir.program.Table}
    (hT : D.tables.val[t]? = some T) (du : Usize) (hdu : du.val = d)
    (S : eval.context.ApplicationSearch) (r : Usize) (hr : r.val ≤ T.rows.val.length)
    (hB : BInv rp d (defRoots D) (D.members.val.length + rowsBefore D t + r.val) (prefixCount rp d) S) :
    eval.context.application_table_loop0_loop1_loop0 rp.exprs.nodes S du T.rows r ⦃ S' =>
      BInv rp d (defRoots D) (D.members.val.length + rowsBefore D t + T.rows.val.length)
        (prefixCount rp d) S' ⦄ := by
  unfold eval.context.application_table_loop0_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun q : eval.context.ApplicationSearch × Usize => T.rows.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ T.rows.val.length ∧
      BInv rp d (defRoots D) (D.members.val.length + rowsBefore D t + q.2.val)
        (prefixCount rp d) q.1)
  · rintro ⟨S, r⟩ ⟨hr, hB⟩
    dsimp only at hr hB ⊢
    unfold eval.context.application_table_loop0_loop1_loop0.body
    by_cases hlt : r < alloc.vec.Vec.len T.rows
    · simp only [hlt, ↓reduceIte]
      have hlt' : r.val < T.rows.val.length := by scalar_tac
      obtain ⟨row, hrow⟩ : ∃ row, T.rows.val[r.val]? = some row :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hrow, bind_ok]
      step with walk_root_spec rp hok hD (defRoots_row D hT hrow) du hdu S hB as ⟨S1, hB1⟩
      obtain ⟨r2, hr2, hr2v⟩ := usize_add_ok (x := r) (y := 1#usize) (by simp; scalar_tac)
      have hr2v' : r2.val = r.val + 1 := by simpa using hr2v
      rw [hr2, bind_ok, spec_ok]
      dsimp only
      refine ⟨by omega, by rw [hr2v', ← Nat.add_assoc]; exact hB1, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : r.val = T.rows.val.length := by scalar_tac
      rw [this] at hB
      exact hB
  · exact ⟨hr, hB⟩

theorem tables_loop_spec (rp : ir.program.Program) (hok : SearchOk rp) {d : Nat}
    {D : ir.program.Definition} (hD : rp.definitions.val[d]? = some D) (du : Usize)
    (hdu : du.val = d) (S : eval.context.ApplicationSearch) (t : Usize)
    (ht : t.val ≤ D.tables.val.length)
    (hB : BInv rp d (defRoots D) (D.members.val.length + rowsBefore D t.val) (prefixCount rp d) S) :
    eval.context.application_table_loop0_loop1 rp.exprs.nodes S du D.tables t ⦃ S' =>
      BInv rp d (defRoots D) (defRoots D).length (prefixCount rp d) S' ⦄ := by
  unfold eval.context.application_table_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun q : eval.context.ApplicationSearch × Usize => D.tables.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ D.tables.val.length ∧
      BInv rp d (defRoots D) (D.members.val.length + rowsBefore D q.2.val)
        (prefixCount rp d) q.1)
  · rintro ⟨S, t⟩ ⟨ht, hB⟩
    dsimp only at ht hB ⊢
    unfold eval.context.application_table_loop0_loop1.body
    by_cases hlt : t < alloc.vec.Vec.len D.tables
    · simp only [hlt, ↓reduceIte]
      have hlt' : t.val < D.tables.val.length := by scalar_tac
      obtain ⟨T, hT⟩ : ∃ T, D.tables.val[t.val]? = some T :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hT, bind_ok]
      step with rows_loop_spec rp hok hD hT du hdu S 0#usize (by simp) (by simpa using hB)
        as ⟨S1, hB1⟩
      obtain ⟨t2, ht2, ht2v⟩ := usize_add_ok (x := t) (y := 1#usize) (by simp; scalar_tac)
      have ht2v' : t2.val = t.val + 1 := by simpa using ht2v
      rw [ht2, bind_ok, spec_ok]
      dsimp only
      refine ⟨by omega, by rw [ht2v', rowsBefore_succ D hT, ← Nat.add_assoc]; exact hB1,
        by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : t.val = D.tables.val.length := by scalar_tac
      rw [this, ← defRoots_length] at hB
      exact hB
  · exact ⟨ht, hB⟩

theorem defs_loop_spec (rp : ir.program.Program) (hok : SearchOk rp)
    (S : eval.context.ApplicationSearch) (d : Usize) (hd : d.val ≤ rp.definitions.val.length)
    (hB : BInv rp d.val [] 0 (prefixCount rp d.val) S) :
    eval.context.application_table_loop0 rp.definitions rp.exprs.nodes S d ⦃ S' =>
      BInv rp rp.definitions.val.length [] 0 (prefixCount rp rp.definitions.val.length) S' ⦄ := by
  unfold eval.context.application_table_loop0
  apply loop.spec_decr_nat
    (measure := fun q : eval.context.ApplicationSearch × Usize =>
      rp.definitions.val.length - q.2.val)
    (inv := fun q => q.2.val ≤ rp.definitions.val.length ∧ BInv rp q.2.val [] 0 (prefixCount rp q.2.val) q.1)
  · rintro ⟨S, d⟩ ⟨hd, hB⟩
    dsimp only at hd hB ⊢
    unfold eval.context.application_table_loop0.body
    by_cases hlt : d < alloc.vec.Vec.len rp.definitions
    · simp only [hlt, ↓reduceIte]
      have hlt' : d.val < rp.definitions.val.length := by scalar_tac
      obtain ⟨D, hD⟩ : ∃ D, rp.definitions.val[d.val]? = some D :=
        ⟨_, List.getElem?_eq_getElem hlt'⟩
      rw [vec_index_ok hD, bind_ok]
      step with members_loop_spec rp hok hD d rfl S 0#usize (by simp)
        (binv_zero_roots (R' := defRoots D) hB) as ⟨S1, v1, hB1, hv1⟩
      subst hv1
      step with tables_loop_spec rp hok hD d rfl S1 0#usize (by simp)
        (by simpa [rowsBefore] using hB1) as ⟨S2, hB2⟩
      obtain ⟨d2, hd2, hd2v⟩ := usize_add_ok (x := d) (y := 1#usize) (by simp; scalar_tac)
      have hd2v' : d2.val = d.val + 1 := by simpa using hd2v
      rw [hd2, bind_ok, spec_ok]
      dsimp only
      refine ⟨by omega, by rw [hd2v']; exact binv_next hD hB2, by omega⟩
    · simp only [hlt, ↓reduceIte, spec_ok]
      have : d.val = rp.definitions.val.length := by scalar_tac
      rw [this] at hB
      exact hB
  · exact ⟨hd, hB⟩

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
    by simp [alloc.vec.Vec.new, stackCap]⟩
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

/-- `application_table` gives the table of applications that `ApplicationsRep` says. -/
theorem application_table_spec (rp : ir.program.Program) (hok : SearchOk rp) :
    eval.context.application_table rp ⦃ p => ∀ t : eval.context.Tables,
      t.application_of = p.1 → t.applications = p.2 → ApplicationsRep rp t ⦄ := by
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
  step with defs_loop_spec rp hok _ 0#usize (by simp)
    (binv_init rp kt hkte hktw seen hsv' (Lemma.Bytes.table_new_slots_of_eq hkt)) as ⟨S, hS⟩
  exact applicationsRep_of_binv hS

/-! ## The tables of a prepared program -/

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
  step with application_table_spec p1 hok as ⟨ao, apps, hA⟩
  step with member_table_spec p1 hmembers as ⟨t1, h1⟩
  step with measure_table_spec p1 htables as ⟨t2, h2⟩
  step with unit_row_table_spec p1 hrows as ⟨t3, h3⟩
  step with size_of_table_spec p1 hnodes as ⟨t4, h4⟩
  step with member_ann_table_spec annotations hanns as ⟨t5, h5⟩
  step with unit_rank_table_spec annotations S hin hroom as ⟨t6, h6⟩
  exact ⟨h1, h2, h3, h4, hA _ rfl rfl, h5, h6⟩

/-- `Prepared::new` keeps the program that `intern_sizes` gives and the annotations, and makes the
tables that `TablesRep` says. -/
theorem prepared_new_spec (program : ir.program.Program) (annotations : ir.annotations.Annotations)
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
    eval.context.Prepared.new program annotations ⦃ p =>
      p.program = p1 ∧ p.annotations = annotations ∧ TablesRep p1 annotations p.tables ⦄ := by
  unfold eval.context.Prepared.new
  rw [hint, bind_ok]
  step with tables_of_spec annotations p1 hok hmembers htables hrows hnodes hanns S hin hroom as
    ⟨t, ht⟩
  exact ht

end Lemma.Link.TableSpec
