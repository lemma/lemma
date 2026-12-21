module
public import Proofs.Table.BuildRows
public import Proofs.Table.Counted

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.TableSpec

open HeapSpec eval.context

def sizeWeight (n : ir.program.Node) : Nat := if (sizeKey n).isSome then 1 else 0

theorem sizeWeight_sum (nodes : List ir.program.Node) :
    (nodes.map sizeWeight).sum ≤ nodes.length := by
  induction nodes with
  | nil => simp
  | cons n xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,sizeWeight]
    split <;> omega

private theorem unit_rows_count (ts : alloc.vec.Vec ir.program.Table) (base : Usize)
    (room : base.val + (ts.val.map fun t => t.rows.val.length).sum ≤ Usize.max) :
    unit_counts_loop0_loop0 base ts 0#usize ⦃ r =>
      r.val = base.val + (ts.val.map fun t => t.rows.val.length).sum ⦄ := by
  let size := fun t : ir.program.Table => t.rows.val.length
  unfold unit_counts_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize => ts.val.length - q.2.val)
    (inv := fun q => q.1.val = base.val + ((ts.val.take q.2.val).map size).sum)
  · rintro ⟨total,i⟩ eq
    dsimp only at eq ⊢
    unfold unit_counts_loop0_loop0.body
    by_cases active : i < ts.len
    · have lt := (vec_len_lt _ _).mp active
      have get := List.getElem?_eq_getElem lt
      have add := sum_take_succ _ size get
      have le := sum_take_le ts.val size (i.val + 1)
      change base.val + (ts.val.map size).sum ≤ Usize.max at room
      rw [add] at le
      have bound : total.val + ts.val[i.val].rows.val.length ≤ Usize.max := by
        change total.val + size _ ≤ _
        omega
      simp only [active,↓reduceIte,vec_index_ok get,bind_ok]
      step as ⟨next,hnext⟩
      step as ⟨j,hj⟩
      rw [hj,add,← Nat.add_assoc,← eq]
      exact ⟨by simpa [size] using hnext,by omega⟩
    · have le : ts.val.length ≤ i.val := by scalar_tac
      rw [List.take_of_length_le le] at eq
      simp [active,eq,size]
  · simp

private theorem unit_def_counts (rp : ir.program.Program)
    (tables : (rp.definitions.val.map fun d => d.tables.val.length).sum + 1 ≤ Usize.max)
    (rows : (rp.definitions.val.map rowsOf).sum + 1 ≤ Usize.max) :
    unit_counts_loop0 rp 0#usize 0#usize 0#usize ⦃ r =>
      r.1 = rp.exprs ∧ r.2.1.val = (rp.definitions.val.map fun d => d.tables.val.length).sum ∧
      r.2.2.val = (rp.definitions.val.map rowsOf).sum ⦄ := by
  let size := fun d : ir.program.Definition => d.tables.val.length
  unfold unit_counts_loop0
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize × Usize => rp.definitions.val.length - q.2.2.val)
    (inv := fun q => q.1.val = ((rp.definitions.val.take q.2.2.val).map size).sum ∧
      q.2.1.val = ((rp.definitions.val.take q.2.2.val).map rowsOf).sum)
  · rintro ⟨nt,nr,i⟩ ⟨ht,hr⟩
    dsimp only at ht hr ⊢
    unfold unit_counts_loop0.body
    by_cases active : i < rp.definitions.len
    · have lt := (vec_len_lt _ _).mp active
      have get := List.getElem?_eq_getElem lt
      have add := sum_take_succ _ size get
      have sums := sum_take_succ _ rowsOf get
      have le := sum_take_le rp.definitions.val size (i.val + 1)
      have cap := sum_take_le rp.definitions.val rowsOf (i.val + 1)
      rw [add,← ht] at le
      rw [sums,← hr] at cap
      change (rp.definitions.val.map size).sum + 1 ≤ Usize.max at tables
      have bound : nt.val + rp.definitions.val[i.val].tables.val.length ≤ Usize.max := le.trans (by omega)
      simp only [active,↓reduceIte,vec_index_ok get,bind_ok]
      step as ⟨next,hnext⟩
      step with unit_rows_count _ nr (cap.trans (by omega)) as ⟨more,hmore⟩
      step as ⟨j,hj⟩
      rw [hj,add,sums,← ht,← hr]
      exact ⟨by simpa [size] using hnext,hmore,by omega⟩
    · have le : rp.definitions.val.length ≤ i.val := by scalar_tac
      rw [List.take_of_length_le le] at ht hr
      simp [active,ht,hr,size]
  · simp

private theorem unit_size_count (e : ir.program.Exprs) :
    unit_counts_loop1 e 0#usize 0#usize ⦃ r =>
      r.val = (e.nodes.val.map sizeWeight).sum ⦄ := by
  unfold unit_counts_loop1
  apply loop.spec_decr_nat
    (measure := fun q : Usize × Usize => e.nodes.val.length - q.2.val)
    (inv := fun q => q.1.val = ((e.nodes.val.take q.2.val).map sizeWeight).sum)
  · rintro ⟨n,i⟩ eq
    dsimp only at eq ⊢
    unfold unit_counts_loop1.body
    by_cases active : i < e.nodes.len
    · have lt := (vec_len_lt _ _).mp active
      obtain ⟨x,get⟩ : ∃ x, e.nodes.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem lt⟩
      have add := sum_take_succ _ sizeWeight get
      have le := sizeWeight_sum (e.nodes.val.take i.val)
      rw [List.length_take,min_eq_left lt.le,← eq] at le
      obtain ⟨j,inc,jv⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hj : j.val = i.val + 1 := by scalar_tac
      obtain ⟨k,bump,kv⟩ := usize_add_ok (x := n) (y := 1#usize) (by scalar_tac)
      have hk : k.val = n.val + 1 := by scalar_tac
      simp only [active,↓reduceIte,vec_index_ok get,bind_ok]
      cases x with
      | SizeOf m u =>
        rw [bump,bind_ok,inc,bind_ok,spec_ok]
        exact ⟨by rw [hj,add,hk,eq]; rfl,by dsimp only; omega⟩
      | _ =>
        rw [bind_ok,inc,bind_ok,spec_ok]
        exact ⟨by rw [hj,add,eq]; rfl,by dsimp only; omega⟩
    · have le : e.nodes.val.length ≤ i.val := by scalar_tac
      rw [List.take_of_length_le le] at eq
      simp [active,eq]
  · simp

theorem unit_counts_spec (rp : ir.program.Program)
    (tables : (rp.definitions.val.map fun d => d.tables.val.length).sum + 1 ≤ Usize.max)
    (rows : (rp.definitions.val.map rowsOf).sum + 1 ≤ Usize.max) :
    unit_counts rp ⦃ r =>
      r.1.val = (rp.definitions.val.map fun d => d.tables.val.length).sum ∧
      r.2.1.val = (rp.definitions.val.map rowsOf).sum ∧
      r.2.2.val = (rp.exprs.nodes.val.map sizeWeight).sum ⦄ := by
  unfold unit_counts
  refine spec_bind (unit_def_counts rp tables rows) ?_
  rintro ⟨e,nt,nr⟩ ⟨rfl,ht,hr⟩
  refine spec_bind (unit_size_count rp.exprs) ?_
  intro n hn
  exact (spec_ok _).mpr ⟨ht,hr,hn⟩

def Blank (t : eval.table.KeyTable) : Prop :=
  KeyTableRep t (fun _ _ _ => none) ∧ t.entries.val.length = 0

theorem unit_tables_bind (rp : ir.program.Program) (ra : ir.annotations.Annotations)
    (tables : (rp.definitions.val.map fun d => d.tables.val.length).sum + 1 ≤ Usize.max)
    (rows : (rp.definitions.val.map rowsOf).sum + 1 ≤ Usize.max)
    {members roots : eval.table.KeyTable} {post : Tables → Prop}
    (next : ∀ u : UnitIndexes, Blank u.measures → Blank u.rows → Blank u.ranks → Blank u.sizes →
      (do let names ← application_table rp; finish_tables rp ra members roots u names) ⦃ t => post t ⦄) :
    indexed_tables rp ra members roots ⦃ t => post t ⦄ := by
  unfold indexed_tables
  obtain ⟨⟨nt,nr,ns⟩,run,_⟩ := spec_imp_exists (unit_counts_spec rp tables rows)
  obtain ⟨a,ma,ea,_,ha⟩ := spec_imp_exists (PlanRoom.sized_initial nt)
  obtain ⟨b,mb,eb,_,hb⟩ := spec_imp_exists (PlanRoom.sized_initial nr)
  obtain ⟨c,mc,ec,_,hc⟩ := spec_imp_exists (PlanRoom.sized_initial ra.unit_ranks.len)
  obtain ⟨d,md,ed,_,hd⟩ := spec_imp_exists (PlanRoom.sized_initial ns)
  simp only [run,bind_ok,uncurry,ma,mb,mc,md]
  exact next ⟨a,b,c,d⟩ ⟨ha,by simp [ea]⟩ ⟨hb,by simp [eb]⟩ ⟨hc,by simp [ec]⟩ ⟨hd,by simp [ed]⟩

end Lemma.Link.TableSpec
