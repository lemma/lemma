module
public import Proofs.Plan.UnitSpace
public import Proofs.Plan.DeclarationStorage
public import Proofs.Table.UnitCounts

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.TableSpec
open HeapSpec eval.context

theorem fixed_unit_rows (rp : ir.program.Program) {t : eval.table.KeyTable}
    {capacity : Nat} (valid : FixedPrefix capacity 0 t)
    (count : (rp.definitions.val.map rowsOf).sum = capacity) (room : capacity ≤ Usize.max) :
    unit_row_table rp t ⦃ r => FixedPrefix capacity capacity r ⦄ := by
  unfold unit_row_table unit_row_table_loop0
  refine spec_mono (outer_loop_spec rp.definitions
    (fun u d D => unit_row_table_loop0_loop0 u d D.tables 0#usize)
    (fun i => FixedPrefix capacity ((rp.definitions.val.take i).map rowsOf).sum)
    t 0#usize (by simp) (by simpa using valid) ?_) ?_
  · intro i D current d _ found before
    let size := fun r : ir.program.Table => r.rows.val.length
    let base := ((rp.definitions.val.take i).map rowsOf).sum
    have le := sum_take_le rp.definitions.val rowsOf (i+1)
    rw [sum_take_succ _ _ found] at le ⊢
    rw [count] at le
    unfold unit_row_table_loop0_loop0
    refine spec_mono (outer_loop_spec D.tables
      (fun u j T => unit_row_table_loop0_loop0_loop0 u d j T.rows 0#usize)
      (fun j => FixedPrefix capacity (base + ((D.tables.val.take j).map size).sum))
      current 0#usize (by simp) (by simpa [base] using before) ?_) ?_
    · intro j T u k _ row covered
      have sub := sum_take_le D.tables.val size (j+1)
      rw [sum_take_succ _ _ row] at sub ⊢
      rw [← Nat.add_assoc]
      have fits : base + ((D.tables.val.take j).map size).sum + T.rows.val.length ≤ capacity :=
        (Nat.add_assoc ..).le.trans ((Nat.add_le_add_left sub base).trans le)
      exact spec_mono (fixed_rows T.rows (fun r => (d,k,r.name)) covered fits room) (fun _ h => h.2)
    · intro u post
      rw [List.take_length] at post
      exact post
  · intro u post
    rw [List.take_length,count] at post
    exact post

theorem fixed_sizes (rp : ir.program.Program) {t : eval.table.KeyTable}
    {capacity : Nat} (valid : FixedPrefix capacity 0 t)
    (count : (rp.exprs.nodes.val.map sizeWeight).sum = capacity) (room : capacity ≤ Usize.max) :
    size_of_table rp t ⦃ r => FixedPrefix capacity capacity r ⦄ := by
  unfold size_of_table size_of_table_loop
  apply loop.spec_decr_nat
    (measure := fun q : eval.table.KeyTable × Usize => rp.exprs.nodes.val.length - q.2.val)
    (inv := fun q => FixedPrefix capacity
      ((rp.exprs.nodes.val.take q.2.val).map sizeWeight).sum q.1)
  · rintro ⟨tab,i⟩ covered
    dsimp only at covered ⊢
    unfold size_of_table_loop.body
    by_cases active : i < rp.exprs.nodes.len
    · have lt := (vec_len_lt _ _).mp active
      obtain ⟨x,get⟩ : ∃ x, rp.exprs.nodes.val[i.val]? = some x :=
        ⟨_,List.getElem?_eq_getElem lt⟩
      have add := sum_take_succ _ sizeWeight get
      have le := sum_take_le rp.exprs.nodes.val sizeWeight (i.val+1)
      rw [add,count] at le
      obtain ⟨j,inc,jv⟩ := usize_add_ok (x := i) (y := 1#usize) (by scalar_tac)
      have hj : j.val = i.val + 1 := by scalar_tac
      simp only [active,↓reduceIte,vec_index_ok get,bind_ok]
      cases x with
      | SizeOf m u =>
        change _ + 1 ≤ capacity at le
        step with fixed_insert covered le room (m,u,0#usize) i as ⟨result,hq⟩
        obtain ⟨added,q⟩ := result
        simp only [uncurry,bind_ok,inc,spec_ok,hj,add]
        exact ⟨hq,by omega⟩
      | _ =>
        rw [bind_ok,inc,bind_ok,spec_ok]
        exact ⟨by rw [hj,add]; exact covered,by dsimp only; omega⟩
    · have le : rp.exprs.nodes.val.length ≤ i.val := by scalar_tac
      rw [List.take_of_length_le le,count] at covered
      simp [active,covered]
  · simpa using valid

def Filled (n : Nat) (t : eval.table.KeyTable) : Prop := FixedPrefix n n t

def UnitBacked (rp : ir.program.Program) (ra : ir.annotations.Annotations) (t : Tables) : Prop :=
  Filled (rp.definitions.val.map fun d => d.tables.val.length).sum t.measure_tables ∧
  Filled (rp.definitions.val.map rowsOf).sum t.unit_rows ∧
  Filled (rp.exprs.nodes.val.map sizeWeight).sum t.size_of ∧
  Filled ra.unit_ranks.val.length t.unit_ranks

private theorem fixed_start (n : Usize) (room : 64 * n.val ≤ Usize.max) :
    eval.table.KeyTable.sized n ⦃ t => FixedPrefix n.val 0 t ⦄ := by
  refine spec_mono (PlanRoom.sized_spec n room) ?_
  rintro t ⟨empty,slots,rep⟩
  exact ⟨rep.1,by simp [empty],by simp [slots]⟩

theorem indexed_capacity {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {members roots : eval.table.KeyTable} {out : Tables}
    (room : PlanRoom.UnitRoom rp ra) (ordinary : indexed_tables rp ra members roots = ok out) :
    UnitBacked rp ra out := by
  obtain ⟨tab,row,rank,node⟩ := room
  have large := Lemma.Ir.nodeLimit_large
  have limit := Lemma.Ir.nodeLimit_room.1
  obtain ⟨⟨nt,nr,ns⟩,count,ht,hr,hs⟩ := spec_imp_exists (unit_counts_spec rp (by omega) (by omega))
  dsimp only at ht hr hs
  have small := sizeWeight_sum rp.exprs.nodes.val
  obtain ⟨a,ma,ha⟩ := spec_imp_exists (fixed_start nt (by omega))
  obtain ⟨b,mb,hb⟩ := spec_imp_exists (fixed_start nr (by omega))
  obtain ⟨c,mc,hc⟩ := spec_imp_exists (fixed_start ra.unit_ranks.len rank)
  obtain ⟨d,md,hd⟩ := spec_imp_exists (fixed_start ns (by omega))
  rw [ht] at ha
  rw [hr] at hb
  rw [hs] at hd
  have measures : measure_table rp a ⦃ t => Filled
      (rp.definitions.val.map fun x => x.tables.val.length).sum t ⦄ :=
    fixed_outer rp.definitions (fun x => x.tables) (fun i x => (i,x.measure,0#usize))
      ha rfl (by omega)
  have ranks : unit_rank_table ra c ⦃ t => Filled ra.unit_ranks.val.length t ⦄ :=
    spec_mono (fixed_rows ra.unit_ranks (fun x => (x.definition,x.measure,x.unit))
      hc (by simp) (by scalar_tac)) (fun _ h => by simpa [Filled] using h.2)
  obtain ⟨a',builtA,validA⟩ := spec_imp_exists measures
  obtain ⟨b',builtB,validB⟩ := spec_imp_exists (fixed_unit_rows rp hb rfl (by omega))
  obtain ⟨c',builtC,validC⟩ := spec_imp_exists ranks
  obtain ⟨d',builtD,validD⟩ := spec_imp_exists (fixed_sizes rp hd rfl (by omega))
  simp only [indexed_tables,count,bind_ok,uncurry,ma,mb,mc,md,finish_tables] at ordinary
  obtain ⟨⟨mapping,apps⟩,_,result⟩ := (bind_eq_ok ..).mp ordinary
  simp only [builtA,builtB,builtC,builtD,bind_ok] at result
  rw [← ok_injective result]
  exact ⟨validA,validB,validD,validC⟩

end Lemma.Link.TableSpec
