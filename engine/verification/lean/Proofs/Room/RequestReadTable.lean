module
public import Proofs.Room.Q50Mid

/-! Request-specific limits on the table of supplied reads. The table keeps its
definition and member order, including repeated labels. Missing entries read zero. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma Lemma.Ir Lemma.Link

namespace Lemma.Link.RoomQ

open Room

private abbrev ReadRow := alloc.vec.Vec (Usize × U128)
private abbrev ReadTable := alloc.vec.Vec ReadRow

private def limitRead (cap x : U128) : U128 := if x.val < cap.val then x else cap

private theorem limitRead_val (cap x : U128) :
    (limitRead cap x).val = min x.val cap.val := by
  unfold limitRead
  split <;> omega

private def limitEntry (cap : U128) (pair : Usize × U128) : Usize × U128 :=
  (pair.1, limitRead cap pair.2)

private def limitRow (cap : U128) (row : ReadRow) : ReadRow :=
  alloc.vec.Vec.from (row.val.map (limitEntry cap)) (by simp)

private theorem limit_find (cap : U128) (row : List (Usize × U128)) (l : Nat) :
    rfind (row.map (limitEntry cap)) l = (rfind row l).map (limitRead cap) := by
  induction row with
  | nil => rfl
  | cons p tail ih =>
    unfold rfind at *
    by_cases h : p.1.val = l
    · simp [limitEntry,h]
    simp only [List.map_cons,List.find?_cons,show (limitEntry cap p).1 = p.1 from rfl,
      h,decide_false]
    exact ih

private theorem limit_lookup (cap : U128) (rows : List ReadRow) (d l : Nat) :
    (mgetU (rows.map (limitRow cap)) d l).val =
      min (mgetU rows d l).val cap.val := by
  unfold mgetU trow
  rw [List.getElem?_map]
  cases rows[d]? with
  | none => simp [rfind]
  | some row =>
    simp only [Option.map_some,Option.getD_some,limitRow,alloc.vec.Vec.from_val,limit_find]
    cases rfind row.val l <;> simp [limitRead_val]

/-- At each cursor, only earlier entries have been transformed. -/
private structure MappedPrefix {α : Type} (f : α → α) (xs ys : List α) (i : Nat) : Prop where
  length : ys.length = xs.length
  value : ∀ j (h : j < ys.length), ys[j] = if j < i then f (xs[j]'(by omega)) else xs[j]'(by omega)

namespace MappedPrefix

variable {α : Type} {f : α → α} {xs ys : List α} {i : Nat}

private theorem start (f : α → α) (xs : List α) : MappedPrefix f xs xs 0 :=
  ⟨rfl, by simp⟩

private theorem step (h : MappedPrefix f xs ys i) (hi : i < ys.length) :
    MappedPrefix f xs (ys.set i (f ys[i])) (i+1) := by
  obtain ⟨len,val⟩ := h
  refine ⟨by simp [len], ?_⟩
  intro j hj
  rw [List.getElem_set]
  split
  · subst j
    simp [val i hi]
  · rw [val j (by simpa using hj)]
    split_ifs <;> first | rfl | omega

private theorem done (h : MappedPrefix f xs ys i) (endAt : ys.length ≤ i) :
    ys = xs.map f := by
  obtain ⟨len,val⟩ := h
  apply List.ext_getElem (by simp [len])
  intro j hj _
  rw [val j hj,ite_eq_left (by omega),List.getElem_map]

end MappedPrefix

private theorem row_self (reads : ReadTable) (d : Usize) (hd : d.val < reads.val.length) :
    reads.set d reads.val[d.val] = reads := by
  apply alloc.vec.Vec.ext
  simp

private theorem row_eq (reads : ReadTable) (d : Usize) (hd : d.val < reads.val.length)
    (row : ReadRow) :
    (reads.set d row).val[d.val]? = some row := by
  simp [List.getElem?_set_self hd]

private theorem row_replace (reads : ReadTable) (d : Usize) (row next : ReadRow) :
    (reads.set d row).set d next = reads.set d next := by
  apply alloc.vec.Vec.ext
  simp [List.set_set]

private theorem update_entry {cap : U128} {entries : List (Usize × U128)} {row : ReadRow} {i : Usize}
    (progress : MappedPrefix (limitEntry cap) entries row.val i.val) (hi : i.val < row.val.length)
    {value : U128} (val : value.val = min row.val[i.val].2.val cap.val) :
    MappedPrefix (limitEntry cap) entries (row.set i (row.val[i.val].1,value)).val (i.val+1) := by
  have eq : value = limitRead cap row.val[i.val].2 := UScalar.eq_of_val_eq
    (val.trans (limitRead_val _ _).symm)
  rw [eq,alloc.vec.Vec.set_val_eq]
  exact progress.step hi

private theorem clipped_reads {reads out : ReadTable} {P : Program} {A : Annotations} {N : Nat}
    (rep : ∀ d l, (mgetU reads.val d l).val = cl (supRd P A N d l)) (cost : U64)
    (cap : U128) (hc : cap.val = cost.val / 8) (eq : out.val = reads.val.map (limitRow cap)) :
    ∀ d l, (mgetU out.val d l).val = cl (min (supRd P A N d l) (cost.val / 8)) := by
  intro d l
  have le : cost.val / 8 ≤ planCap := by unfold planCap; scalar_tac
  rw [eq,limit_lookup,rep,hc,← cl_min,cl_of_le le]

private theorem request_read_row (reads : ReadTable) (cap : U128) (d : Usize)
    (hd : d.val < reads.val.length) :
    plan.room.request_reads_loop0_loop0 reads cap d 0#usize ⦃ out =>
      out = reads.set d (limitRow cap reads.val[d.val]) ⦄ := by
  let src := reads.val[d.val]
  unfold plan.room.request_reads_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : ReadTable × Usize) => src.val.length - q.2.val)
    (inv := fun q => ∃ row : ReadRow, q.1 = reads.set d row ∧
      MappedPrefix (limitEntry cap) src.val row.val q.2.val)
  · rintro ⟨tab, i⟩ ⟨row, eq, progress⟩
    dsimp only at eq progress ⊢
    subst tab
    unfold plan.room.request_reads_loop0_loop0.body
    simp only [alloc.vec.Vec.index_slice_index,vec_idx d (row_eq reads d hd row),bind_ok]
    by_cases active : i < alloc.vec.Vec.len row
    · have hi := (vec_len_lt row i).mp active
      have slot := List.getElem?_eq_getElem hi
      simp only [active,↓reduceIte,vec_idx i slot,bind_ok]
      generalize entry : row.val[i.val] = pair
      obtain ⟨label,x⟩ := pair
      step with min_spec x cap as ⟨value,val⟩
      simp only [vec_idx_mut d (row_eq reads d hd row),vec_idx_mut i slot,entry,bind_ok,
        Std.uncurry_apply_pair,row_replace]
      have := row.property
      step as ⟨next,hnext⟩
      have len := progress.length
      refine ⟨⟨_,rfl,?_⟩,by omega⟩
      rw [hnext]
      simpa [entry] using update_entry progress hi (value := value) (by simpa [entry] using val)
    simp only [active,↓reduceIte,spec_ok]
    have endAt := le_of_not_gt (mt (vec_len_lt row i).mpr active)
    have done : row = limitRow cap src :=
      alloc.vec.Vec.ext _ _ (by simpa only [limitRow,alloc.vec.Vec.from_val] using progress.done endAt)
    rw [done]
  exact ⟨src,(row_self reads d hd).symm,MappedPrefix.start _ _⟩

private theorem request_read_table (reads : ReadTable) (cap : U128) :
    plan.room.request_reads_loop0 reads cap 0#usize ⦃ out =>
      out.val = reads.val.map (limitRow cap) ⦄ := by
  unfold plan.room.request_reads_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : ReadTable × Usize) => reads.val.length - q.2.val)
    (inv := fun q => MappedPrefix (limitRow cap) reads.val q.1.val q.2.val)
  · rintro ⟨tab,d⟩ progress
    dsimp only at progress ⊢
    unfold plan.room.request_reads_loop0.body
    by_cases active : d < alloc.vec.Vec.len tab
    · have hd := (vec_len_lt tab d).mp active
      simp only [active,↓reduceIte]
      step with request_read_row tab cap d hd as ⟨updated,eq⟩
      have := tab.property
      step as ⟨next,hnext⟩
      have len := progress.length
      refine ⟨?_,by omega⟩
      rw [eq,hnext,alloc.vec.Vec.set_val_eq]
      exact progress.step hd
    simp only [active,↓reduceIte,spec_ok]
    exact progress.done (le_of_not_gt (mt (vec_len_lt tab d).mpr active))
  exact MappedPrefix.start _ _

/-- The request limits each supplied-read count to one place per eight cost cells.
Without a request, all prepared counts are preserved. -/
theorem request_reads_spec (reads : alloc.vec.Vec (alloc.vec.Vec (Usize × U128)))
    (input : RoomInput) (P : Program) (A : Annotations) (N : Nat)
    (rep : ∀ d l, (mgetU reads.val d l).val = cl (supRd P A N d l)) :
    plan.room.request_reads reads input ⦃ out => ∀ d l, (mgetU out.val d l).val =
      cl (match input with
      | none => supRd P A N d l
      | some (_,cost) => min (supRd P A N d l) (cost.val / 8)) ⦄ := by
  cases input with
  | none => exact (spec_ok _).mpr rep
  | some pair =>
    obtain ⟨initial,cost⟩ := pair
    unfold plan.room.request_reads
    step as ⟨n,hn⟩
    step as ⟨cap,hcap⟩
    step with request_read_table reads cap as ⟨out,eq⟩
    exact clipped_reads rep cost cap (by rw [hcap,cast_u64_u128,hn]) eq _ _

end Lemma.Link.RoomQ
