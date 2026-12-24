module
public import Specification.Link.Plan
public import Specification.Ir.Reports

/-! The order of the reports of one spot and kind (`Report.Before`), as an order of their reasons
(`RLt`): the clause, the first row at which the reason holds, the path of a walk level by level, and
the rank of the reason at its path. -/

@[expose] public section

namespace Lemma.Ir

open Classical

/-! ## Paths -/

theorem PathBefore.ne {a b : List Nat} (h : PathBefore a b) : a ≠ b :=
  fun e => PathBefore.irrefl b (e ▸ h)

theorem lex_extend {a b : List Nat} (h : List.Lex (· < ·) a b) (u v : List Nat)
    (same : a.length = b.length) : List.Lex (· < ·) (a ++ u) (b ++ v) := by
  induction h with
  | nil => simp at same
  | rel lt => exact .rel lt
  | cons _ ih => exact .cons (ih (by simpa using same))

/-- The children of an earlier position are before those of a later one. -/
theorem PathBefore.nested {a b : List Nat} (h : PathBefore a b) (i j : Nat) :
    PathBefore (a ++ [i]) (b ++ [j]) := by
  rcases h with h | ⟨same,lex⟩
  · exact .inl (by simp only [List.length_append,List.length_singleton]; omega)
  · exact .inr ⟨by simp [same],lex_extend lex _ _ same⟩

/-- The children of one position are in the order of their indices. -/
theorem PathBefore.sibling (a : List Nat) {i j : Nat} (h : i < j) :
    PathBefore (a ++ [i]) (a ++ [j]) := by
  refine .inr ⟨by simp,?_⟩
  induction a with
  | nil => exact .rel h
  | cons x a ih => exact .cons ih

theorem PathBefore.root (a : List Nat) (i : Nat) : PathBefore [] (a ++ [i]) := .inl (by simp)

/-! ## Reasons -/

/-- Within one clause and row: by path, and at one path by the rank of the reason. -/
def SlotBefore (c c' : Reason) : Prop :=
  PathBefore c.slot.2.1 c'.slot.2.1 ∨ (c.slot.2.1 = c'.slot.2.1 ∧ c.slot.2.2 < c'.slot.2.2)

/-- The order of the reasons of one spot and kind, where `row` gives the first row of a reason. -/
def RLt (row : Reason → Nat) (c c' : Reason) : Prop :=
  c.slot.1 < c'.slot.1 ∨ (c.slot.1 = c'.slot.1 ∧ (row c < row c' ∨ (row c = row c' ∧ SlotBefore c c')))

/-- The order of the reasons of a spot that has no rows. -/
abbrev SlotLt : Reason → Reason → Prop := RLt fun _ => 0

theorem RLt.clause {row : Reason → Nat} {c c' : Reason} (h : c.slot.1 < c'.slot.1) : RLt row c c' :=
  .inl h

theorem SlotBefore.irrefl (c : Reason) : ¬ SlotBefore c c := by
  rintro (h | ⟨-,h⟩)
  · exact PathBefore.irrefl _ h
  · exact Nat.lt_irrefl _ h

theorem RLt.irrefl (row : Reason → Nat) (c : Reason) : ¬ RLt row c c := by
  rintro (h | ⟨-,h | ⟨-,h⟩⟩)
  · exact Nat.lt_irrefl _ h
  · exact Nat.lt_irrefl _ h
  · exact SlotBefore.irrefl _ h

/-- The first row of the reason of a kind at a spot; 0 at a spot that has no rows. -/
noncomputable def rowAt (P : Program) (A : Annotations) (k : Rejection) (s : Spot) (c : Reason) : Nat :=
  Report.row P A ⟨s,k,c,false⟩

/-- The order of the reasons is that of the reports of one spot and kind. -/
theorem before_of_rLt {P : Program} {A : Annotations} {k : Rejection} {s : Spot} {x y : Report}
    (hx : x.spot = s ∧ x.kind = k) (hy : y.spot = s ∧ y.kind = k)
    (h : RLt (rowAt P A k s) x.reason y.reason) : Report.Before P A x y := by
  obtain ⟨xs,xk,xr,xf⟩ := x
  obtain ⟨ys,yk,yr,yf⟩ := y
  obtain ⟨rfl,rfl⟩ := hx
  obtain ⟨rfl,rfl⟩ := hy
  exact .inr ⟨rfl,.inr ⟨rfl,h⟩⟩

/-! ## Rows -/

/-- Rows that are read in order: a reason that is new at a row is after every reason of an earlier
row, and after those of the same row that are before it there. -/
theorem rLt_of_rows {β : Type} {rows pre post : List β} {b : β} (F : β → Reason → Prop)
    (split : rows = pre ++ b :: post) {c y : Reason} (clause : c.slot.1 = y.slot.1)
    (fresh : ∀ p ∈ pre, ¬ F p y) (h : (∃ p ∈ pre, F p c) ∨ (F b c ∧ SlotBefore c y)) :
    RLt (fun c => rows.findIdx fun p => decide (F p c)) c y := by
  have late : pre.length ≤ rows.findIdx fun p => decide (F p y) := by
    rw [split,List.findIdx_append]
    have none : ¬ pre.findIdx (fun p => decide (F p y)) < pre.length := by
      rw [List.findIdx_lt_length]
      rintro ⟨p,mem,yes⟩
      exact fresh p mem (by simpa using yes)
    simp only [none,ite_false]
    omega
  refine .inr ⟨clause,?_⟩
  by_cases earlier : ∃ p ∈ pre, F p c
  · refine .inl (Nat.lt_of_lt_of_le ?_ late)
    obtain ⟨p,mem,yes⟩ := earlier
    have found : pre.findIdx (fun p => decide (F p c)) < pre.length :=
      List.findIdx_lt_length.mpr ⟨p,mem,by simpa using yes⟩
    show rows.findIdx (fun p => decide (F p c)) < _
    rw [split,List.findIdx_append]
    simp only [found,ite_true]
  · obtain ⟨here,slot⟩ := h.resolve_left earlier
    have reached : rows.findIdx (fun p => decide (F p c)) ≤ pre.length := by
      rw [split,List.findIdx_append]
      split
      · omega
      · simp [List.findIdx_cons,here]
    rcases Nat.lt_or_eq_of_le (Nat.le_trans reached late) with lt | eq
    · exact .inl lt
    · exact .inr ⟨eq,slot⟩

/-- The rows of a size spot before the row `j` of the table `i`. -/
theorem sizeRows_at {D : Definition} {m u i j : Nat} {t : Table} {r : UnitRow}
    (ht : D.tables[i]? = some t) (hm : t.measure = m) (hr : t.rows[j]? = some r) (hn : r.name = u) :
    ∃ pre post, D.sizeRows m u = pre ++ (t,r) :: post ∧ ∀ Φ : Table → UnitRow → Prop,
      (∃ p ∈ pre, Φ p.1 p.2) ↔
        (∃ i', i' < i ∧ ∃ t', D.tables[i']? = some t' ∧ t'.measure = m ∧
          ∃ r' ∈ t'.rows, r'.name = u ∧ Φ t' r') ∨
        ∃ j', j' < j ∧ ∃ r', t.rows[j']? = some r' ∧ r'.name = u ∧ Φ t r' := by
  let part : Table → List (Table × UnitRow) := fun t =>
    if t.measure = m then (t.rows.filter (fun r => r.name = u)).map (fun r => (t,r)) else []
  have cut : ∀ {α : Type} {l : List α} {k : Nat} {x : α}, l[k]? = some x →
      l = l.take k ++ x :: l.drop (k+1) := by
    intro α l k x hit
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
    conv_lhs => rw [← List.take_append_drop k l,List.drop_eq_getElem_cons lt,eq]
  have early : ∀ {α : Type} {l : List α} {k : Nat} {x : α},
      x ∈ l.take k ↔ ∃ k', k' < k ∧ l[k']? = some x := by
    intro α l k x
    rw [List.mem_iff_getElem?]
    refine exists_congr fun k' => ?_
    rw [List.getElem?_take]
    split <;> simp_all
  refine ⟨(D.tables.take i).flatMap part ++ ((t.rows.take j).filter (fun r => r.name = u)).map
    (fun r => (t,r)),((t.rows.drop (j+1)).filter (fun r => r.name = u)).map (fun r => (t,r)) ++
    (D.tables.drop (i+1)).flatMap part,?_,?_⟩
  · have here : part t = ((t.rows.take j).filter (fun r => r.name = u)).map (fun r => (t,r)) ++
        (t,r) :: ((t.rows.drop (j+1)).filter (fun r => r.name = u)).map (fun r => (t,r)) := by
      show (if t.measure = m then _ else _) = _
      rw [ite_eq_left hm]
      conv_lhs => rw [cut hr,List.filter_append,List.filter_cons]
      simp [hn]
    show D.tables.flatMap part = _
    conv_lhs => rw [cut ht,List.flatMap_append,List.flatMap_cons,here]
    simp [List.append_assoc]
  · intro Φ
    constructor
    · rintro ⟨⟨t',r'⟩,mem,yes⟩
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨t1,inside,row⟩ := List.mem_flatMap.mp mem
        by_cases measure : t1.measure = m
        · simp only [part,measure,ite_true,List.mem_map,List.mem_filter,decide_eq_true_eq] at row
          obtain ⟨r1,⟨inRow,named⟩,eq⟩ := row
          cases eq
          obtain ⟨i',lt,get⟩ := early.mp inside
          exact .inl ⟨i',lt,t',get,measure,r',inRow,named,yes⟩
        · simp [part,measure] at row
      · obtain ⟨r1,inRow,eq⟩ := List.mem_map.mp mem
        cases eq
        obtain ⟨inside,named⟩ := List.mem_filter.mp inRow
        obtain ⟨j',lt,get⟩ := early.mp inside
        exact .inr ⟨j',lt,r',get,by simpa using named,yes⟩
    · rintro (⟨i',lt,t',get,measure,r',inRow,named,yes⟩ | ⟨j',lt,r',get,named,yes⟩)
      · refine ⟨(t',r'),List.mem_append_left _ (List.mem_flatMap.mpr ⟨t',early.mpr ⟨i',lt,get⟩,?_⟩),yes⟩
        simp only [part,measure,ite_true,List.mem_map,List.mem_filter,decide_eq_true_eq]
        exact ⟨r',⟨inRow,named⟩,rfl⟩
      · exact ⟨(t,r'),List.mem_append_right _ (List.mem_map.mpr ⟨r',List.mem_filter.mpr
          ⟨early.mpr ⟨j',lt,get⟩,by simpa using named⟩,rfl⟩),yes⟩

/-- The order of two reasons at a size spot: the first new one at the row `j` of the table `i`, the
other at an earlier row, or at the same row and before it there. -/
theorem rLt_size {P : Program} {A : Annotations} {k : Rejection} {d m u i j : Nat} {D : Definition}
    {t : Table} {r : UnitRow} (hd : P.definitions[d]? = some D) (ht : D.tables[i]? = some t)
    (hm : t.measure = m) (hr : t.rows[j]? = some r) (hn : r.name = u) {c y : Reason}
    (clause : c.slot.1 = y.slot.1)
    (fresh : ¬ ((∃ i', i' < i ∧ ∃ t', D.tables[i']? = some t' ∧ t'.measure = m ∧
          ∃ r' ∈ t'.rows, r'.name = u ∧ Spot.FailsAtRow P A k d m u t' r' y) ∨
        ∃ j', j' < j ∧ ∃ r', t.rows[j']? = some r' ∧ r'.name = u ∧ Spot.FailsAtRow P A k d m u t r' y))
    (h : ((∃ i', i' < i ∧ ∃ t', D.tables[i']? = some t' ∧ t'.measure = m ∧
          ∃ r' ∈ t'.rows, r'.name = u ∧ Spot.FailsAtRow P A k d m u t' r' c) ∨
        ∃ j', j' < j ∧ ∃ r', t.rows[j']? = some r' ∧ r'.name = u ∧ Spot.FailsAtRow P A k d m u t r' c) ∨
      (Spot.FailsAtRow P A k d m u t r c ∧ SlotBefore c y)) :
    RLt (rowAt P A k (.size d m u)) c y := by
  obtain ⟨pre,post,split,earlier⟩ := sizeRows_at ht hm hr hn
  have row : rowAt P A k (.size d m u) = fun c => (D.sizeRows m u).findIdx fun p =>
      decide (Spot.FailsAtRow P A k d m u p.1 p.2 c) := by
    funext c
    simp [rowAt,Report.row,hd]
  rw [row]
  refine rLt_of_rows (fun p c => Spot.FailsAtRow P A k d m u p.1 p.2 c) split clause
    (fun p mem yes => fresh ((earlier _).mp ⟨p,mem,yes⟩)) ?_
  exact h.imp (fun before => (earlier fun t r => Spot.FailsAtRow P A k d m u t r c).mpr before) id

end Lemma.Ir
