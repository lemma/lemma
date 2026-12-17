module
public import Proofs.Bytes.TableSlots

/-! A structural index for exact operations. Each entry refers to its original
node, including after a rebuild of the probing table. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Link.NumericStorage
open TableSpec

abbrev Key := Usize × Usize × Usize

variable {α : Type} {encode : α → Result Key} {xs : List α} {t : eval.table.KeyTable}

structure Indexed (encode : α → Result Key) (xs : List α) (t : eval.table.KeyTable) : Prop where
  valid : WfKeyTable t
  size : t.entries.val.length = xs.length
  slots : t.slots.val.length ≤ max 16 (4 * t.entries.val.length)
  sound : ∀ e ∈ t.entries.val, ∃ n, xs[e.value.val]? = some n ∧ encode n = ok e.key
  complete : ∀ i n, xs[i]? = some n →
    ∃ e ∈ t.entries.val, e.value.val = i ∧ encode n = ok e.key

theorem Indexed.empty (encode : α → Result Key) :
    eval.table.KeyTable.new ⦃ r => Indexed encode [] r ⦄ := by
  obtain ⟨r, hr, h, wf, slots⟩ := spec_imp_exists Bytes.table_new_slots_spec
  rw [hr, spec_ok]
  exact ⟨wf, by simp [h], by simp [slots], by simp [h], by simp⟩

theorem Indexed.lookup (ix : Indexed encode xs t) {n : α} {key : Key}
    (exactKey : ∀ a b k, encode a = ok k → encode b = ok k → a = b)
    (code : encode n = ok key) :
    eval.table.KeyTable.get t key ⦃ r => match r with
      | some id => xs[id.val]? = some n
      | none => n ∉ xs ∧ ∀ e ∈ t.entries.val, e.key ≠ key ⦄ := by
  rw [get_eq t key ix.valid, spec_ok]
  cases h : t.entries.val.find? (keyIs key.1.val key.2.1.val key.2.2.val) with
  | some e =>
    obtain ⟨a,pos,ha⟩ := ix.sound e (List.mem_of_find?_eq_some h)
    rw [(keyIs_iff key e).mp (List.find?_some h)] at ha
    rw [exactKey a n key ha code] at pos
    exact pos
  | none =>
    have absent : ∀ e ∈ t.entries.val, e.key ≠ key := fun e he eq =>
      List.find?_eq_none.mp h e he ((keyIs_iff key e).mpr eq)
    refine ⟨?_, absent⟩
    intro mem
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨e,he,_,hk⟩ := ix.complete i n hi
    exact absent e he (by rw [code] at hk; exact (Result.ok_injective hk).symm)

theorem Indexed.append (ix : Indexed encode xs t) {n : α} {key : Key} {id : Usize}
    (code : encode n = ok key) (next : id.val = xs.length)
    (absent : ∀ e ∈ t.entries.val, e.key ≠ key) (room : xs.length + 1 ≤ Usize.max) :
    eval.table.KeyTable.insert t key id ⦃ r => r.1 = true ∧ Indexed encode (xs ++ [n]) r.2 ⦄ := by
  obtain ⟨⟨b,u⟩,call,ins,wf,growth⟩ := spec_imp_exists
    (Bytes.insert_slots_spec t key id ix.valid (by rw [ix.size]; exact fun _ => room))
  rw [call, spec_ok]
  have limit := Bytes.Inserted.slots_le ins growth ix.slots
  rcases ins with ⟨added,_,es⟩ | ⟨_,⟨e,he,eq⟩,_⟩
  · refine ⟨added,wf,by simp [es,ix.size],limit,?_,?_⟩
    · intro e he
      simp only [es,List.mem_append,List.mem_singleton] at he
      rcases he with old | rfl
      · obtain ⟨a,pos,ha⟩ := ix.sound e old
        exact ⟨a,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).choose,pos],ha⟩
      · exact ⟨n,by simp [next],code⟩
    · intro i a pos
      by_cases lt : i < xs.length
      · rw [List.getElem?_append_left lt] at pos
        obtain ⟨e,he,rest⟩ := ix.complete i a pos
        exact ⟨e, by simp [es,he],rest⟩
      · have bound := (List.getElem?_eq_some_iff.mp pos).choose
        simp at bound
        have eq : i = xs.length := by omega
        subst i
        simp at pos
        subst a
        exact ⟨⟨key,id⟩,by simp [es],next,code⟩
  · exact absurd eq (absent e he)

end Lemma.Link.NumericStorage
