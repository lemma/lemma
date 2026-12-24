module
public import Proofs.Table.Insert
public import Proofs.Query.GuardedGraph

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval TableSpec query.machine

def fieldBit (b : Bool) : Usize := if b then 1#usize else 0#usize

def fieldOf (g : GivenAt) : Nat × Bool := (g.label.val, decide (g.instance.val = 0))

def fieldKey (g : GivenAt) : Usize × Usize × Usize :=
  (g.label, fieldBit (fieldOf g).2, 0#usize)

structure FieldCache (keep : Nat × Bool → Prop) (t : table.KeyTable) (n : Nat) : Prop where
  valid : WfKeyTable t
  size : t.entries.val.length ≤ n
  read : ∀ g v, keyGet t g.label.val (fieldBit (fieldOf g).2).val 0 = some v →
    (v ≠ 0 ↔ keep (fieldOf g))

variable {keep : Nat × Bool → Prop} {t : table.KeyTable} {n : Nat}

theorem FieldCache.start (keep : Nat × Bool → Prop) :
    ∃ t, table.KeyTable.new = ok t ∧ FieldCache keep t 0 := by
  obtain ⟨tab,eq,empty,wf⟩ := spec_imp_exists new_spec
  exact ⟨tab,eq,wf,by simp [empty],by simp [keyGet_eq,empty]⟩

theorem FieldCache.lookup (cache : FieldCache keep t n) (g : GivenAt) :
    ∃ r, t.get (fieldKey g) = ok r ∧
      ∀ v, r = some v → ((v != 0#usize) = true ↔ keep (fieldOf g)) := by
  obtain ⟨r,get,eq⟩ := spec_imp_exists (get_spec t (fieldKey g) cache.valid)
  refine ⟨r,get,?_⟩
  rintro v rfl
  rw [bne_iff_ne,← cache.read g v.val eq.symm]
  simp

theorem FieldCache.store (cache : FieldCache keep t n) (room : n < Usize.max)
    {g : GivenAt} {b : Bool} (correct : b = true ↔ keep (fieldOf g)) :
    ∃ added u, t.insert (fieldKey g) (fieldBit b) = ok (added,u) ∧ FieldCache keep u (n+1) := by
  obtain ⟨⟨added,u⟩,call,inserted,wf⟩ := spec_imp_exists
    (insert_spec' t (fieldKey g) (fieldBit b) cache.valid (fun _ => by have := cache.size; omega))
  refine ⟨added,u,call,wf,?_,?_⟩
  · have := cache.size
    rcases inserted with ⟨_,_,eq⟩ | ⟨_,_,rfl⟩
    · simp [eq,this]
    · omega
  intro row value atKey
  have eq := keyGet_inserted inserted row.label.val (fieldBit (fieldOf row).2).val 0
  rw [show keyGet u _ _ _ = _ from eq] at atKey
  cases prev : keyGet t row.label.val (fieldBit (fieldOf row).2).val 0 with
  | some old =>
    simp [prev] at atKey
    exact atKey ▸ cache.read row old prev
  | none =>
    simp only [prev,Option.none_or,fieldKey] at atKey
    by_cases same : g.label.val = row.label.val ∧
        (fieldBit (fieldOf g).2).val = (fieldBit (fieldOf row).2).val ∧ (0#usize).val = 0
    · simp only [same] at atKey
      have id : fieldOf g = fieldOf row := by
        apply Prod.ext same.1
        have h := same.2.1
        cases e : (fieldOf g).2 <;> cases f : (fieldOf row).2 <;> simp [e,f,fieldBit] at h <;> rfl
      rw [← id,← correct,← Option.some.inj atKey]
      cases b <;> simp [fieldBit]
    · simp only [same, ↓reduceIte, reduceCtorEq] at atKey

end Lemma.Ir.Execution.Conditions
