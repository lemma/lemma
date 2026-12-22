module
public import Proofs.ExecutionBindings

/-! The first-entry table agrees with the bindings in request order. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link

namespace Lemma.Ir.Execution

open Lemma.eval Lemma.Bytes

variable {req out : request.Request} {key value : Usize}

theorem firstEntry_at (r : request.Request) (i : Nat) :
    firstEntry r i = if firstAt r.first i = 0 then none else some (firstAt r.first i - 1) := by
  unfold firstEntry firstAt
  cases r.first.val[i]? <;> simp

def EntryIndex (r : request.Request) : Prop :=
  ∀ i, firstEntry r i = r.entries.val.findIdx? (fun e => e.1.val == i)

theorem EntryIndex.add (index : EntryIndex req) (write : Lemma.Bytes.Supplied req key value out) :
    EntryIndex out := by
  intro i
  rw [firstEntry_at,write.2.2.2,write.2.1,List.findIdx?_append,← index,firstEntry_at]
  by_cases seen : firstAt req.first i = 0
  · by_cases eq : i = key.val
    · subst i; simp [seen]
    · simp [seen,eq,Ne.symm eq]
  · simp [seen]

/-- Every delivered entry refers to its original path index and its own
value. Aliases cannot introduce a second binding of a resolved key. -/
structure BoundKeys (ids : List Usize) (values : alloc.vec.Vec request.ReqVal)
    (pairs : List (Usize × Usize)) (r : request.Request) : Prop where
  same : r.values = values
  ordered : List.Forall₂ (fun raw entry => ids[raw.1.val]? = some entry.1 ∧
    raw.2 = entry.2 ∧ entry.2.val < values.val.length) pairs r.entries.val
  unique : (r.entries.val.map (·.1.val)).Nodup
  indexed : EntryIndex r

variable {ids : List Usize} {values : alloc.vec.Vec request.ReqVal} {pairs : List (Usize × Usize)}

theorem BoundKeys.empty (entries : req.entries.val = []) (slots : req.first.val = []) :
    BoundKeys ids req.values [] req := by
  refine ⟨rfl,?_,?_,?_⟩
  · simp [entries]
  · simp [entries]
  · intro i
    simp [firstEntry,slots,entries]

theorem BoundKeys.add (valid : BoundKeys ids values pairs req)
    {path : Usize} (address : ids[path.val]? = some key) (unused : firstEntry req key.val = none)
    (legal : value.val < req.values.val.length) (write : Lemma.Bytes.Supplied req key value out) :
    BoundKeys ids values (pairs ++ [(path,value)]) out := by
  refine ⟨write.1.trans valid.same,?_,?_,valid.indexed.add write⟩
  · rw [write.2.1]
    rw [valid.same] at legal
    exact List.rel_append valid.ordered (.cons ⟨address,rfl,legal⟩ .nil)
  · rw [valid.indexed _] at unused
    rw [write.2.1,List.map_append,List.map_singleton,List.nodup_append]
    refine ⟨valid.unique,by simp,?_⟩
    intro x member eq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp member
    have := List.findIdx?_eq_none_iff.mp unused e he
    simp_all

theorem BoundKeys.well_formed {h : heap.Heap} (valid : BoundKeys ids values pairs req)
    (paths : ∀ id ∈ ids, id.val < h.cells.val.length)
    (earlier : ∀ i v, values.val[i]? = some v → ∀ j ∈ reqValParts v, j < i) :
    WfRequest h req := by
  refine ⟨by rwa [valid.same],?_⟩
  intro e member
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨x,-,atKey,-,lt⟩ := Lemma.Machine.scan_forall₂_get? valid.ordered i e get
  exact ⟨paths _ (List.mem_of_getElem? atKey),by rwa [valid.same]⟩

end Lemma.Ir.Execution
