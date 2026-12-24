module
public import Proofs.Bounds.AppendLevels
public import Proofs.QueryFamilyLists
public import Proofs.Steps.StepKeyedCount

/-! Request lists and indexed lists have exactly their source cardinality.
The key scan consumes a variable number of key parts per instance. -/

@[expose] public section

namespace Lemma.Machine

open Lemma.Ir Lemma.Proofs
open Lemma.Ir.QueryDepthW.Family

variable {c : Ctx} {M : Memo} {rs : List Place} {os : List Outcome}
  {ts : List Thunk} {Φ : Frame} {v : Value}

/-- Only lists of supplied values and concrete rows contribute a starting
list length. Supplying arbitrarily long text does not multiply the answer. -/
def suppliedLength : ReqVal → Nat
  | .list xs => xs.length
  | .rows n => n
  | _ => 0

private theorem items_length {i : Instance} {l : Nat} {T : Ty} {E : Elem} :
    ∀ {xs : List ReqVal} {rs : List Place} {os : List Outcome},
      ReadsItems c M Φ i l T E xs rs os → os.length = xs.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ h => by simp [items_length h]

theorem supplied_length {i : Instance} {l : Nat} {T : Ty} {rv : ReqVal}
    (h : ReadsSup c M Φ i l T T rv rs (.val v)) (hv : v.asList? = some ts) :
    ts.length = suppliedLength rv := by
  cases T with
  | elem E =>
    rw [(readsSup_elem h rfl).1] at hv
    cases hv
  | list E =>
    generalize ho : Outcome.val v = o at h
    cases h with
    | wrong => exact absurd ho.symm (QueryDepthW.TS.raise_not_val _ _ _ v)
    | list _ items hs =>
      subst ho
      obtain ⟨vs,hvs,hf⟩ := strict_val_of hs
      simp only [Option.some.injEq, Outcome.val.injEq] at hf
      subst hf
      simp only [Value.asList?, Option.some.injEq] at hv
      subst hv
      simp [suppliedLength, ← items_length items, FKeyed.mapM_length hvs]
    | rowsInst | rowsRow =>
      cases ho
      simp only [Value.asList?, Option.some.injEq] at hv
      subst hv
      simp [suppliedLength]
  | keyed =>
    generalize ho : Outcome.val v = o at h
    cases h with
    | wrong => exact absurd ho.symm (QueryDepthW.TS.raise_not_val _ _ _ v)

private theorem keys_length (h : Keys c M ts rs os) :
    ∀ (vs : List Value) (fuel : Nat) (rows : List (Instance × List Value)),
      os.mapM Outcome.value? = some vs → vs.length ≤ fuel → c.prog.parseRows fuel vs = some rows →
      rows.length = ts.length := by
  induction h with
  | nil =>
    intro vs fuel rows hm hl hp
    simp at hm
    subst hm
    cases fuel <;> simp [Program.parseRows] at hp <;> subst hp <;> simp
  | @cons t rest j ps rt rr oks os hf hp hk hr ih =>
    intro vs fuel rows hm hl hpr
    obtain ⟨y, r', hy, hr', rfl⟩ := ListKeysProof.mapM_cons_some hm
    simp only [Outcome.value?, Option.some.injEq] at hy
    subst hy
    obtain ⟨ra, rb, h1, h2, rfl⟩ := ListKeysProof.mapM_append_some hr'
    have hra : oks = ra.map Outcome.val := Lemma.Ir.mapM_value_eq h1
    have hlen : c.prog.keyLen j.definition = some ra.length := by
      rw [ListKeysProof.keyPlaces_length hp, ← Lemma.Ir.Gets.length_eq hk, hra]
      simp
    cases fuel with
    | zero => simp at hl
    | succ f =>
      simp only [Program.parseRows] at hpr
      rw [hlen] at hpr
      simp only [Option.bind_some, List.length_append, Nat.not_lt.mpr (Nat.le_add_right _ _),
        ↓reduceIte, List.take_left', List.drop_left'] at hpr
      obtain ⟨rest', hrest, rfl⟩ := Option.map_eq_some_iff.mp hpr
      have hl' : rb.length ≤ f := by simp at hl; omega
      exact congrArg Nat.succ (ih rb f rest' h2 hl' hrest)
  | @none t rest o rt rr os hf hn hr ih =>
    intro vs fuel rows hm
    obtain ⟨y, r', hy, -, -⟩ := ListKeysProof.mapM_cons_some hm
    cases o with
    | val v => exact absurd rfl (hn v)
    | violation _ _ => simp [Outcome.value?] at hy

theorem indexed_length {us : List Thunk} (h : Keys c M ts rs os)
    (out : strict os (keyedOut c Φ true) = some (.val v)) (hv : v.asList? = some us) :
    us.length = ts.length := by
  obtain ⟨vs, hm, hk⟩ := strict_val_of out
  obtain ⟨rows, hp, (⟨_,_,he⟩ | ⟨he,_⟩ | ⟨_,_,he⟩)⟩ := FKeyed.keyedOut_cases hk
  · cases he
  · cases he
  · cases he
    simp only [Value.asList?, Option.some.injEq] at hv
    subst hv
    rw [List.length_map]
    exact keys_length h _ _ _ hm le_rfl hp

end Lemma.Machine
