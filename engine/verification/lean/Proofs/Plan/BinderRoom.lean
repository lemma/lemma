module
public import Proofs.Plan.BinderLayout
public import Proofs.ExecutionWrites
public import Specification.Link.Typing

@[expose] public section

open Lemma.Ir Lemma.Ir.Execution

namespace Lemma.Link.BinderLayout

variable {P : Program} (s : BinderLayout)

theorem fresh {n stride : Nat} (count : n ≤ nameLimit) (size : stride ≤ 128) :
    Addressable 64 (freshEvents n stride) := by
  have fits : n * stride < 2 ^ (64 - 1 : Nat) :=
    lt_of_le_of_lt (Nat.mul_le_mul count size) (by decide)
  unfold freshEvents
  split <;> simp [Addressable]
  exact fits

private theorem bounded {xs : Finset Nat} {n : Nat} (h : ∀ i ∈ xs, i < n) :
    xs.card ≤ n := by
  simpa using Finset.card_le_card (show xs ⊆ Finset.range n from
    fun i hi => Finset.mem_range.mpr (h i hi))

private theorem flat {α : Type} {xs : List α} {f : α → List Event}
    (h : ∀ x ∈ xs, Addressable 64 (f x)) : Addressable 64 (xs.flatMap f) := by
  constructor
  · intro n mem
    obtain ⟨x,hx,atx⟩ := List.mem_flatMap.mp mem
    exact (h x hx).1 n atx
  · intro n mem
    obtain ⟨x,hx,atx⟩ := List.mem_flatMap.mp mem
    exact (h x hx).2 n atx

theorem measure (small : P.Counted) {m : Meas} (valid : m.WF P) :
    Addressable 64 (s.sizes.measureEvents m) := by
  cases m with
  | ratio => simp [BinderStorage.measureEvents,Addressable]
  | dimension d =>
    have le : d.support.card ≤ P.measures.length :=
      bounded fun i hi => List.getElem?_eq_some_iff.mp (valid.2 i hi).1 |>.choose
    exact fresh (le.trans small.2.1.le) (s.dimension.trans (by decide))

theorem element (small : P.Counted) {d : Nat} {e : Elem} (valid : e.WF P d) :
    Addressable 64 (s.sizes.elemEvents e) := by
  cases e with
  | inst ds => exact fresh ((bounded valid.2).trans small.1.le) (s.word.trans (by decide))
  | measure m => exact s.measure small valid
  | range r =>
    cases r with
    | number => simp [BinderStorage.elemEvents,Addressable]
    | measure m => exact s.measure small valid
  | _ => simp [BinderStorage.elemEvents,Addressable]

theorem keyPart (small : P.Counted) {k : KeyPart} (valid : k.WF P) :
    Addressable 64 (s.sizes.keyEvents k) := by
  cases k with
  | plain p | range p =>
    cases p with
    | measure m => exact s.measure small valid
    | _ => simp [BinderStorage.keyEvents,BinderStorage.partEvents,Addressable]

theorem typeCopy (small : P.Counted) {d : Nat} {t : Ty} (valid : t.WF P d) :
    Addressable 64 (s.sizes.tyEvents t) := by
  cases t with
  | elem e | list e => exact s.element small (d := d) valid
  | keyed ds parts =>
    obtain ⟨⟨⟨i,hi⟩,members⟩,hw,_⟩ := valid
    obtain ⟨D,atD,_,spec⟩ := members i hi
    have length : parts.length = D.key.length := QueryLists.mapM_some_length _ _ _ spec
    have ids : ds.card ≤ P.definitions.length := by
      apply bounded
      intro j hj
      obtain ⟨_,atJ,_⟩ := members j hj
      exact (List.getElem?_eq_some_iff.mp atJ).choose
    exact Addressable.append (Addressable.append (fresh (ids.trans small.1.le) (s.word.trans (by decide)))
      (fresh (length ▸ (small.2.2.2.1 D (List.mem_of_getElem? atD)).2.1.le) s.key))
      (flat fun k hk => s.keyPart small (hw k hk))

theorem scope (small : P.Counted) {Γ : Scope} (valid : Γ.WF P)
    {count : Nat} (bound : count ≤ nameLimit) :
    Addressable 64 (s.sizes.inherited Γ.binders count) :=
  Addressable.append (fresh bound s.binder) (flat fun t ht => s.typeCopy small (valid t ht))

end Lemma.Link.BinderLayout
