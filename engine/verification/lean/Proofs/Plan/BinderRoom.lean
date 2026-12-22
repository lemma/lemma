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

/-- The same type copy is used by planning and by a shape violation.
Each caller can account for its own storage using these three lengths. -/
structure BufferRule (P : Program) (s : BinderLayout) (Q : List Event → Prop) : Prop where
  empty : Q []
  append : ∀ {xs ys}, Q xs → Q ys → Q (xs ++ ys)
  ids : ∀ {n}, n ≤ P.definitions.length → Q (freshEvents n s.sizes.word)
  dimensions : ∀ {n}, n ≤ P.measures.length → Q (freshEvents n s.sizes.dimension)
  keys : ∀ {d : Nat} {D : Definition} {n : Nat}, P.definitions[d]? = some D → n = D.key.length →
    Q (freshEvents n s.sizes.key)

namespace BufferRule

variable {s : BinderLayout} {Q : List Event → Prop} (rule : BufferRule P s Q)

include rule

theorem measure {m : Meas} (valid : m.WF P) :
    Q (s.sizes.measureEvents m) := by
  cases m with
  | ratio => exact rule.empty
  | dimension d =>
    have le : d.support.card ≤ P.measures.length :=
      bounded fun i hi => List.getElem?_eq_some_iff.mp (valid.2 i hi).1 |>.choose
    exact rule.dimensions le

theorem element {d : Nat} {e : Elem} (valid : e.WF P d) :
    Q (s.sizes.elemEvents e) := by
  cases e with
  | inst ds => exact rule.ids (bounded valid.2)
  | measure m => exact rule.measure valid
  | range r =>
    cases r with
    | number => exact rule.empty
    | measure m => exact rule.measure valid
  | _ => exact rule.empty

theorem keyPart {k : KeyPart} (valid : k.WF P) :
    Q (s.sizes.keyEvents k) := by
  cases k with
  | plain p | range p =>
    cases p with
    | measure m => exact rule.measure valid
    | _ => exact rule.empty

theorem typeCopy {d : Nat} {t : Ty} (valid : t.WF P d) :
    Q (s.sizes.tyEvents t) := by
  cases t with
  | elem e | list e => exact rule.element (d := d) valid
  | keyed ds parts =>
    obtain ⟨⟨⟨i,hi⟩,members⟩,hw,_⟩ := valid
    obtain ⟨D,atD,_,spec⟩ := members i hi
    have length : parts.length = D.key.length := QueryLists.mapM_some_length _ _ _ spec
    have ids : ds.card ≤ P.definitions.length := by
      apply bounded
      intro j hj
      obtain ⟨_,atJ,_⟩ := members j hj
      exact (List.getElem?_eq_some_iff.mp atJ).choose
    refine rule.append (rule.append (rule.ids ids) (rule.keys atD length)) ?_
    have each := fun k hk => rule.keyPart (hw k hk)
    suffices ∀ ps : List KeyPart, (∀ k ∈ ps, Q (s.sizes.keyEvents k)) → Q (ps.flatMap s.sizes.keyEvents) from this parts each
    intro ps
    induction ps with
    | nil => exact fun _ => rule.empty
    | cons x xs ih =>
      intro allKeys
      exact rule.append (allKeys x (by simp)) (ih fun y hy => allKeys y (List.mem_cons_of_mem _ hy))

end BufferRule

theorem counted (small : P.Counted) : BufferRule P s (Addressable 64) where
  empty := by simp [Addressable]
  append := Addressable.append
  ids h := fresh (h.trans small.1.le) (s.word.trans (by decide))
  dimensions h := fresh (h.trans small.2.1.le) (s.dimension.trans (by decide))
  keys atD length := fresh (length ▸ (small.2.2.2.1 _ (List.mem_of_getElem? atD)).2.1.le) s.key

theorem typeCopy (small : P.Counted) {d : Nat} {t : Ty} (valid : t.WF P d) :
    Addressable 64 (s.sizes.tyEvents t) := (s.counted small).typeCopy valid

theorem scope (small : P.Counted) {Γ : Scope} (valid : Γ.WF P)
    {count : Nat} (bound : count ≤ nameLimit) :
    Addressable 64 (s.sizes.inherited Γ.binders count) :=
  Addressable.append (fresh bound s.binder) (flat fun t ht => s.typeCopy small (valid t ht))

end Lemma.Link.BinderLayout
