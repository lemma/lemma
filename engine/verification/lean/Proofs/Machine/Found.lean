module
public import Proofs.AnswerExtend

/-! The places that the value of a swept place gives (`FoundBy`), and the
swept places as the closure of the root places under it. -/

@[expose] public section

namespace Lemma.Ir

/-- The values inside a value that the sweep looks at (`SweptValue`): the value, the ready elements
of a list inside it, and the instances of the rows of a table inside it. -/
inductive Inside : Value → Value → Prop where
  | refl {v : Value} : Inside v v
  | ready {v w : Value} {ts : List Thunk} {t : Thunk} (h : Inside v (.list ts)) (ht : t ∈ ts)
      (hr : t = .ready w) : Inside v w
  | row {v : Value} {rows : List (Instance × List Value)} {j : Instance} {ks : List Value}
      (h : Inside v (.keyed rows)) (hr : (j, ks) ∈ rows) : Inside v (.inst j)

/-- The places that the value of a swept place makes swept: each pending element of a list, and the
place of each member of an instance inside the value. -/
def FoundBy (c : Ctx) (v : Value) (π : Place) : Prop :=
  (∃ (ts : List Thunk) (t : Thunk) (e : Expr) (Φ : Frame),
    v = .list ts ∧ t ∈ ts ∧ t = .pending e Φ ∧ π = ⟨Φ, e⟩) ∨
  ∃ (j : Instance) (D : Definition) (m : MemberDecl), Inside v (.inst j) ∧
    c.prog.definitions[j.definition]? = some D ∧ m ∈ D.members ∧
    π = ⟨j.frame m.label, m.expr⟩

theorem sweptValue_of_inside {c : Ctx} {M : Memo} {π : Place} {v w : Value} (hπ : Swept c M π)
    (hv : M π = some (.val v)) (h : Inside v w) : SweptValue c M w := by
  induction h with
  | refl => exact .place hπ hv
  | ready h ht hr ih => exact .ready ih ht hr
  | row h hr ih => exact .row ih hr

/-- What the value of a swept place gives is swept. -/
theorem swept_of_found {c : Ctx} {M : Memo} {π π' : Place} {v : Value} (hπ : Swept c M π)
    (hv : M π = some (.val v)) (h : FoundBy c v π') : Swept c M π' := by
  rcases h with ⟨ts, t, e, Φ, rfl, ht, he, rfl⟩ | ⟨j, D, m, hi, hD, hm, rfl⟩
  · exact .list hπ hv ht he
  · exact .inst hπ (sweptValue_of_inside hπ hv hi) rfl hD hm

mutual

/-- The swept places are in every set of places that holds the root places and the places that the
values of its places give. -/
theorem swept_least {c : Ctx} {M : Memo} {S : Place → Prop}
    (hroot : ∀ π, c.RootPlace π → S π)
    (hcl : ∀ π v π', S π → M π = some (.val v) → FoundBy c v π' → S π') {π : Place}
    (h : Swept c M π) : S π :=
  match h with
  | .root h => hroot _ h
  | .list hπ hv ht he =>
    hcl _ _ _ (swept_least hroot hcl hπ) hv (Or.inl ⟨_, _, _, _, rfl, ht, he, rfl⟩)
  | .inst _ hv hj hD hm =>
    let ⟨π1, v1, hS1, hv1, hin⟩ := sweptValue_least hroot hcl hv
    hcl π1 v1 _ hS1 hv1 (Or.inr ⟨_, _, _, hj ▸ hin, hD, hm, rfl⟩)

theorem sweptValue_least {c : Ctx} {M : Memo} {S : Place → Prop}
    (hroot : ∀ π, c.RootPlace π → S π)
    (hcl : ∀ π v π', S π → M π = some (.val v) → FoundBy c v π' → S π') {w : Value}
    (h : SweptValue c M w) :
    ∃ (π : Place) (v : Value), S π ∧ M π = some (.val v) ∧ Inside v w :=
  match h with
  | .place hπ hv => ⟨_, _, swept_least hroot hcl hπ, hv, .refl⟩
  | .ready h ht hr =>
    let ⟨π, v, hS, hv, hi⟩ := sweptValue_least hroot hcl h
    ⟨π, v, hS, hv, .ready hi ht hr⟩
  | .row h hr =>
    let ⟨π, v, hS, hv, hi⟩ := sweptValue_least hroot hcl h
    ⟨π, v, hS, hv, .row hi hr⟩

end

end Lemma.Ir
