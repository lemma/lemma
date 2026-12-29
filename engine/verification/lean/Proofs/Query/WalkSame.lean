module
public import Proofs.Query.DirectInputs
public import Proofs.Query.DirectChildren

public import Proofs.Query.RuleKey
public import Proofs.Heap.Bind

/-! **The calls that read records or take ids keep the walks** (`world.rs`): `rule_id`, `try_insert_id`,
`recall` and `rep` change neither the walks nor their index. It is shown apart from what they
compute, for every result they return (`Ret`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.WorldEnsure

open Lemma.Link Lemma.Ir

/-- Every result that `x` returns has `Q`. -/
def Ret {α : Type} (x : Result α) (Q : α → Prop) : Prop := ∀ r, x = ok r → Q r

theorem Ret.ok {α : Type} {a : α} {Q : α → Prop} (h : Q a) : Ret (ok a) Q := by
  intro r hr
  rw [← show a = r by simpa using hr]
  exact h

theorem Ret.fail {α : Type} {e : Error} {Q : α → Prop} : Ret (fail e) Q := by
  intro r hr
  simp at hr

theorem Ret.any {α : Type} (x : Result α) : Ret x fun _ => True := fun _ _ => trivial

theorem Ret.bind {α β : Type} {x : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop}
    (hx : Ret x P) (hf : ∀ a, P a → Ret (f a) Q) : Ret (x >>= f) Q := by
  intro r hr
  obtain ⟨a, ha, h⟩ := (Lemma.Link.HeapSpec.bind_eq_ok ..).mp hr
  exact hf a (hx a ha) r h

/-- A result with what a specification and what `Ret` say of it. -/
theorem Ret.spec {α : Type} {x : Result α} {P Q : α → Prop} (hx : x ⦃ P ⦄) (h : Ret x Q) :
    x ⦃ fun r => P r ∧ Q r ⦄ := by
  obtain ⟨r, hr, hp⟩ := spec_imp_exists hx
  rw [hr, spec_ok]
  exact ⟨hp, h r hr⟩

/-- The walks and their index are those of `W`. -/
def SameWalks (W W' : eval.query.world.World) : Prop :=
  W'.walk_index = W.walk_index ∧ W'.walks = W.walks

theorem SameWalks.refl (W : eval.query.world.World) : SameWalks W W := ⟨rfl, rfl⟩

theorem SameWalks.trans {W W1 W2 : eval.query.world.World} (a : SameWalks W W1)
    (b : SameWalks W1 W2) : SameWalks W W2 := ⟨b.1.trans a.1, b.2.trans a.2⟩

theorem id_same (W : eval.query.world.World) (p : eval.outcome.Place) :
    Ret (eval.query.world.World.id W p) fun r => SameWalks W r.2 := by
  rw [Lemma.Link.WorldStorage.id_eq]
  refine (Ret.any _).bind fun i _ => (Ret.any _).bind fun r _ => (Ret.any _).bind fun cf _ => ?_
  cases cf with
  | Continue _ =>
    refine (Ret.any _).bind fun x _ => ?_
    obtain ⟨i, pt⟩ := x
    refine (Ret.any _).bind fun x _ => ?_
    obtain ⟨v, v1, v2, v3⟩ := x
    exact Ret.ok ⟨rfl, rfl⟩
  | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok ⟨rfl, rfl⟩

theorem rule_id_same (W : eval.query.world.World) (p : eval.outcome.Place) :
    Ret (eval.query.world.World.rule_id W p) fun r => SameWalks W r.2 := by
  rw [Lemma.Link.WorldStorage.rule_eq]
  refine (id_same W p).bind fun x hx => ?_
  obtain ⟨r, W1⟩ := x
  cases r <;> exact Ret.ok hx

theorem insert_id_same (W : eval.query.world.World) (p : eval.outcome.Place)
    (s : eval.query.table.IdSet) :
    Ret (Lemma.Link.WorldStorage.directInsert W p s) fun r => SameWalks W r.2.1 := by
  rw [Lemma.Link.WorldStorage.insert_eq]
  refine (rule_id_same W p).bind fun x hx => ?_
  obtain ⟨r, W1⟩ := x
  refine (Ret.any _).bind fun cf _ => ?_
  cases cf with
  | Continue v =>
    refine (Ret.any _).bind fun x _ => ?_
    obtain ⟨b, s'⟩ := x
    exact Ret.ok hx
  | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx

theorem recall_same (W : eval.query.world.World) (p : eval.outcome.Place) :
    Ret (Lemma.Link.WorldStorage.directRecall W p) fun r => SameWalks W r.2 := by
  rw [Lemma.Link.WorldStorage.recall_eq]
  refine (rule_id_same W p).bind fun x hx => ?_
  obtain ⟨r, W1⟩ := x
  refine (Ret.any _).bind fun cf _ => ?_
  cases cf with
  | Continue v =>
    refine (Ret.any _).bind fun b _ => ?_
    cases b with
    | false => exact Ret.ok hx
    | true =>
      exact (Ret.any _).bind fun r1 _ => (Ret.any _).bind fun r2 _ => (Ret.any _).bind fun _ _ => Ret.ok hx
  | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx

theorem rep_same (W : eval.query.world.World) (p : eval.outcome.Place) :
    Ret (Lemma.Link.WorldStorage.directRep W p) fun r => SameWalks W r.2 := by
  unfold Lemma.Link.WorldStorage.directRep
  refine (recall_same W p).bind fun x hx => ?_
  obtain ⟨r, W1⟩ := x
  refine (Ret.any _).bind fun cf _ => ?_
  cases cf with
  | Continue v => exact Ret.ok hx
  | Break _ => exact (Ret.any _).bind fun _ _ => Ret.ok hx

end Lemma.Link.WorldEnsure
