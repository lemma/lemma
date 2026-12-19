module
public import Proofs.QueryFamilyReady

/-! A family is never looked into.

`FamilyUnobserved w A` has one field per row of the table of L.2; `family_unobserved` proves it in
every world of `FamWorld`. A good place that
may be `present` changes (`top_changes`); then, per row:

1. `blocked`: a list operator with a body over such a list has no rule (`AStep`), and
   `ElemFrom.found` needs the list not to change.
2. `head`: `first`, `last` give the forced outcome of an element of some list or a rigid value
   (`PickOut`, `⊆ MayOut.pick ∪ MayOut.pickFree`), read `⊆ {ρ} ∪ MayRead'.pick` (`PickRead`), and
   are `Top`.
3. `lookup`: gives `PickOut`, reads the table and the key places in every case, and has a run with
   a `present` source.
4. `keys`: `unique`, `index` are `Top`, read `KeyRead`, and `unique` gives rigid values; a `Top` key
   place read makes the place `Top` (`keysRead`).
5. `flow`, `member`, `fallback`: a rule that gives lists from a `Top` place is at a `Top` place.
6. `pending`: a pending element of a list of a `Top` place is an element by a rule that reads no
   list of the place (`ElemStep`), in a world with no late read.
7. `ready`, `insts`: a ready element is rigid or an instance, and a ready instance is the forced
   value of an explicit element (L.3), in a world with no late read. -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace QueryDepthW

namespace Family

open QueryTwo Rank

/-- The rows of the table of element families. -/
structure FamilyUnobserved (w : Late.World) (A : Annotations) : Prop where
  changes : ∀ π : Place, Late.GoodP w A π → Late.MayBePresent w π → w.Changes π
  blocked : ∀ (Φ : Frame) (e l b : Expr), e.bodyOp? = some (l, b) → Late.GoodP w A ⟨Φ, l⟩ →
    Late.MayBePresent w ⟨Φ, l⟩ → w.Changes ⟨Φ, l⟩ ∧ ∀ M rs o, ¬ Late.AStep w M ⟨Φ, e⟩ rs o
  head : ∀ (Φ : Frame) (x l : Expr), (x = .first l ∨ x = .last l) → Late.MayBePresent w ⟨Φ, l⟩ →
    ∀ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o → Valid w M rs →
      PickOut w ⟨Φ, l⟩ o ∧ (∀ r ∈ rs, PickRead w ⟨Φ, l⟩ r) ∧ Late.MayBePresent w ⟨Φ, x⟩
  lookup : ∀ (Φ : Frame) (tb : Expr) (ks : List Expr), Late.MayBePresent w ⟨Φ, tb⟩ →
    ∀ M rs o, Late.AStep w M ⟨Φ, .lookup tb ks⟩ rs o → Valid w M rs →
      PickOut w ⟨Φ, tb⟩ o ∧ rs = (⟨Φ, tb⟩ : Place) :: ks.map (fun e => ⟨Φ, e⟩) ∧
        ∃ M' o', Late.AStep w M' ⟨Φ, .lookup tb ks⟩ rs o' ∧ Valid w M' rs ∧ o'.HasPresent
  keys : ∀ (Φ : Frame) (x l : Expr), (x = .unique l ∨ x = .index l) → Late.MayBePresent w ⟨Φ, l⟩ →
    ∀ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o → Valid w M rs →
      Late.MayBePresent w ⟨Φ, x⟩ ∧ (∀ r ∈ rs, KeyRead w ⟨Φ, l⟩ r) ∧
        (x = .unique l → ∀ v, o = .val v → v.Rigid)
  keysRead : ∀ (Φ : Frame) (x l : Expr), (x = .unique l ∨ x = .index l) →
    ∀ M rs o, Late.AStep w M ⟨Φ, x⟩ rs o → Valid w M rs →
      ∀ κ ∈ rs, Late.MayBePresent w κ → Late.MayBePresent w ⟨Φ, x⟩
  flow : ∀ π ρ : Place, Late.MayRead' w π ρ → Place.Flows π ρ → Late.MayBePresent w ρ → Late.MayBePresent w π
  member : ∀ (Φ : Frame) (e : Expr) (l : Nat) (ds : Finset Nat) (ty : Ty) (j : Instance)
    (D : Definition) (m : MemberDecl), Late.MayOut w ⟨Φ, e⟩ (.val (.inst j)) →
    w.ctx.prog.definitions[j.definition]? = some D → D.member l = some m →
    Late.MayBePresent w ⟨j.frame l, m.expr⟩ → Late.MayBePresent w ⟨Φ, .project e l ds ty⟩
  fallback : ∀ (Φ : Frame) (l : Nat) (e : Expr), Φ.instance.argument l = none →
    w.ctx.req (Φ.keyOf l) = none → Late.MayBePresent w ⟨Φ, e⟩ → Late.MayBePresent w ⟨Φ, .given l (some e)⟩
  pending : ¬ w.cut → ∀ ρ : Place, Late.GoodP w A ρ → Late.MayBePresent w ρ → ∀ v, Late.MayOut w ρ (.val v) →
    ∀ ts, v.asList? = some ts → ∀ (e : Expr) (Ψ : Frame), Thunk.pending e Ψ ∈ ts →
      ElemStep w ρ (.pending e Ψ)
  ready : ∀ ρ : Place, Late.GoodP w A ρ → ∀ x, Late.ElemFrom w ρ (.ready x) → x.Rigid ∨ ∃ r, x = .inst r
  insts : ¬ w.cut → ∀ ρ : Place, Late.GoodP w A ρ → ∀ r, Late.ElemFrom w ρ (.ready (.inst r)) →
    ∃ t, ElemFromE w ρ t ∧ Late.ForceOut w t (.val (.inst r))

/-- Element families in every world of `FamWorld`. -/
theorem family_unobserved {w : Late.World} {A : Annotations} (F : FamWorld w A) :
    FamilyUnobserved w A where
  changes _ hg hm := top_changes F hg hm
  blocked _ _ _ _ hb hg hm := fam_blocked F hb hg hm
  head _ _ _ hx hm _ _ _ hA hval := fam_head hx hm hA hval
  lookup _ _ _ hm _ _ _ hA hval := fam_lookup hm hA hval
  keys _ _ _ hx hm _ _ _ hA hval := fam_keys hx hm hA hval
  keysRead _ _ _ hx _ _ _ hA hval _ hκ hm := fam_keys_read_top F.tops hx hA hval hκ hm
  flow _ _ hr hf hm := fam_flow_top hr hf hm
  member _ _ _ _ _ _ _ _ hj hD hm hρ := fam_member_top F.tops hj hD hm hρ
  fallback _ _ _ hb hr hρ := fam_fallback_top hb hr hρ
  pending hc _ hg hm _ h _ hv _ _ ht := fam_pending F hc hg hm h hv ht
  ready _ hg _ h := fam_ready_kind F hg h
  insts := fam_insts F

/-- Element families in the widening world. -/
theorem family_unobserved_widening {c : Ctx} {A : Annotations} (hS : Setup c A) :
    FamilyUnobserved (c.widening A).whole A :=
  family_unobserved (famW_widening hS)

end Family

end QueryDepthW

end Lemma.Ir
