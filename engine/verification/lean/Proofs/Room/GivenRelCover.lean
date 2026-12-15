module
public import Proofs.Room.GivenRelObjs
public import Proofs.Query.RustCloseCoverL

/-! rp-run-11: **`RelCover` from the keys below the roots at the `given`s** (`relCover_of`): the
cover used by `UnivRun.relCover` at a node other than 0, when the objects charged against the table
hold `givenRelObjs` of the roots `X` (RD's `RObjs` with the places of the run), the place is one of
those places and the innermost root of its path is a root of `X`.

At the node 0 (`b = 0`: no root on the path of the place) the keys `visit_given` interns are the
prefixes of the path of the instance of the place itself; no root of `X` is the empty key, and no
planner term charges them. `RelCover` is to be stated for `0 < b`; the case `b = 0` is RD's to cover
(`U.obj`, or the keys the heap holds), not proven here (rp-run-11). -/

@[expose] public section

open Classical

namespace Lemma.Link.QueryClose

open Lemma.Link Lemma.Ir Lemma.Ir.Demand Lemma.Link.RoomLedger Lemma.Link.RoomCount
  Lemma.Link.QueryWorld

/-- **`RelCover` of a place below a root** (`0 < b`): the keys below the roots `X` at the places
`Ps` are charged against `T`, `σ` is a place of `Ps`, and the innermost root of its path, when it
has one, is a root of `X`. -/
theorem relCover_of {U : Univ} {T : List Key} {σ : Place} {Ps : Finset Place} {X : Finset Key}
    (hsub : X.biUnion (givenRelObjs Ps) ⊆ U.robj T) (hσ : σ ∈ Ps)
    (hX : ∀ b, Innermost (Place.path σ) b → 0 < b → (Place.path σ).take b ∈ X) :
    ∀ b, Innermost (Place.path σ) b → 0 < b → ∀ l fb, σ.expr = .given l fb →
      σ.frame.instance.argument l = none → ∀ k, k <+: σ.frame.instance.path.drop b → k ≠ [] →
        SObj.key k ∈ U.robj T := by
  intro b hb hpos l fb he ha k hk hne
  exact hsub (Finset.mem_biUnion.mpr ⟨_, hX b hb hpos, givenRel_key_mem hσ hb hk hne⟩)

end Lemma.Link.QueryClose
